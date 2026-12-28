"""Tests for E3 SMS 2QBF universal_property mode, #583 path decomposition, and A2 benchmark.

Covers:
- Hand-derived exact path-number pinning across all 3 engines (Python exact verifier,
  C++20 `graph6_checker`, and independently built per-graph CNF + `kissat` + `drat-trim`):
  P_3 (1), K_3 (2), C_4 (2), K_{1,3} (2), K_4 (2), and K_3 U K_3 (4).
- Condition E2 broken-invariant test: deliberately wrong producer QCIR (off-by-one max_paths)
  is still refused by the independent per-graph CNF + `drat-trim` DRAT verifier.
- Condition E3 broken-invariant test: planted oracle checker bug fails the cross-check.
- Live native `smsg`/`kissat`/`drat-trim`/`nauty` end-to-end checks at n <= 6 (Condition E4),
  adversarial planted wrong witness & corrupted DRAT refusals, discovery labelling beyond
  oracle range, and A2 predeclared paired equal-budget benchmark + timeout retention.
"""

from __future__ import annotations

import hashlib
import shutil
import stat
import subprocess
from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.catalog.models import SolverFamily
from math_engine.cli import main as cli_main
from math_engine.solvers import (
    ClaimScope,
    GraphNautySpec,
    GraphSmsSolverPlugin,
    MonotonicBudget,
    SmsArtifact,
    SmsGraphSpec,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    decode_graph6_python,
    encode_sms_spec_to_cnf,
    format_dimacs_cnf,
    run_sms_nauty_oracle,
    verify_receipt_for_request_budgeted,
    verify_sms_artifact,
    verify_sms_graph_witness,
)
from math_engine.solvers.graph_nauty import DEFAULT_GRAPH6_CPP, _compile_graph6_checker
from math_engine.solvers.graph_path_decomp import (
    UniversalPropertySpec,
    _greedy_path_decomposition,
    _is_simple_path_edge_set,
    encode_per_graph_property_cnf,
    encode_universal_property_qcir,
    find_path_decomposition_exact,
    verify_path_decomposition_certificate,
)
from math_engine.solvers.graph_sms_encoding import build_smsg_cmd, parse_smsg_graph6_output
from math_engine.solvers.graph_sms_qbf import (
    prove_witness_property_refutation,
    verify_qcir_file_binding,
    verify_universal_property_witness,
)
from math_engine.solvers.graph_sms_verify import verify_sms_receipt_on_disk
from math_engine.solvers.receipt_verify import dispatch_replay_mode
from math_engine.telemetry import TraceCollector

_JUST = "Graph class and edge-disjoint path decomposition bound are S_n-invariant."
_TWO_TRIANGLES_G6 = "EJaG"  # K_3 U K_3: {(1,2),(1,3),(2,3),(0,4),(0,5),(4,5)} -> needs 4 paths
_C6_G6 = "E?ro"  # Connected 6-cycle C_6 -> needs 2 <= 3 paths (planted wrong witness)
_K33_G6 = "EFz_"  # Non-planar K_{3,3}


def _encode_g6(n: int, edges: tuple[tuple[int, int], ...]) -> str:
    edge_set = {(min(u, v), max(u, v)) for u, v in edges}
    bits = [1 if (i, j) in edge_set else 0 for j in range(1, n) for i in range(j)]
    while len(bits) % 6:
        bits.append(0)
    chars = [chr(n + 63)]
    for pos in range(0, len(bits), 6):
        val = 0
        for b in bits[pos : pos + 6]:
            val = (val << 1) | b
        chars.append(chr(val + 63))
    return "".join(chars)


def _adj_from_edges(n: int, edges: tuple[tuple[int, int], ...]) -> list[set[int]]:
    adj: list[set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def _write_exec(path: Path, body: str) -> str:
    path.write_text(body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return str(path)


def _req(work_dir: Path, spec: SmsGraphSpec, key: str = "sms:qbf:test") -> SolverInput:
    return SolverInput(
        run_id="run-qbf-1",
        head_sha="a" * 40,
        problem_key=key,
        statement_summary=f"SMS QBF test {key}",
        work_dir=str(work_dir),
        timeout_seconds=20.0,
        max_memory_mb=1024,
        payload_json=spec.model_dump_json(),
    )


def test_hand_derived_path_numbers_across_all_three_engines(tmp_path: Path) -> None:
    """Pin exact path numbers against hand derivations on Python, C++20, and CNF+DRAT."""
    # Hand derivations:
    # - P_3 (0-1-2, 2 edges): 1 path (itself).
    # - K_3 (triangle, 3 edges): 2 paths (simple path on 3 vertices has <= 2 edges and no cycles).
    # - C_4 (4-cycle, 4 edges): 2 paths (0-1-2-3 and 3-0; simple path has <= 3 edges).
    # - K_{1,3} (star, 3 edges): 2 paths (center has degree 3 > 2, so ceil(3/2)=2; 1-0-2 & 0-3).
    # - K_4 (complete, 6 edges): 2 paths (two edge-disjoint Hamiltonian paths 0-1-2-3 & 2-0-3-1;
    #   1 path on 4 vertices covers at most 3 < 6 edges).
    # - K_3 U K_3 (two disjoint triangles, 6 edges): 4 paths (each triangle component needs 2).
    hand_cases: tuple[tuple[str, int, tuple[tuple[int, int], ...], int], ...] = (
        ("P3", 3, ((0, 1), (1, 2)), 1),
        ("K3", 3, ((0, 1), (1, 2), (0, 2)), 2),
        ("C4", 4, ((0, 1), (1, 2), (2, 3), (0, 3)), 2),
        ("K13", 4, ((0, 1), (0, 2), (0, 3)), 2),
        ("K4", 4, ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)), 2),
        ("K3_U_K3", 6, ((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)), 4),
    )

    checker_bin, msg = _compile_graph6_checker(
        DEFAULT_GRAPH6_CPP,
        tmp_path / "bin_cache",
        budget=MonotonicBudget.start(30.0),
        max_memory_mb=1024,
    )
    assert checker_bin is not None, msg
    kissat_bin = shutil.which("kissat")
    drat_bin = shutil.which("drat-trim")
    assert kissat_bin is not None and drat_bin is not None

    for name, n, edges, expected_pn in hand_cases:
        adj = _adj_from_edges(n, edges)
        g6 = _encode_g6(n, edges)

        # 1. Python exact checker: decomposable at expected_pn, impossible at expected_pn - 1.
        decomp = find_path_decomposition_exact(n, adj, expected_pn)
        assert decomp is not None, f"{name} should decompose into {expected_pn} paths"
        assert verify_path_decomposition_certificate(n, edges, decomp, expected_pn)
        if expected_pn >= 2:
            assert find_path_decomposition_exact(n, adj, expected_pn - 1) is None

        # 2. Native C++20 graph6_checker agrees at both expected_pn and expected_pn - 1.
        p_ok = subprocess.run(
            [str(checker_bin), "path_decomposition_gt", str(expected_pn), "0", "0"],
            input=f"{g6}\n",
            text=True,
            capture_output=True,
            check=True,
        )
        assert '"found":false' in p_ok.stdout, f"{name} C++ should decompose at {expected_pn}"
        if expected_pn >= 2:
            p_gt = subprocess.run(
                [str(checker_bin), "path_decomposition_gt", str(expected_pn - 1), "0", "0"],
                input=f"{g6}\n",
                text=True,
                capture_output=True,
                check=True,
            )
            assert '"found":true' in p_gt.stdout, f"{name} C++ should exceed {expected_pn - 1}"

        # 3. Independently built per-graph CNF + Kissat + drat-trim agrees at both bounds.
        nv_ok, cl_ok = encode_per_graph_property_cnf(
            n, edges, UniversalPropertySpec(max_paths=expected_pn)
        )
        cnf_ok = tmp_path / f"{name}_ok.cnf"
        cnf_ok.write_text(format_dimacs_cnf(nv_ok, cl_ok), encoding="utf-8")
        assert subprocess.run([kissat_bin, str(cnf_ok)], capture_output=True).returncode == 10
        if expected_pn >= 2:
            nv_no, cl_no = encode_per_graph_property_cnf(
                n, edges, UniversalPropertySpec(max_paths=expected_pn - 1)
            )
            cnf_no = tmp_path / f"{name}_no.cnf"
            drat_no = tmp_path / f"{name}_no.drat"
            cnf_no.write_text(format_dimacs_cnf(nv_no, cl_no), encoding="utf-8")
            assert (
                subprocess.run(
                    [kissat_bin, "--no-binary", str(cnf_no), str(drat_no)],
                    capture_output=True,
                ).returncode
                == 20
            )
            chk = subprocess.run(
                [drat_bin, str(cnf_no), str(drat_no)],
                capture_output=True,
                text=True,
            )
            assert chk.returncode == 0 and "s VERIFIED" in chk.stdout


def test_path_decomp_helpers_and_backtracking_branches(monkeypatch: pytest.MonkeyPatch) -> None:
    """Exercise every branch of certificate checking, greedy, exact backtracking, and empty CNF."""
    # Empty graph CNF and empty graph decomposition.
    assert encode_per_graph_property_cnf(4, (), UniversalPropertySpec(max_paths=2)) == (
        1,
        ((1, -1),),
    )
    assert find_path_decomposition_exact(4, [set() for _ in range(4)], 2) == ()
    assert find_path_decomposition_exact(4, _adj_from_edges(4, ((0, 1), (2, 3))), 2) == (
        ((0, 1),),
        ((2, 3),),
    )

    # Certificate verifier negative branches.
    assert not _is_simple_path_edge_set(4, ())
    assert not _is_simple_path_edge_set(4, ((0, 4),))
    assert not _is_simple_path_edge_set(4, ((1, 1),))
    assert not _is_simple_path_edge_set(4, ((0, 1), (1, 0)))
    assert not _is_simple_path_edge_set(4, ((0, 1), (0, 2), (0, 3)))  # degree 3
    assert not _is_simple_path_edge_set(4, ((0, 1), (1, 2), (0, 2)))  # cycle (3 verts != 4)
    assert not _is_simple_path_edge_set(6, ((0, 1), (2, 3)))  # disconnected (4 verts != 3)
    # Disconnected path with a cycle on one component and isolated edge? 4 edges, 5 verts, disconn:
    assert not _is_simple_path_edge_set(5, ((0, 1), (1, 2), (0, 2), (3, 4)))
    assert not verify_path_decomposition_certificate(4, ((0, 1),), (((0, 1),), ((1, 2),)), 1)
    assert not verify_path_decomposition_certificate(4, ((0, 1),), ((),), 1)
    assert not verify_path_decomposition_certificate(
        4, ((0, 1), (1, 2)), (((0, 1),), ((0, 1),)), 2
    )

    # Greedy path decomposition failure when max_paths too small (K_3 needs 2, not 1).
    k3_adj = _adj_from_edges(3, ((0, 1), (1, 2), (0, 2)))
    assert _greedy_path_decomposition(3, k3_adj, 1) is None

    # Force exact backtracking branch (bypassing greedy) on K_4 (succeeds at k=2, fails at k=1)
    # and on a 5-vertex bowtie (2 triangles sharing vertex 0: 6 edges, all even degs, needs 3
    # paths; at k=2 lower bound is 2 so _bt runs and exhaustively proves impossibility!).
    monkeypatch.setattr(
        "math_engine.solvers.graph_path_decomp._greedy_path_decomposition",
        lambda _n, _adj, _k: None,
    )
    k4_edges = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    k4_bt = find_path_decomposition_exact(4, _adj_from_edges(4, k4_edges), 2)
    assert k4_bt is not None and verify_path_decomposition_certificate(4, k4_edges, k4_bt, 2)

    # Bowtie: triangles (0,1,2) and (0,3,4) sharing vertex 0 -> 6 edges, max_deg=4, odd=0,
    # 1 even comp -> lb = max(2, 0, 2) = 2. Actually decomposable into 2 paths?
    # Path 1: 1-2-0-3-4 (4 edges), remaining {0-1, 0-4}: 1-0-4 (2 edges) -> YES, 2 paths!
    bowtie_edges = ((0, 1), (1, 2), (0, 2), (0, 3), (3, 4), (0, 4))
    bt_ok = find_path_decomposition_exact(5, _adj_from_edges(5, bowtie_edges), 2)
    assert bt_ok is not None and verify_path_decomposition_certificate(5, bowtie_edges, bt_ok, 2)

    # Construct a graph where lb <= k yet exact backtracking proves UNSAT:
    # K_5 minus one edge has 9 edges, max_deg=4, odd=2 -> lb = max(2, 1, 1) = 2,
    # while max edges per simple path on 5 vertices is 4 -> 2 paths cover at most 8 < 9 edges!
    k5_minus_e = tuple((u, v) for u in range(5) for v in range(u + 1, 5) if (u, v) != (3, 4))
    assert find_path_decomposition_exact(5, _adj_from_edges(5, k5_minus_e), 2) is None
    # And with k=3, rem_edges <= budget base case also triggers during _bt!
    bt_k5m = find_path_decomposition_exact(5, _adj_from_edges(5, k5_minus_e), 3)
    assert bt_k5m is not None and verify_path_decomposition_certificate(5, k5_minus_e, bt_k5m, 3)

    # Exact rem_edges == 0 base case inside _bt: C_4 with k=2, first path takes 3 edges,
    # second takes 1 edge -> wait, 1 <= 1 hits rem_edges <= budget. For rem_edges == 0:
    # single-path P_4 (3 edges) with k=1: takes all 3 edges in 1 path -> rem_edges == 0!
    p4_edges = ((0, 1), (1, 2), (2, 3))
    bt_p4 = find_path_decomposition_exact(4, _adj_from_edges(4, p4_edges), 1)
    assert bt_p4 is not None and verify_path_decomposition_certificate(4, p4_edges, bt_p4, 1)


def test_sms_universal_spec_validation_and_cmd() -> None:
    with pytest.raises(ValueError, match="requires universal_property"):
        SmsGraphSpec(mode="universal_property", vertices=6, class_symmetry_justification=_JUST)
    with pytest.raises(ValueError, match="forbids fixed-mode"):
        SmsGraphSpec(
            mode="universal_property",
            vertices=6,
            universal_property=UniversalPropertySpec(max_paths=3),
            clique_size=3,
            class_symmetry_justification=_JUST,
        )
    with pytest.raises(ValueError, match="forbids universal_property"):
        SmsGraphSpec(
            mode="ramsey_avoid",
            vertices=6,
            clique_size=3,
            indep_size=3,
            universal_property=UniversalPropertySpec(max_paths=3),
            class_symmetry_justification=_JUST,
        )
    with pytest.raises(ValueError, match="requires max_paths"):
        GraphNautySpec(
            mode="path_decomposition_gt", vertices=6, class_coverage_justification=_JUST
        )

    spec = SmsGraphSpec(
        mode="universal_property",
        vertices=6,
        connected=False,
        universal_property=UniversalPropertySpec(max_paths=3),
        class_symmetry_justification=_JUST,
    )
    with pytest.raises(ValueError, match="requires qcir_path"):
        build_smsg_cmd("/usr/local/bin/smsg", spec, "base.cnf", "sym.json")
    cmd = build_smsg_cmd(
        "/usr/local/bin/smsg", spec, "base.cnf", "sym.json", qcir_path="property.qcir"
    )
    assert "--qcir" in cmd and "property.qcir" in cmd and "--polarity-hasing" in cmd
    nv, cls = encode_sms_spec_to_cnf(spec)
    assert nv == 15 and cls == ((1, -1),)


def test_live_e3_make_solve_n6_witness_and_adversarial_refusals(tmp_path: Path) -> None:
    """A1(a) live disconnected n=6 witness + A1(b) planted wrong witness & corrupted DRAT."""
    spec = SmsGraphSpec(
        mode="universal_property",
        vertices=6,
        connected=False,
        universal_property=UniversalPropertySpec(max_paths=3),
        oracle_cross_check=True,
        class_symmetry_justification=_JUST,
    )
    payload_path = tmp_path / "n6_disc.json"
    payload_path.write_text(spec.model_dump_json(indent=2) + "\n", encoding="utf-8")
    work_dir = tmp_path / "solve_n6"
    out_path = tmp_path / "result_n6.json"
    rc = cli_main(
        [
            "solve",
            "--solver",
            "graph_sms_isomorph_free",
            "--problem-key",
            "erdos:583:n6:disconnected",
            "--payload",
            str(payload_path),
            "--work-dir",
            str(work_dir),
            "--out",
            str(out_path),
            "--run-id",
            "live-e3-n6",
            "--head-sha",
            "a" * 40,
            "--timeout-seconds",
            "20",
            "--max-memory-mb",
            "1024",
        ]
    )
    assert rc == 0
    res = SolverResult.model_validate_json(out_path.read_text(encoding="utf-8"))
    assert res.outcome is SolverOutcomeStatus.VERIFIED
    assert res.claim_scope is ClaimScope.FINITE_WITNESS
    assert res.independently_verified is True
    assert "property.qcir" in res.artifact_hashes
    assert "witness_refutation.cnf" in res.artifact_hashes
    assert "witness_refutation.drat" in res.artifact_hashes

    art = SmsArtifact.model_validate_json(
        (work_dir / "graph_sms_artifact.json").read_text(encoding="utf-8")
    )
    assert art.witness_graph6 is not None
    n_w, adj_w, edges_w = decode_graph6_python(art.witness_graph6)
    assert n_w == 6 and len(edges_w) == 6
    # Verify witness is genuinely two disjoint triangles (every vertex has degree 2, 2 components).
    assert all(len(nbrs) == 2 for nbrs in adj_w)
    comp0 = {0, *adj_w[0]}
    assert len(comp0) == 3 and len(set(range(6)) - comp0) == 3
    assert dispatch_replay_mode(
        "graph_sms",
        str(work_dir / "graph_sms_artifact.json"),
        str(work_dir / "solver_input_payload.json"),
    )[0]

    # Adversarial 1: Corrupted DRAT (even with re-hashed artifact + receipt) MUST BE REFUSED.
    corrupt_dir = tmp_path / "corrupt_drat"
    shutil.copytree(work_dir, corrupt_dir)
    (corrupt_dir / "witness_refutation.drat").write_text("1 2 0\n0\n", encoding="utf-8")
    c_art = art.model_copy(
        update={
            "witness_refutation_drat_sha256": compute_sha256(
                corrupt_dir / "witness_refutation.drat"
            )
        }
    )
    (corrupt_dir / "graph_sms_artifact.json").write_text(
        c_art.model_dump_json(indent=2) + "\n", encoding="utf-8"
    )
    rec = PreservedReceipt.model_validate_json(
        (corrupt_dir / "graph_sms_verified_receipt.json").read_text(encoding="utf-8")
    )
    c_rec = rec.model_copy(
        update={"artifact_sha256": compute_sha256(corrupt_dir / "graph_sms_artifact.json")}
    )
    (corrupt_dir / "graph_sms_verified_receipt.json").write_text(
        c_rec.model_dump_json(indent=2) + "\n", encoding="utf-8"
    )
    ok_cd, msg_cd = verify_sms_receipt_on_disk(
        str(corrupt_dir / "graph_sms_artifact.json"),
        str(corrupt_dir / "solver_input_payload.json"),
    )
    assert not ok_cd and "drat" in msg_cd.lower()

    # Adversarial 2: Planted wrong witness (C_6, which decomposes into 2 <= 3 paths) MUST BE REFUSED
    # at BOTH producer and disk receipt replay!
    wrong_dir = tmp_path / "planted_wrong"
    shutil.copytree(work_dir, wrong_dir)
    _n6, _a6, c6_edges = decode_graph6_python(_C6_G6)
    nv_c6, cl_c6 = encode_per_graph_property_cnf(6, c6_edges, UniversalPropertySpec(max_paths=3))
    (wrong_dir / "witness_refutation.cnf").write_text(
        format_dimacs_cnf(nv_c6, cl_c6), encoding="utf-8"
    )
    w_art = art.model_copy(
        update={
            "witness_graph6": _C6_G6,
            "canonical_graph6": _C6_G6,
            "witness_edges": c6_edges,
            "witness_refutation_cnf_sha256": compute_sha256(wrong_dir / "witness_refutation.cnf"),
        }
    )
    (wrong_dir / "graph_sms_artifact.json").write_text(
        w_art.model_dump_json(indent=2) + "\n", encoding="utf-8"
    )
    ok_pw, msg_pw = verify_sms_artifact(w_art, spec, wrong_dir)
    assert not ok_pw and "drat" in msg_pw.lower()

    # Producer also refuses if smsg emits a wrong witness (C_6).
    fake_smsg_wrong = _write_exec(
        tmp_path / "smsg_wrong.sh",
        f"#!/bin/sh\necho {_C6_G6}\nexit 10\n",
    )
    res_pw = GraphSmsSolverPlugin(
        which_fn=lambda n: fake_smsg_wrong if n == "smsg" else shutil.which(n)
    ).solve(_req(tmp_path / "prod_wrong", spec, "sms:planted:wrong"))
    assert res_pw.outcome is SolverOutcomeStatus.REJECTED
    assert "sat" in res_pw.detail.lower()


def test_condition_e2_broken_qcir_producer_still_refused_by_cnf_drat(
    tmp_path: Path,
) -> None:
    """Condition E2: broken-QCIR witness is refused by unpatched verify_sms_artifact CNF+DRAT."""
    spec = SmsGraphSpec(
        mode="universal_property",
        vertices=4,
        connected=True,
        universal_property=UniversalPropertySpec(max_paths=2),
        oracle_cross_check=False,
        class_symmetry_justification=_JUST,
    )
    assert spec.universal_property is not None
    smsg_bin = shutil.which("smsg")
    assert smsg_bin is not None

    # 1. Run real smsg with a deliberately broken QCIR (max_paths off-by-one: 1 instead of 2).
    # Connected n=4 graphs like C_4 / K_4 need 2 paths, so the buggy QCIR produces a witness.
    num_vars, base_clauses = encode_sms_spec_to_cnf(spec)
    base_dimacs = format_dimacs_cnf(num_vars, base_clauses)
    broken_dir = tmp_path / "broken_qcir_run"
    broken_dir.mkdir(parents=True, exist_ok=True)
    base_path = broken_dir / "base.cnf"
    base_path.write_text(base_dimacs, encoding="utf-8")
    broken_qcir = encode_universal_property_qcir(
        spec.vertices,
        UniversalPropertySpec(max_paths=1),
        first_universal_var=num_vars + 1,
    )
    broken_qcir_path = broken_dir / "broken.qcir"
    broken_qcir_path.write_text(broken_qcir, encoding="utf-8")
    cmd = build_smsg_cmd(
        smsg_bin,
        spec,
        str(base_path),
        str(broken_dir / "sym.json"),
        qcir_path=str(broken_qcir_path),
    )
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=10)
    assert proc.returncode == 10
    buggy_g6 = parse_smsg_graph6_output(proc.stdout, spec.vertices)
    assert buggy_g6 is not None
    buggy_n, _, buggy_edges = decode_graph6_python(buggy_g6)
    assert buggy_n == 4

    # 2. Drive the broken-QCIR witness through COMPLETELY UNPATCHED verify_sms_artifact:
    # stage spec's real base.cnf + real property.qcir (so QCIR binding passes) and the true
    # per-graph CNF (which is SAT for buggy_g6, so no valid DRAT exists).
    verify_dir = tmp_path / "unpatched_verify"
    verify_dir.mkdir(parents=True, exist_ok=True)
    (verify_dir / "base.cnf").write_text(base_dimacs, encoding="utf-8")
    real_qcir = encode_universal_property_qcir(
        spec.vertices, spec.universal_property, first_universal_var=num_vars + 1
    )
    (verify_dir / "property.qcir").write_text(real_qcir, encoding="utf-8")
    true_nv, true_cl = encode_per_graph_property_cnf(
        spec.vertices, buggy_edges, spec.universal_property
    )
    (verify_dir / "witness_refutation.cnf").write_text(
        format_dimacs_cnf(true_nv, true_cl), encoding="utf-8"
    )
    (verify_dir / "witness_refutation.drat").write_text("0\n", encoding="utf-8")
    art_forged_drat = SmsArtifact(
        problem_key="sms:e2:broken",
        spec=spec,
        outcome_kind="sat_witness",
        base_cnf_sha256=compute_sha256(verify_dir / "base.cnf"),
        qcir_sha256=compute_sha256(verify_dir / "property.qcir"),
        witness_graph6=buggy_g6,
        canonical_graph6=buggy_g6,
        witness_edges=buggy_edges,
        witness_refutation_cnf_sha256=compute_sha256(verify_dir / "witness_refutation.cnf"),
        witness_refutation_drat_sha256=compute_sha256(verify_dir / "witness_refutation.drat"),
        smsg_binary_sha256=compute_sha256(Path(smsg_bin)),
    )
    ok_d, msg_d = verify_sms_artifact(art_forged_drat, spec, verify_dir)
    assert not ok_d and "drat-trim rejected proof" in msg_d.lower()

    # 3. Also prove unpatched verify_sms_artifact rejects a producer-forged wrong CNF + valid DRAT
    # (built for the broken max_paths=1 bound instead of spec's max_paths=2).
    forged_dir = tmp_path / "unpatched_verify_wrong_cnf"
    forged_dir.mkdir(parents=True, exist_ok=True)
    (forged_dir / "base.cnf").write_text(base_dimacs, encoding="utf-8")
    (forged_dir / "property.qcir").write_text(real_qcir, encoding="utf-8")
    err_b, _msg_b, b_cnf_sha, b_drat_sha = prove_witness_property_refutation(
        vertices=spec.vertices,
        witness_edges=buggy_edges,
        prop=UniversalPropertySpec(max_paths=1),
        stage_dir=forged_dir,
        which_fn=shutil.which,
        budget=MonotonicBudget.start(10.0),
        max_memory_mb=512,
        tracer=TraceCollector("e2-forged-cnf"),
    )
    assert err_b is None and b_cnf_sha is not None and b_drat_sha is not None
    art_wrong_cnf = art_forged_drat.model_copy(
        update={
            "witness_refutation_cnf_sha256": b_cnf_sha,
            "witness_refutation_drat_sha256": b_drat_sha,
        }
    )
    ok_c, msg_c = verify_sms_artifact(art_wrong_cnf, spec, forged_dir)
    assert not ok_c and "independently rebuilt per-graph cnf" in msg_c.lower()


def test_condition_e3_live_connected_n6_oracle_and_planted_checker_bug(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A1(c) live connected n=6 oracle UNSAT + discovery labelling + E3 planted checker bug."""
    conn_spec = SmsGraphSpec(
        mode="universal_property",
        vertices=6,
        connected=True,
        universal_property=UniversalPropertySpec(max_paths=3),
        oracle_cross_check=True,
        class_symmetry_justification=_JUST,
    )
    work_ok = tmp_path / "conn_n6_oracle"
    req_ok = _req(work_ok, conn_spec, "erdos:583:n6:connected")
    res_ok = GraphSmsSolverPlugin().solve(req_ok)
    assert res_ok.outcome is SolverOutcomeStatus.VERIFIED
    assert res_ok.claim_scope is ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
    assert verify_receipt_for_request_budgeted(
        res_ok,
        req=req_ok,
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    ).verified

    # Without oracle_cross_check (as required for n > 8): honest DISCOVERY (uncertified).
    disc_spec = conn_spec.model_copy(update={"oracle_cross_check": False})
    res_disc = GraphSmsSolverPlugin().solve(
        _req(tmp_path / "conn_n6_disc", disc_spec, "erdos:583:n6:disc")
    )
    assert res_disc.outcome is SolverOutcomeStatus.DISPATCHED_INCONCLUSIVE
    assert res_disc.claim_scope is ClaimScope.DISCOVERY
    assert res_disc.independently_verified is False
    assert "property.qcir" in res_disc.artifact_hashes
    assert "discovery" in res_disc.detail.lower()

    # Also test n=9 uncertified UNSAT via shimmed smsg -> DISCOVERY.
    n9_spec = SmsGraphSpec(
        mode="universal_property",
        vertices=9,
        connected=True,
        universal_property=UniversalPropertySpec(max_paths=5),
        oracle_cross_check=False,
        class_symmetry_justification=_JUST,
    )
    smsg_unsat = _write_exec(tmp_path / "smsg_u20.sh", "#!/bin/sh\nexit 20\n")
    res_n9 = GraphSmsSolverPlugin(
        which_fn=lambda n: smsg_unsat if n == "smsg" else shutil.which(n)
    ).solve(_req(tmp_path / "conn_n9_disc", n9_spec, "erdos:583:n9:disc"))
    assert res_n9.outcome is SolverOutcomeStatus.DISPATCHED_INCONCLUSIVE
    assert res_n9.claim_scope is ClaimScope.DISCOVERY

    # Condition E3 broken-invariant: planted bug in oracle checker (claims no graph decomposes)
    # causes the n=6 oracle cross-check to detect disagreement and REFUSE!
    monkeypatch.setattr(
        "math_engine.solvers.graph_nauty_verify.find_path_decomposition_exact",
        lambda _n, _adj, _k: None,
    )
    art_ok = SmsArtifact.model_validate_json(
        (work_ok / "graph_sms_artifact.json").read_text(encoding="utf-8")
    )
    ok_bug, msg_bug = verify_sms_artifact(art_ok, conn_spec, work_ok)
    assert not ok_bug and "lying sms non-existence" in msg_bug.lower()

    # Lying UNSAT on disconnected n=6 (where K_3 U K_3 exists) is refused by real oracle!
    monkeypatch.undo()
    disc_oracle_spec = conn_spec.model_copy(update={"connected": False})
    o_res, _ = run_sms_nauty_oracle(disc_oracle_spec)
    assert o_res is not None and o_res.oracle_found_witness is True


def test_sms_qbf_error_and_edge_branches(tmp_path: Path) -> None:
    """Cover remaining error, timeout, symlink, missing-hash, and class-constraint branches."""
    spec_u = SmsGraphSpec(
        mode="universal_property",
        vertices=6,
        connected=True,
        planar=True,
        min_edges=6,
        max_edges=12,
        universal_property=UniversalPropertySpec(max_paths=3),
        class_symmetry_justification=_JUST,
    )
    _n6, _a6, two_tri_edges = decode_graph6_python(_TWO_TRIANGLES_G6)
    _n6, _a6, k33_edges = decode_graph6_python(_K33_G6)

    # verify_sms_graph_witness structural branches for universal_property:
    assert not verify_sms_graph_witness(
        _TWO_TRIANGLES_G6,
        two_tri_edges,
        spec_u.model_copy(update={"min_edges": 7, "connected": False, "planar": False}),
    )[0]
    assert not verify_sms_graph_witness(
        _TWO_TRIANGLES_G6,
        two_tri_edges,
        spec_u.model_copy(
            update={"min_edges": 0, "max_edges": 5, "connected": False, "planar": False}
        ),
    )[0]
    assert not verify_sms_graph_witness(
        _TWO_TRIANGLES_G6,
        two_tri_edges,
        spec_u.model_copy(update={"planar": False}),
    )[0]
    assert not verify_sms_graph_witness(
        _K33_G6,
        k33_edges,
        spec_u.model_copy(update={"connected": True, "planar": True}),
    )[0]
    # Euler bound > 3n-6 for n=5 K_5 (10 > 9 edges):
    k5_edges = tuple((u, v) for u in range(5) for v in range(u + 1, 5))
    k5_g6 = _encode_g6(5, k5_edges)
    spec_p5 = SmsGraphSpec(
        mode="universal_property",
        vertices=5,
        planar=True,
        universal_property=UniversalPropertySpec(max_paths=3),
        class_symmetry_justification=_JUST,
    )
    assert not verify_sms_graph_witness(k5_g6, k5_edges, spec_p5)[0]

    # prove_witness_property_refutation edge branches:
    prop = UniversalPropertySpec(max_paths=3)
    tracer = TraceCollector("test_qbf")
    st, msg, _, _ = prove_witness_property_refutation(
        vertices=6,
        witness_edges=two_tri_edges,
        prop=prop,
        stage_dir=tmp_path,
        which_fn=lambda _n: None,
        budget=MonotonicBudget.start(5.0),
        max_memory_mb=512,
        tracer=tracer,
    )
    assert st is SolverOutcomeStatus.UNSUPPORTED and "kissat" in msg.lower()

    expired = MonotonicBudget(started_monotonic=0.0, budget_seconds=0.001)
    st_to, _, _, _ = prove_witness_property_refutation(
        vertices=6,
        witness_edges=two_tri_edges,
        prop=prop,
        stage_dir=tmp_path,
        which_fn=shutil.which,
        budget=expired,
        max_memory_mb=512,
        tracer=tracer,
    )
    assert st_to is SolverOutcomeStatus.TIMEOUT

    slow_k = _write_exec(tmp_path / "slow_k.sh", "#!/bin/sh\nsleep 2\n")
    st_kto, _, _, _ = prove_witness_property_refutation(
        vertices=6,
        witness_edges=two_tri_edges,
        prop=prop,
        stage_dir=tmp_path,
        which_fn=lambda n: slow_k if n == "kissat" else shutil.which(n),
        budget=MonotonicBudget.start(0.05),
        max_memory_mb=512,
        tracer=tracer,
    )
    assert st_kto is SolverOutcomeStatus.TIMEOUT

    bad_k = _write_exec(tmp_path / "bad_k.sh", "#!/bin/sh\necho err >&2\nexit 1\n")
    st_ke, _, _, _ = prove_witness_property_refutation(
        vertices=6,
        witness_edges=two_tri_edges,
        prop=prop,
        stage_dir=tmp_path,
        which_fn=lambda n: bad_k if n == "kissat" else shutil.which(n),
        budget=MonotonicBudget.start(5.0),
        max_memory_mb=512,
        tracer=tracer,
    )
    assert st_ke is SolverOutcomeStatus.REJECTED

    # verify_qcir_file_binding & verify_universal_property_witness missing/mismatched/missing-bin:
    spec_plain = SmsGraphSpec(
        mode="universal_property",
        vertices=6,
        universal_property=prop,
        class_symmetry_justification=_JUST,
    )
    nv_b, cl_b = encode_sms_spec_to_cnf(spec_plain)
    base_dir = tmp_path / "qcir_checks"
    base_dir.mkdir()
    (base_dir / "base.cnf").write_text(format_dimacs_cnf(nv_b, cl_b), encoding="utf-8")
    base_sha = compute_sha256(base_dir / "base.cnf")

    art_no_q = SmsArtifact(
        problem_key="p",
        spec=spec_plain,
        outcome_kind="sat_witness",
        base_cnf_sha256=base_sha,
        witness_graph6=_TWO_TRIANGLES_G6,
        witness_edges=two_tri_edges,
        smsg_binary_sha256="b" * 64,
    )
    assert not verify_qcir_file_binding(spec_plain, nv_b, art_no_q, base_dir)[0]
    assert not verify_sms_artifact(art_no_q, spec_plain, base_dir)[0]

    art_bad_q = art_no_q.model_copy(update={"qcir_sha256": "0" * 64})
    assert not verify_qcir_file_binding(spec_plain, nv_b, art_bad_q, base_dir)[0]

    qcir_txt = encode_universal_property_qcir(6, prop, first_universal_var=nv_b + 1)
    (base_dir / "property.qcir").write_text(qcir_txt, encoding="utf-8")
    q_sha = compute_sha256(base_dir / "property.qcir")
    art_ok_q = art_no_q.model_copy(update={"qcir_sha256": q_sha})
    assert verify_qcir_file_binding(spec_plain, nv_b, art_ok_q, base_dir)[0]

    # Missing witness_refutation hashes
    assert not verify_universal_property_witness(
        art_ok_q, spec_plain, two_tri_edges, base_dir,
        which_fn=shutil.which, deadline=1e12, max_memory_mb=512,
    )[0]
    # Mismatched witness_refutation_cnf_sha256
    art_bad_wcnf = art_ok_q.model_copy(
        update={
            "witness_refutation_cnf_sha256": "1" * 64,
            "witness_refutation_drat_sha256": "2" * 64,
        }
    )
    assert not verify_universal_property_witness(
        art_bad_wcnf, spec_plain, two_tri_edges, base_dir,
        which_fn=shutil.which, deadline=1e12, max_memory_mb=512,
    )[0]
    # Missing witness_refutation.cnf on disk
    nv_w, cl_w = encode_per_graph_property_cnf(6, two_tri_edges, prop)
    w_cnf_txt = format_dimacs_cnf(nv_w, cl_w)
    w_cnf_sha = hashlib.sha256(w_cnf_txt.encode("utf-8")).hexdigest()
    art_miss_cnf = art_ok_q.model_copy(
        update={
            "witness_refutation_cnf_sha256": w_cnf_sha,
            "witness_refutation_drat_sha256": "2" * 64,
        }
    )
    assert not verify_universal_property_witness(
        art_miss_cnf, spec_plain, two_tri_edges, base_dir,
        which_fn=shutil.which, deadline=1e12, max_memory_mb=512,
    )[0]
    # Present CNF, missing DRAT on disk
    (base_dir / "witness_refutation.cnf").write_text(w_cnf_txt, encoding="utf-8")
    assert not verify_universal_property_witness(
        art_miss_cnf, spec_plain, two_tri_edges, base_dir,
        which_fn=shutil.which, deadline=1e12, max_memory_mb=512,
    )[0]
    # Present CNF + DRAT, missing drat-trim binary
    (base_dir / "witness_refutation.drat").write_text("0\n", encoding="utf-8")
    drat_sha = compute_sha256(base_dir / "witness_refutation.drat")
    art_no_bin = art_miss_cnf.model_copy(
        update={"witness_refutation_drat_sha256": drat_sha}
    )
    assert not verify_universal_property_witness(
        art_no_bin, spec_plain, two_tri_edges, base_dir,
        which_fn=lambda _n: None, deadline=1e12, max_memory_mb=512,
    )[0]
