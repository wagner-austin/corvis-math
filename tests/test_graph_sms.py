"""Core & adversarial disk-replay tests for SMS (SAT Modulo Symmetries v2.2.0) engine.

Covers:
- `SmsGraphSpec`, `encode_sms_spec_to_cnf`, `verify_sms_sym_clauses_json` (including exhaustive
  n=3 lex-minimality witness soundness oracle matching upstream SMS semantics),
  `parse_smsg_graph6_output`, `build_smsg_cmd`, `verify_sms_graph_witness`,
  `run_sms_nauty_oracle` (small-n OEIS / exact ground-truth cross-checks), and
  `GraphSmsSolverPlugin` SAT/UNSAT DRAT/oracle certification.
- Adversarial Gate (a) disk receipt rejections: forged `sym_clauses.json` permutation witness,
  forged non-planar K_{3,3} witness, and lying SMS non-existence claim vs `nauty-geng` oracle.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import shutil
import stat
from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.catalog.models import SolverFamily
from math_engine.solvers import (
    ClaimScope,
    GraphSmsSolverPlugin,
    SmsArtifact,
    SmsGraphSpec,
    SmsOracleCheckResult,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    encode_sms_spec_to_cnf,
    format_dimacs_cnf,
    is_pure_cnf_certifiable,
    parse_smsg_graph6_output,
    run_sms_nauty_oracle,
    verify_receipt_for_request_budgeted,
    verify_sms_artifact,
    verify_sms_graph_witness,
    verify_sms_sym_clauses_json,
)
from math_engine.solvers.graph_nauty_verify import decode_graph6_python
from math_engine.solvers.graph_sms_encoding import (
    _add_at_most_k_sinz,
    build_smsg_cmd,
    edge_order_undirected,
)
from math_engine.solvers.graph_sms_verify import verify_sms_receipt_on_disk
from math_engine.solvers.receipt_verify import dispatch_replay_mode

_JUST = "Graph class is S_n-invariant under all vertex relabelings in S_n."
_C5_G6 = "DUW"  # 5-cycle on 5 vertices (Ramsey(3,3) witness)
_K33_G6 = "EFz_"  # Complete bipartite K_{3,3} on 6 vertices (non-planar, C3-free, 9 edges)


def _write_exec(path: Path, body: str) -> str:
    path.write_text(body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return str(path)


def _kissat_or_cadical(tmp_path: Path) -> str:
    real_k = shutil.which("kissat")
    if real_k is not None:
        return real_k
    cadical = shutil.which("cadical")
    assert cadical is not None
    return _write_exec(tmp_path / "kissat_shim.sh", f'#!/bin/sh\nexec {cadical} "$@"\n')


def _make_smsg_shim(
    tmp_path: Path,
    name: str,
    *,
    exit_code: int,
    stdout_text: str = "",
    sym_clauses_json: str | None = None,
) -> str:
    write_sym = ""
    if sym_clauses_json is not None:
        write_sym = (
            'if [ -n "$sym" ]; then cat <<\'SYMEOF\' > "$sym"\n'
            f"{sym_clauses_json}\nSYMEOF\nfi\n"
        )
    out_block = f"cat <<'OUTEOF'\n{stdout_text}OUTEOF\n" if stdout_text else ""
    return _write_exec(
        tmp_path / f"{name}.sh",
        "#!/bin/sh\n"
        'sym=""\n'
        'while [ "$#" -gt 0 ]; do\n'
        '  if [ "$1" = "--sym-break-clauses" ]; then sym="$2"; shift 2; continue; fi\n'
        "  shift\n"
        "done\n"
        f"{write_sym}"
        f"{out_block}"
        f"exit {exit_code}\n",
    )


def _req(work_dir: Path, spec: SmsGraphSpec, key: str = "sms:test") -> SolverInput:
    return SolverInput(
        run_id="run-sms-1",
        head_sha="b" * 40,
        problem_key=key,
        statement_summary=f"SMS test {key}",
        work_dir=str(work_dir),
        timeout_seconds=20.0,
        max_memory_mb=1024,
        payload_json=spec.model_dump_json(),
    )


def test_sms_spec_validators_and_cnf_encoder() -> None:
    with pytest.raises(ValueError, match="exceeds"):
        SmsGraphSpec(
            mode="ramsey_avoid",
            vertices=3,
            min_edges=9,
            clique_size=3,
            indep_size=3,
            class_symmetry_justification=_JUST,
        )
    with pytest.raises(ValueError, match="max_edges"):
        SmsGraphSpec(
            mode="ramsey_avoid",
            vertices=4,
            min_edges=3,
            max_edges=2,
            clique_size=3,
            indep_size=3,
            class_symmetry_justification=_JUST,
        )
    with pytest.raises(ValueError, match="min_degree"):
        SmsGraphSpec(
            mode="ramsey_avoid",
            vertices=4,
            min_degree=4,
            clique_size=3,
            indep_size=3,
            class_symmetry_justification=_JUST,
        )
    with pytest.raises(ValueError, match="max_degree"):
        SmsGraphSpec(
            mode="ramsey_avoid",
            vertices=4,
            max_degree=4,
            clique_size=3,
            indep_size=3,
            class_symmetry_justification=_JUST,
        )
    with pytest.raises(ValueError, match="max_degree"):
        SmsGraphSpec(
            mode="ramsey_avoid",
            vertices=5,
            min_degree=3,
            max_degree=2,
            clique_size=3,
            indep_size=3,
            class_symmetry_justification=_JUST,
        )
    with pytest.raises(ValueError, match="vertices <= 8"):
        SmsGraphSpec(
            mode="ramsey_avoid",
            vertices=9,
            clique_size=3,
            indep_size=3,
            oracle_cross_check=True,
            class_symmetry_justification=_JUST,
        )
    with pytest.raises(ValueError, match="ramsey_avoid"):
        SmsGraphSpec(mode="ramsey_avoid", vertices=4, class_symmetry_justification=_JUST)
    with pytest.raises(ValueError, match="extremal_forbid"):
        SmsGraphSpec(mode="extremal_forbid", vertices=4, class_symmetry_justification=_JUST)
    with pytest.raises(ValueError, match="chromatic_girth"):
        SmsGraphSpec(mode="chromatic_girth", vertices=4, class_symmetry_justification=_JUST)
    with pytest.raises(ValueError, match="witness_edges entry"):
        SmsGraphSpec(
            mode="ramsey_avoid",
            vertices=4,
            clique_size=3,
            indep_size=3,
            witness_edges=((2, 1),),
            class_symmetry_justification=_JUST,
        )
    with pytest.raises(ValueError, match="strictly sorted and deduplicated"):
        SmsGraphSpec(
            mode="ramsey_avoid",
            vertices=4,
            clique_size=3,
            indep_size=3,
            witness_edges=((0, 2), (0, 1)),
            class_symmetry_justification=_JUST,
        )
    with pytest.raises(ValueError, match="forbids lean_disproof_target"):
        SmsGraphSpec(
            mode="ramsey_avoid",
            vertices=4,
            clique_size=3,
            indep_size=3,
            lean_disproof_target="erdos_583_connectivity_free",
            class_symmetry_justification=_JUST,
        )

    for forb in ("C3", "C4", "K4", "C3_C4", "K23"):
        sp = SmsGraphSpec(
            mode="extremal_forbid",
            vertices=5,
            forbidden_subgraph=forb,
            target_min_edges=2,
            min_degree=1,
            max_degree=3,
            max_edges=6,
            class_symmetry_justification=_JUST,
        )
        nv, cls = encode_sms_spec_to_cnf(sp)
        assert nv >= 10 and len(cls) > 0
        assert is_pure_cnf_certifiable(sp)

    sp_zero = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=3,
        min_edges=0,
        max_edges=0,
        clique_size=4,
        indep_size=4,
        class_symmetry_justification=_JUST,
    )
    nv0, cls0 = encode_sms_spec_to_cnf(sp_zero)
    assert nv0 == 3 and (-1,) in cls0

    sp_taut = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=3,
        min_edges=0,
        clique_size=4,
        indep_size=4,
        class_symmetry_justification=_JUST,
    )
    assert encode_sms_spec_to_cnf(sp_taut)[1] == ((1, -1),)

    sp_cg = SmsGraphSpec(
        mode="chromatic_girth",
        vertices=5,
        min_girth=5,
        min_chromatic=3,
        connected=True,
        planar=True,
        max_edges=10,
        class_symmetry_justification=_JUST,
    )
    assert not is_pure_cnf_certifiable(sp_cg)
    nv_cg, cls_cg = encode_sms_spec_to_cnf(sp_cg)
    assert nv_cg >= 10 and len(cls_cg) > 0
    cmd = build_smsg_cmd("/usr/local/bin/smsg", sp_cg, "base.cnf", "sym.json")
    assert "--connected" in cmd and "--planar" in cmd and "--min-chromatic-number" in cmd

    sp_cg3 = SmsGraphSpec(
        mode="chromatic_girth",
        vertices=4,
        min_girth=3,
        min_chromatic=3,
        planar=True,
        min_degree=1,
        class_symmetry_justification=_JUST,
    )
    assert encode_sms_spec_to_cnf(sp_cg3)[0] >= 6
    sp_maxd_only = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=4,
        max_degree=2,
        clique_size=3,
        indep_size=3,
        class_symmetry_justification=_JUST,
    )
    assert encode_sms_spec_to_cnf(sp_maxd_only)[0] >= 6

    out_cls: list[tuple[int, ...]] = []
    _add_at_most_k_sinz((1, 2), -1, out_cls, 3)
    assert out_cls == [(1,), (-1,)]

    assert (
        parse_smsg_graph6_output(f"Number of graphs: 1\n{_C5_G6}\nTotal time: 0.0\n", 5) == _C5_G6
    )
    assert parse_smsg_graph6_output("D!!\nD  \nEFz_\n", 5) is None


def test_sms_sym_clause_lex_minimality_exhaustive_n3() -> None:
    """Exhaustive semantic check over all n=3 graphs/permutations matching upstream SMS."""
    edges = list(edge_order_undirected(3))
    graphs = list(itertools.product((0, 1), repeat=len(edges)))
    for perm in itertools.permutations(range(3)):
        mapped = [
            edges.index((min(perm[u], perm[v]), max(perm[u], perm[v]))) for u, v in edges
        ]
        for signs in itertools.product((-1, 0, 1), repeat=len(edges)):
            clause = [[s, u, v] for s, (u, v) in zip(signs, edges, strict=True) if s]
            if not clause:
                continue
            falsifying = [
                g
                for g in graphs
                if all(s == 0 or bit == (s < 0) for s, bit in zip(signs, g, strict=True))
            ]
            expected_valid = all(g > tuple(g[i] for i in mapped) for g in falsifying)
            doc = json.dumps({"sym_clauses": [[clause, list(perm)]]})
            ok, dimacs, _msg = verify_sms_sym_clauses_json(doc, 3)
            assert ok is expected_valid
            if ok:
                assert len(dimacs) == 1

    dup_ok, dup_cls, _ = verify_sms_sym_clauses_json(
        json.dumps({"sym_clauses": [[[[-1, 0, 1], [-1, 1, 0], [1, 0, 2]], [0, 2, 1]]]}), 3
    )
    assert dup_ok and len(dup_cls) == 1

    assert not verify_sms_sym_clauses_json("{bad", 3)[0]
    assert not verify_sms_sym_clauses_json(
        json.dumps({"sym_clauses": [[[[1, 0, 1]], [0, 0, 1]]]}), 3
    )[0]
    assert not verify_sms_sym_clauses_json(
        json.dumps({"sym_clauses": [[[], [0, 2, 1]]]}), 3
    )[0]
    assert not verify_sms_sym_clauses_json(
        json.dumps({"sym_clauses": [[[[2, 0, 1]], [0, 2, 1]]]}), 3
    )[0]
    assert not verify_sms_sym_clauses_json(
        json.dumps({"sym_clauses": [[[[1, 0, 1], [-1, 1, 0]], [0, 2, 1]]]}), 3
    )[0]


def test_sms_nauty_oracle_exact_oeis_ground_truth(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Cross-check exact OEIS A000088 counts (n=4:11, n=5:34, n=6:156) & R(3,3)=6."""
    sp_n4 = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=4,
        clique_size=5,
        indep_size=5,
        oracle_cross_check=True,
        class_symmetry_justification=_JUST,
    )
    o4, m4 = run_sms_nauty_oracle(sp_n4)
    assert o4 is not None and m4 == "ok" and o4.checked_isomorph_classes == 11
    assert o4.oracle_found_witness

    sp_r33_5 = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=5,
        clique_size=3,
        indep_size=3,
        oracle_cross_check=True,
        class_symmetry_justification=_JUST,
    )
    o5, _ = run_sms_nauty_oracle(sp_r33_5)
    assert o5 is not None and o5.checked_isomorph_classes == 34 and o5.oracle_found_witness

    sp_r33_6 = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=6,
        clique_size=3,
        indep_size=3,
        oracle_cross_check=True,
        class_symmetry_justification=_JUST,
    )
    o6, _ = run_sms_nauty_oracle(sp_r33_6)
    assert o6 is not None and o6.checked_isomorph_classes == 156 and not o6.oracle_found_witness

    sp_planar_k5 = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=5,
        min_edges=10,
        planar=True,
        clique_size=6,
        indep_size=6,
        oracle_cross_check=True,
        class_symmetry_justification=_JUST,
    )
    op5, _ = run_sms_nauty_oracle(sp_planar_k5)
    assert op5 is not None and op5.oracle_tool == "nauty-geng+nauty-planarg"
    assert not op5.oracle_found_witness

    sp_deg = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=5,
        min_degree=2,
        max_degree=2,
        clique_size=3,
        indep_size=3,
        oracle_cross_check=True,
        class_symmetry_justification=_JUST,
    )
    od, _ = run_sms_nauty_oracle(sp_deg)
    assert od is not None and od.oracle_found_witness

    sp_big = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=9,
        clique_size=3,
        indep_size=3,
        class_symmetry_justification=_JUST,
    )
    assert run_sms_nauty_oracle(sp_big)[0] is None
    assert run_sms_nauty_oracle(sp_n4, timeout_seconds=0.0)[0] is None
    assert run_sms_nauty_oracle(sp_n4, which_fn=lambda _n: None)[0] is None
    bad_geng = _write_exec(tmp_path / "bad_geng.sh", "#!/bin/sh\necho err >&2\nexit 2\n")
    assert run_sms_nauty_oracle(sp_n4, which_fn=lambda _n: bad_geng)[0] is None
    slow_geng = _write_exec(tmp_path / "slow_geng.sh", "#!/bin/sh\nsleep 2\n")
    assert (
        run_sms_nauty_oracle(sp_n4, which_fn=lambda _n: slow_geng, timeout_seconds=0.05)[0]
        is None
    )
    blank_geng = _write_exec(tmp_path / "blank_geng.sh", f"#!/bin/sh\nprintf '\\n{_C5_G6}\\n'\n")
    ob, _ = run_sms_nauty_oracle(sp_r33_5, which_fn=lambda _n: blank_geng)
    assert ob is not None and ob.checked_isomorph_classes == 1 and ob.oracle_found_witness
    monkeypatch.setattr(
        "math_engine.solvers.graph_sms_verify.run_process_group_bounded",
        lambda *_a, **_kw: (0, f"{_C5_G6}\n".encode(), b""),
    )
    ticks = iter([100.0, 101.0])
    monkeypatch.setattr("math_engine.solvers.graph_sms_verify.time.monotonic", lambda: next(ticks))
    assert (
        run_sms_nauty_oracle(sp_r33_5, which_fn=lambda _n: blank_geng, timeout_seconds=0.1)[0]
        is None
    )


def test_sms_sat_unsat_drat_oracle_and_adversarial_disk_replay(tmp_path: Path) -> None:
    kissat_bin = _kissat_or_cadical(tmp_path)
    drat_bin = shutil.which("drat-trim")
    labelg_bin = shutil.which("nauty-labelg")
    geng_bin = shutil.which("nauty-geng")
    planarg_bin = shutil.which("nauty-planarg")
    assert all(x is not None for x in (drat_bin, labelg_bin, geng_bin, planarg_bin))

    valid_sym_n6 = json.dumps({"sym_clauses": [[[[-1, 0, 1], [1, 0, 2]], [0, 2, 1, 3, 4, 5]]]})
    smsg_unsat = _make_smsg_shim(
        tmp_path, "smsg_unsat", exit_code=20, sym_clauses_json=valid_sym_n6
    )

    def _which_unsat(name: str) -> str | None:
        return {
            "smsg": smsg_unsat,
            "kissat": kissat_bin,
            "drat-trim": drat_bin,
            "nauty-labelg": labelg_bin,
            "nauty-geng": geng_bin,
            "nauty-planarg": planarg_bin,
        }.get(name)

    unsat_spec = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=6,
        clique_size=3,
        indep_size=3,
        oracle_cross_check=True,
        class_symmetry_justification=_JUST,
    )
    unsat_dir = tmp_path / "sms_unsat_r33_6"
    unsat_req = _req(unsat_dir, unsat_spec, "sms:r33:n6")
    unsat_res = GraphSmsSolverPlugin(which_fn=_which_unsat).solve(unsat_req)
    assert unsat_res.outcome is SolverOutcomeStatus.VERIFIED
    assert unsat_res.claim_scope is ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
    out_r = verify_receipt_for_request_budgeted(
        unsat_res,
        req=unsat_req,
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    )
    assert out_r.verified, out_r.detail
    assert verify_sms_receipt_on_disk(
        str(unsat_dir / "graph_sms_artifact.json"),
        str(unsat_dir / "solver_input_payload.json"),
        timeout_seconds=10.0,
        max_memory_mb=512,
    )[0]
    assert dispatch_replay_mode(
        "graph_sms",
        str(unsat_dir / "graph_sms_artifact.json"),
        str(unsat_dir / "solver_input_payload.json"),
    )[0]

    # Gate (a1): Forged sym_clauses permutation witness rejected at disk receipt consumer
    forged_sym_dir = tmp_path / "forged_sym"
    shutil.copytree(unsat_dir, forged_sym_dir)
    bad_sym = json.dumps({"sym_clauses": [[[[-1, 0, 1], [1, 0, 2]], [0, 1, 2, 3, 4, 5]]]})
    (forged_sym_dir / "sym_clauses.json").write_text(bad_sym, encoding="utf-8")
    u_art = SmsArtifact.model_validate_json(
        (forged_sym_dir / "graph_sms_artifact.json").read_text("utf-8")
    )
    u_rec = PreservedReceipt.model_validate_json(
        (forged_sym_dir / "graph_sms_verified_receipt.json").read_text("utf-8")
    )
    f_art = u_art.model_copy(
        update={"sym_clauses_sha256": compute_sha256(forged_sym_dir / "sym_clauses.json")}
    )
    (forged_sym_dir / "graph_sms_artifact.json").write_text(
        f_art.model_dump_json() + "\n", encoding="utf-8"
    )
    f_rec = u_rec.model_copy(
        update={"artifact_sha256": compute_sha256(forged_sym_dir / "graph_sms_artifact.json")}
    )
    (forged_sym_dir / "graph_sms_verified_receipt.json").write_text(
        f_rec.model_dump_json() + "\n", encoding="utf-8"
    )
    out_fs = verify_receipt_for_request_budgeted(
        unsat_res.model_copy(
            update={
                "verified_receipt_path": str(forged_sym_dir / "graph_sms_verified_receipt.json"),
                "receipt_sha256": compute_sha256(
                    forged_sym_dir / "graph_sms_verified_receipt.json"
                ),
            }
        ),
        req=_req(forged_sym_dir, unsat_spec, "sms:r33:n6"),
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    )
    ok_fs, msg_fs = out_fs.verified, out_fs.detail
    assert not ok_fs and "sym_clauses[0]" in msg_fs
    assert not verify_sms_artifact(f_art, unsat_spec, forged_sym_dir)[0]

    # SAT witness C_5 on R(3,3) n=5 with oracle_cross_check=True + disk replay
    smsg_sat = _make_smsg_shim(tmp_path, "smsg_sat", exit_code=10, stdout_text=f"{_C5_G6}\n")
    sat_spec = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=5,
        clique_size=3,
        indep_size=3,
        oracle_cross_check=True,
        class_symmetry_justification=_JUST,
    )
    sat_dir = tmp_path / "sms_sat_c5"
    sat_req = _req(sat_dir, sat_spec, "sms:r33:n5")
    sat_res = GraphSmsSolverPlugin(
        which_fn=lambda n: _which_unsat(n) if n != "smsg" else smsg_sat
    ).solve(sat_req)
    assert sat_res.outcome is SolverOutcomeStatus.VERIFIED
    assert sat_res.claim_scope is ClaimScope.FINITE_WITNESS
    assert verify_receipt_for_request_budgeted(
        sat_res,
        req=sat_req,
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    ).verified

    # Gate (a2): Invalid non-planar K_{3,3} witness rejected at disk receipt consumer
    planar_spec = SmsGraphSpec(
        mode="extremal_forbid",
        vertices=6,
        forbidden_subgraph="C3",
        target_min_edges=9,
        planar=True,
        class_symmetry_justification=_JUST,
    )
    _n6, _a6, k33_edges = decode_graph6_python(_K33_G6)
    ok_k33, msg_k33 = verify_sms_graph_witness(_K33_G6, k33_edges, planar_spec)
    assert not ok_k33 and "non-planar" in msg_k33.lower()

    k33_dir = tmp_path / "forged_k33"
    k33_dir.mkdir()
    k33_req = _req(k33_dir, planar_spec, "sms:planar:k33")
    (k33_dir / "solver_input_payload.json").write_text(k33_req.payload_json, encoding="utf-8")
    nv_p, cl_p = encode_sms_spec_to_cnf(planar_spec)
    (k33_dir / "base.cnf").write_text(format_dimacs_cnf(nv_p, cl_p), encoding="utf-8")
    k33_art = SmsArtifact(
        problem_key="sms:planar:k33",
        spec=planar_spec,
        outcome_kind="sat_witness",
        base_cnf_sha256=compute_sha256(k33_dir / "base.cnf"),
        witness_graph6=_K33_G6,
        canonical_graph6=_K33_G6,
        witness_edges=k33_edges,
        smsg_binary_sha256="c" * 64,
    )
    (k33_dir / "graph_sms_artifact.json").write_text(
        k33_art.model_dump_json() + "\n", encoding="utf-8"
    )
    k33_rec = PreservedReceipt(
        run_id=k33_req.run_id,
        head_sha=k33_req.head_sha,
        problem_id=k33_req.problem_key,
        kind="exact_witness",
        verified=True,
        artifact_sha256=compute_sha256(k33_dir / "graph_sms_artifact.json"),
        detail="forged",
    )
    (k33_dir / "graph_sms_verified_receipt.json").write_text(
        k33_rec.model_dump_json() + "\n", encoding="utf-8"
    )
    forged_k33_res = SolverResult(
        run_id=k33_req.run_id,
        problem_key=k33_req.problem_key,
        solver_id="graph_sms_isomorph_free",
        family=SolverFamily.FINITE_COUNTEREXAMPLE,
        capability=unsat_res.capability,
        head_sha=k33_req.head_sha,
        payload_sha256=hashlib.sha256(k33_req.payload_json.encode("utf-8")).hexdigest(),
        outcome=SolverOutcomeStatus.VERIFIED,
        claim_scope=ClaimScope.FINITE_WITNESS,
        independently_verified=True,
        producer_claimed_hit=True,
        verified_receipt_path=str(k33_dir / "graph_sms_verified_receipt.json"),
        receipt_sha256=compute_sha256(k33_dir / "graph_sms_verified_receipt.json"),
        detail="forged",
    )
    out_fk33 = verify_receipt_for_request_budgeted(
        forged_k33_res,
        req=k33_req,
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    )
    assert not out_fk33.verified and "non-planar" in out_fk33.detail.lower()

    # Gate (a3): Lying SMS non-existence claim on R(3,3) n=5 (C_5 exists!) rejected!
    lying_dir = tmp_path / "lying_unsat_r33_5"
    lying_dir.mkdir()
    lying_req = _req(lying_dir, sat_spec, "sms:lying:r33:n5")
    (lying_dir / "solver_input_payload.json").write_text(lying_req.payload_json, encoding="utf-8")
    nv_5, cl_5 = encode_sms_spec_to_cnf(sat_spec)
    (lying_dir / "base.cnf").write_text(format_dimacs_cnf(nv_5, cl_5), encoding="utf-8")
    lying_art = SmsArtifact(
        problem_key="sms:lying:r33:n5",
        spec=sat_spec,
        outcome_kind="unsat_sms_oracle",
        base_cnf_sha256=compute_sha256(lying_dir / "base.cnf"),
        oracle_check=SmsOracleCheckResult(
            oracle_tool="nauty-geng", checked_isomorph_classes=34, oracle_found_witness=False
        ),
        smsg_binary_sha256="d" * 64,
    )
    (lying_dir / "graph_sms_artifact.json").write_text(
        lying_art.model_dump_json() + "\n", encoding="utf-8"
    )
    lying_rec = PreservedReceipt(
        run_id=lying_req.run_id,
        head_sha=lying_req.head_sha,
        problem_id=lying_req.problem_key,
        kind="exact_witness",
        verified=True,
        artifact_sha256=compute_sha256(lying_dir / "graph_sms_artifact.json"),
        detail="lying unsat",
    )
    (lying_dir / "graph_sms_verified_receipt.json").write_text(
        lying_rec.model_dump_json() + "\n", encoding="utf-8"
    )
    lying_res = forged_k33_res.model_copy(
        update={
            "problem_key": lying_req.problem_key,
            "payload_sha256": hashlib.sha256(lying_req.payload_json.encode("utf-8")).hexdigest(),
            "claim_scope": ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
            "verified_receipt_path": str(lying_dir / "graph_sms_verified_receipt.json"),
            "receipt_sha256": compute_sha256(lying_dir / "graph_sms_verified_receipt.json"),
        }
    )
    out_lie = verify_receipt_for_request_budgeted(
        lying_res,
        req=lying_req,
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    )
    assert not out_lie.verified and "lying sms non-existence" in out_lie.detail.lower()
    assert not verify_sms_artifact(lying_art, sat_spec, lying_dir)[0]

    # Certified non-CNF UNSAT via small-n oracle (planar K_5 impossibility on n=5, 10 edges)
    p_unsat_spec = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=5,
        min_edges=10,
        planar=True,
        clique_size=6,
        indep_size=6,
        oracle_cross_check=True,
        class_symmetry_justification=_JUST,
    )
    p_unsat_dir = tmp_path / "sms_planar_oracle_unsat"
    p_unsat_req = _req(p_unsat_dir, p_unsat_spec, "sms:planar:k5")
    p_unsat_res = GraphSmsSolverPlugin(which_fn=_which_unsat).solve(p_unsat_req)
    assert p_unsat_res.outcome is SolverOutcomeStatus.VERIFIED
    assert p_unsat_res.claim_scope is ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
    assert verify_receipt_for_request_budgeted(
        p_unsat_res,
        req=p_unsat_req,
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    ).verified
    from math_engine.solvers.contracts import MonotonicBudget

    bad_scope_out = verify_receipt_for_request_budgeted(
        p_unsat_res.model_copy(update={"claim_scope": ClaimScope.DISCOVERY}),
        req=p_unsat_req,
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
        budget=MonotonicBudget.start(5.0),
    )
    assert not bad_scope_out.verified and "cannot verify scope" in bad_scope_out.detail
    exp_out = verify_receipt_for_request_budgeted(
        p_unsat_res,
        req=p_unsat_req,
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
        budget=MonotonicBudget(started_monotonic=0.0, budget_seconds=0.001),
    )
    assert not exp_out.verified and exp_out.timed_out


def test_sms_live_native_smsg_and_kissat(tmp_path: Path) -> None:
    """End-to-end live test with pinned `smsg` v2.2.0, `kissat`, `drat-trim`, and `nauty`."""
    if shutil.which("smsg") is None or shutil.which("kissat") is None:
        pytest.skip("smsg/kissat not installed in this pre-5B-2 container image")
    plugin = GraphSmsSolverPlugin()
    cases = (
        (
            "r33_n5",
            SmsGraphSpec(
                mode="ramsey_avoid",
                vertices=5,
                clique_size=3,
                indep_size=3,
                oracle_cross_check=True,
                class_symmetry_justification=_JUST,
            ),
            ClaimScope.FINITE_WITNESS,
        ),
        (
            "r34_n9",
            SmsGraphSpec(
                mode="ramsey_avoid",
                vertices=9,
                clique_size=3,
                indep_size=4,
                oracle_cross_check=False,
                class_symmetry_justification=_JUST,
            ),
            ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
        ),
        (
            "planar_c3_n8",
            SmsGraphSpec(
                mode="extremal_forbid",
                vertices=8,
                forbidden_subgraph="C3",
                target_min_edges=10,
                planar=True,
                class_symmetry_justification=_JUST,
            ),
            ClaimScope.FINITE_WITNESS,
        ),
    )
    for label, spec, expected_scope in cases:
        work = tmp_path / f"live_sms_{label}"
        req = _req(work, spec, f"live:sms:{label}")
        res = plugin.solve(req)
        assert res.outcome is SolverOutcomeStatus.VERIFIED, res.detail
        assert res.claim_scope is expected_scope
        out_v = verify_receipt_for_request_budgeted(
            res,
            req=req,
            expected_solver_id="graph_sms_isomorph_free",
            expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
        )
        assert out_v.verified, out_v.detail
