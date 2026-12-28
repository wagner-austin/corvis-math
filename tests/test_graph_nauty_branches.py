"""Complete branch & negative-control coverage for graph_nauty, verifier, and export rehydrate."""

from __future__ import annotations

import hashlib
import json
import time
from collections.abc import Sequence
from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256, create_statement_lock
from math_engine.adapters import export_rehydrate as er_mod
from math_engine.adapters.export_rehydrate import (
    ExportManifestBundle,
    ExportManifestEntry,
    compute_export_manifest_sha256,
    rehydrate_export_entry,
    rehydrate_manifest_bundle,
)
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.brain.state import CampaignState, DualKernelReceipt, GoalDAG, GoalNode
from math_engine.campaign_models import CampaignTargetSpec
from math_engine.catalog.models import SolverFamily
from math_engine.exec_core.contracts import BudgetLedger
from math_engine.scorecard_models import LedgerIntegrityError
from math_engine.solvers import graph_nauty as gn_mod
from math_engine.solvers import graph_nauty_verify as gnv_mod
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverInput,
    SolverOutcomeStatus,
)
from math_engine.solvers.graph_nauty import GraphNautySolverPlugin
from math_engine.solvers.graph_nauty_verify import (
    ForbiddenSubgraph,
    GraphNautyArtifact,
    GraphNautyMode,
    GraphNautyRawOutput,
    GraphNautySpec,
    build_nauty_geng_args,
    decode_graph6_python,
    verify_graph6_planar,
    verify_graph_nauty_artifact,
    verify_graph_nauty_receipt_on_disk,
    verify_graph_witness_against_spec,
)
from math_engine.solvers.receipt_verify import (
    dispatch_replay_mode,
    verify_receipt_for_request_budgeted,
)
from math_engine.solvers.receipt_verify_exact import (
    verify_native_receipt,
    verify_symbolic_receipt,
)
from math_engine.solvers.receipt_verify_formal import verify_sat_drat_receipt
from math_engine.solvers.sat_drat import SatProblemSpec
from math_engine.solvers.symbolic_elim import (
    SymbolicElimCertificateArtifact,
    SymbolicElimProblem,
    UnivariatePolySpec,
)

HEX64_A = "a" * 64
HEX64_B = "b" * 64
HEAD_SHA = "1" * 40
JUST = "Unsharded nauty-geng exhaustive class coverage justification."


def _encode_graph6(n: int, edges: Sequence[tuple[int, int]]) -> str:
    edge_set = {(min(u, v), max(u, v)) for u, v in edges}
    bits: list[int] = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if (i, j) in edge_set else 0)
    while len(bits) % 6 != 0:
        bits.append(0)
    chars = [chr(n + 63)]
    for pos in range(0, len(bits), 6):
        val = 0
        for b in bits[pos : pos + 6]:
            val = (val << 1) | b
        chars.append(chr(val + 63))
    return "".join(chars)


def _raw_for(mode: GraphNautyMode, n: int, edges: Sequence[tuple[int, int]]) -> GraphNautyRawOutput:
    g6 = _encode_graph6(n, edges)
    _dn, _adj, norm = decode_graph6_python(g6)
    return GraphNautyRawOutput(
        mode=mode,
        checked_graphs=1,
        found=True,
        witness_graph6=g6,
        n=n,
        edges=len(norm),
        adjacency_edges=norm,
    )


def test_graph_nauty_spec_validators_and_all_verifier_branches() -> None:
    with pytest.raises(ValueError, match="exceeds"):
        GraphNautySpec(
            mode="ramsey_avoid",
            vertices=3,
            min_edges=4,
            clique_size=3,
            indep_size=3,
            class_coverage_justification=JUST,
        )
    with pytest.raises(ValueError, match="max_edges"):
        GraphNautySpec(
            mode="ramsey_avoid",
            vertices=4,
            min_edges=3,
            max_edges=2,
            clique_size=3,
            indep_size=3,
            class_coverage_justification=JUST,
        )
    with pytest.raises(ValueError, match="clique_size"):
        GraphNautySpec(mode="ramsey_avoid", vertices=4, class_coverage_justification=JUST)
    with pytest.raises(ValueError, match="forbidden_subgraph"):
        GraphNautySpec(mode="extremal_forbid", vertices=4, class_coverage_justification=JUST)
    with pytest.raises(ValueError, match="min_girth"):
        GraphNautySpec(mode="chromatic_girth", vertices=4, class_coverage_justification=JUST)

    # Witness checks covering every rejection and every forbidden subgraph
    spec_r = GraphNautySpec(
        mode="ramsey_avoid",
        vertices=4,
        min_edges=1,
        max_edges=4,
        connected=True,
        bipartite_gen=True,
        triangle_free_gen=True,
        clique_size=3,
        indep_size=3,
        class_coverage_justification=JUST,
    )
    k4_raw = _raw_for("ramsey_avoid", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
    assert not verify_graph_witness_against_spec(
        k4_raw.model_copy(update={"mode": "extremal_forbid"}), spec_r
    )[0]
    assert not verify_graph_witness_against_spec(
        k4_raw.model_copy(update={"witness_graph6": "BAD!"}), spec_r
    )[0]
    assert not verify_graph_witness_against_spec(
        k4_raw.model_copy(update={"n": 3}), spec_r
    )[0]
    assert not verify_graph_witness_against_spec(
        k4_raw.model_copy(update={"edges": 0}), spec_r
    )[0]
    assert not verify_graph_witness_against_spec(_raw_for("ramsey_avoid", 4, []), spec_r)[0]
    assert not verify_graph_witness_against_spec(k4_raw, spec_r)[0]
    # Disconnected
    assert not verify_graph_witness_against_spec(_raw_for("ramsey_avoid", 4, [(0, 1)]), spec_r)[0]
    # Non-bipartite (triangle + pendant)
    tri = _raw_for("ramsey_avoid", 4, [(0, 1), (1, 2), (0, 2), (2, 3)])
    assert not verify_graph_witness_against_spec(tri, spec_r)[0]
    # Triangle check without bipartite_gen
    assert not verify_graph_witness_against_spec(
        tri, spec_r.model_copy(update={"bipartite_gen": False})
    )[0]
    # Clique K3 violation without triangle_free_gen/bipartite_gen
    spec_r_plain = spec_r.model_copy(
        update={"bipartite_gen": False, "triangle_free_gen": False, "connected": False}
    )
    assert not verify_graph_witness_against_spec(tri, spec_r_plain)[0]
    # Independent set I3 violation (star K_{1,3} has indep set {1,2,3})
    star = _raw_for("ramsey_avoid", 4, [(0, 1), (0, 2), (0, 3)])
    assert not verify_graph_witness_against_spec(star, spec_r_plain)[0]

    # Extremal forbidden checks: target_min_edges, C3, C4, K4, C3_C4, K23
    c4_edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    k23_edges = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    ext_cases: tuple[
        tuple[ForbiddenSubgraph, int, list[tuple[int, int]], list[tuple[int, int]]], ...
    ] = (
        ("C3", 4, [(0, 1), (1, 2), (0, 2)], [(0, 1), (1, 2), (2, 3)]),
        ("C4", 4, c4_edges, [(0, 1), (1, 2), (2, 3)]),
        ("K4", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], c4_edges),
        ("C3_C4", 4, c4_edges, [(0, 1), (1, 2), (2, 3)]),
        ("K23", 5, k23_edges, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
    )
    for forb, n_v, bad_e, ok_e in ext_cases:
        sp_e = GraphNautySpec(
            mode="extremal_forbid",
            vertices=n_v,
            forbidden_subgraph=forb,
            target_min_edges=len(ok_e),
            class_coverage_justification=JUST,
        )
        assert not verify_graph_witness_against_spec(
            _raw_for("extremal_forbid", n_v, bad_e), sp_e
        )[0]
        assert verify_graph_witness_against_spec(_raw_for("extremal_forbid", n_v, ok_e), sp_e)[0]
        assert not verify_graph_witness_against_spec(
            _raw_for("extremal_forbid", n_v, []),
            sp_e.model_copy(update={"target_min_edges": 1}),
        )[0]

    # Chromatic girth: girth too small & colorable graph
    sp_cg = GraphNautySpec(
        mode="chromatic_girth",
        vertices=4,
        min_girth=5,
        min_chromatic=3,
        class_coverage_justification=JUST,
    )
    assert not verify_graph_witness_against_spec(_raw_for("chromatic_girth", 4, c4_edges), sp_cg)[0]
    tree4 = _raw_for("chromatic_girth", 4, [(0, 1), (1, 2), (2, 3)])
    assert not verify_graph_witness_against_spec(tree4, sp_cg)[0]

    # Exhaustive artifact verification failure modes
    raw_none = GraphNautyRawOutput(mode="ramsey_avoid", checked_graphs=5, found=False, n=0, edges=0)
    sp_cap = spec_r_plain.model_copy(update={"max_graphs": 5})
    art_base = GraphNautyArtifact(
        problem_key="p",
        spec=sp_cap,
        raw_output=raw_none,
        nauty_geng_args=("-q", "4"),
        checker_binary_sha256=HEX64_A,
    )
    assert not verify_graph_nauty_artifact(art_base, sp_cap)[0]
    art_nocnt = art_base.model_copy(update={"spec": spec_r_plain, "exhaustive_class_count": None})
    assert not verify_graph_nauty_artifact(art_nocnt, spec_r_plain)[0]
    art_badcnt = art_nocnt.model_copy(update={"exhaustive_class_count": 99})
    assert not verify_graph_nauty_artifact(art_badcnt, spec_r_plain)[0]
    # False exhaustive obstruction: P3 exists on n=3 C3-free m>=2, so count=4 MUST be rejected!
    sp_p3 = GraphNautySpec(
        mode="extremal_forbid",
        vertices=3,
        forbidden_subgraph="C3",
        target_min_edges=2,
        class_coverage_justification=JUST,
    )
    art_false_obs = GraphNautyArtifact(
        problem_key="p:false-obs",
        spec=sp_p3,
        raw_output=GraphNautyRawOutput(
            mode="extremal_forbid", checked_graphs=4, found=False, n=3, edges=0
        ),
        exhaustive_class_count=4,
        nauty_geng_args=build_nauty_geng_args(sp_p3),
        checker_binary_sha256=HEX64_A,
    )
    ok_fobs, msg_fobs = verify_graph_nauty_artifact(art_false_obs, sp_p3)
    assert ok_fobs is False and "False exhaustive obstruction" in msg_fobs
    # Wrong nauty_geng_args, expired budget, and missing nauty binaries all fail closed
    assert not verify_graph_nauty_artifact(
        art_false_obs.model_copy(update={"nauty_geng_args": ("-q", "3", "0:1")}), sp_p3
    )[0]
    assert not verify_graph_nauty_artifact(art_false_obs, sp_p3, timeout_seconds=0.0)[0]
    assert not verify_graph_nauty_artifact(art_false_obs, sp_p3, which_fn=lambda _b: None)[0]

    # Non-planar witnesses rejected inside verify_graph_witness_against_spec:
    # (a) K5 exceeds Euler 3n-6 = 9 (10 edges); (b) K3,3 passes Euler (9 <= 12) but fails planarg
    k5_edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    sp_pl5 = GraphNautySpec(
        mode="extremal_forbid",
        vertices=5,
        planar=True,
        forbidden_subgraph="C4",
        target_min_edges=1,
        class_coverage_justification=JUST,
    )
    assert not verify_graph_witness_against_spec(
        _raw_for("extremal_forbid", 5, k5_edges), sp_pl5
    )[0]
    k33_edges = [(i, j) for i in range(3) for j in range(3, 6)]
    sp_pl6 = GraphNautySpec(
        mode="extremal_forbid",
        vertices=6,
        planar=True,
        forbidden_subgraph="C3",
        target_min_edges=9,
        class_coverage_justification=JUST,
    )
    ok_k33, msg_k33 = verify_graph_witness_against_spec(
        _raw_for("extremal_forbid", 6, k33_edges), sp_pl6
    )
    assert ok_k33 is False and "non-planar" in msg_k33
    assert not verify_graph6_planar("DUW", timeout_seconds=0.0)[0]
    assert not verify_graph6_planar("DUW", which_fn=lambda _b: None)[0]


def test_graph_nauty_subprocess_error_branches_and_receipt_mismatches(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    plugin = GraphNautySolverPlugin(cache_dir=tmp_path / "cache")
    spec = GraphNautySpec(
        mode="ramsey_avoid",
        vertices=5,
        clique_size=3,
        indep_size=3,
        class_coverage_justification=JUST,
    )
    req = SolverInput(
        run_id="r-err",
        problem_key="p:err",
        statement_summary="test",
        head_sha=HEAD_SHA,
        payload_json=spec.model_dump_json(),
        work_dir=str(tmp_path / "w"),
        timeout_seconds=15.0,
    )
    # Compile failure
    monkeypatch.setattr(gn_mod, "run_process_group_bounded", lambda *_a, **_k: (1, b"", b"g++ err"))
    assert plugin.solve(req).outcome is SolverOutcomeStatus.ERROR
    # Expired budget before compile
    zero_b = MonotonicBudget(started_monotonic=0.0, budget_seconds=0.0001)
    assert plugin.solve(req, budget=zero_b).outcome is SolverOutcomeStatus.TIMEOUT

    # Prepare cached fake executable so we reach pipeline / helper branches directly
    monkeypatch.setattr(gn_mod, "run_process_group_bounded", lambda *_a, **_k: (1, b"", b"pipe"))
    monkeypatch.setattr(
        gn_mod, "_compile_graph6_checker", lambda *_a, **_k: (tmp_path / "fake_bin", "cached")
    )
    (tmp_path / "fake_bin").write_bytes(b"bin")
    assert plugin.solve(req).outcome is SolverOutcomeStatus.ERROR
    monkeypatch.setattr(gn_mod, "run_process_group_bounded", lambda *_a, **_k: (124, b"", b""))
    assert plugin.solve(req).outcome is SolverOutcomeStatus.TIMEOUT
    monkeypatch.setattr(gn_mod, "run_process_group_bounded", lambda *_a, **_k: (0, b"{bad", b""))
    assert plugin.solve(req).outcome is SolverOutcomeStatus.REJECTED

    # Helper error paths: labelg, planarg, geng -u, planar count, exhaustive replay errors
    live_b = MonotonicBudget.start(10.0)
    canon = gn_mod._canonicalize_graph6
    cnt = gn_mod._count_exhaustive_class
    assert canon("DUW", "nauty-labelg", budget=zero_b, max_memory_mb=256)[0] is None
    monkeypatch.setattr(gn_mod, "run_process_group_bounded", lambda *_a, **_k: (1, b"", b"err"))
    assert canon("DUW", "nauty-labelg", budget=live_b, max_memory_mb=256)[0] is None
    monkeypatch.setattr(gnv_mod, "run_process_group_bounded", lambda *_a, **_k: (124, b"", b""))
    assert not verify_graph6_planar("DUW")[0]
    monkeypatch.setattr(gnv_mod, "run_process_group_bounded", lambda *_a, **_k: (1, b"", b"err"))
    assert not verify_graph6_planar("DUW")[0]
    monkeypatch.setattr(gnv_mod, "run_process_group_bounded", lambda *_a, **_k: (0, b"", b""))
    assert not verify_graph6_planar("DUW")[0]

    # Exhaustive replay error branches: timeout, non-zero rc, loop deadline, count mismatch
    sp_obs = GraphNautySpec(
        mode="extremal_forbid",
        vertices=3,
        forbidden_subgraph="C3",
        target_min_edges=3,
        class_coverage_justification=JUST,
    )
    art_obs = GraphNautyArtifact(
        problem_key="p:obs",
        spec=sp_obs,
        raw_output=GraphNautyRawOutput(
            mode="extremal_forbid", checked_graphs=4, found=False, n=3, edges=0
        ),
        exhaustive_class_count=4,
        nauty_geng_args=build_nauty_geng_args(sp_obs),
        checker_binary_sha256=HEX64_A,
    )
    monkeypatch.setattr(gnv_mod, "run_process_group_bounded", lambda *_a, **_k: (124, b"", b""))
    assert not verify_graph_nauty_artifact(art_obs, sp_obs)[0]
    monkeypatch.setattr(gnv_mod, "run_process_group_bounded", lambda *_a, **_k: (1, b"", b"boom"))
    assert not verify_graph_nauty_artifact(art_obs, sp_obs)[0]
    monkeypatch.setattr(
        gnv_mod, "run_process_group_bounded", lambda *_a, **_k: (0, b"\nB?\n", b"")
    )
    assert not verify_graph_nauty_artifact(art_obs, sp_obs)[0]
    ticks = iter([0.0, 999.0])
    monkeypatch.setattr(time, "monotonic", lambda: next(ticks))
    assert not verify_graph_nauty_artifact(art_obs, sp_obs, timeout_seconds=1.0)[0]
    monkeypatch.undo()
    monkeypatch.setattr(gn_mod, "run_process_group_bounded", lambda *_a, **_k: (1, b"", b"err"))
    monkeypatch.setattr(
        gn_mod, "_compile_graph6_checker", lambda *_a, **_k: (tmp_path / "fake_bin", "cached")
    )

    assert (
        cnt("g", ("-q", "5"), planar=False, planarg_bin=None, budget=zero_b, max_memory_mb=256)[0]
        is None
    )
    monkeypatch.setattr(gn_mod, "run_process_group_bounded", lambda *_a, **_k: (1, b"", b"err"))
    assert (
        cnt("g", ("-q", "5"), planar=False, planarg_bin=None, budget=live_b, max_memory_mb=256)[0]
        is None
    )
    assert (
        cnt("g", ("-q", "5"), planar=True, planarg_bin="p", budget=live_b, max_memory_mb=256)[0]
        is None
    )
    monkeypatch.setattr(
        gn_mod, "run_process_group_bounded", lambda *_a, **_k: (0, b"nope", b"nope")
    )
    assert (
        cnt("g", ("-q", "5"), planar=False, planarg_bin=None, budget=live_b, max_memory_mb=256)[0]
        is None
    )
    assert (
        cnt("g", ("-q", "5"), planar=True, planarg_bin="p", budget=live_b, max_memory_mb=256)[0]
        is None
    )

    # Witness failing independent verifier directly + labelg / planarg + count mismatch
    bad_raw = _raw_for("ramsey_avoid", 5, [(0, 1), (1, 2), (0, 2)])
    monkeypatch.setattr(
        gn_mod,
        "run_process_group_bounded",
        lambda *_a, **_k: (0, bad_raw.model_dump_json().encode("utf-8"), b""),
    )
    assert plugin.solve(req).outcome is SolverOutcomeStatus.REJECTED

    valid_raw = _raw_for("ramsey_avoid", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])
    monkeypatch.setattr(
        gn_mod,
        "run_process_group_bounded",
        lambda *_a, **_k: (0, valid_raw.model_dump_json().encode("utf-8"), b""),
    )
    monkeypatch.setattr(gn_mod, "_canonicalize_graph6", lambda *_a, **_k: (None, "labelg fail"))
    assert plugin.solve(req).outcome is SolverOutcomeStatus.REJECTED

    monkeypatch.setattr(gn_mod, "_canonicalize_graph6", lambda *_a, **_k: ("DUW", "ok"))
    monkeypatch.setattr(gnv_mod, "verify_graph6_planar", lambda *_a, **_k: (False, "nonplanar"))
    req_pl = req.model_copy(
        update={"payload_json": spec.model_copy(update={"planar": True}).model_dump_json()}
    )
    assert plugin.solve(req_pl).outcome is SolverOutcomeStatus.REJECTED

    raw_zero = GraphNautyRawOutput(
        mode="ramsey_avoid", checked_graphs=10, found=False, n=0, edges=0
    )
    monkeypatch.setattr(
        gn_mod,
        "run_process_group_bounded",
        lambda *_a, **_k: (0, raw_zero.model_dump_json().encode("utf-8"), b""),
    )
    monkeypatch.setattr(gn_mod, "_count_exhaustive_class", lambda *_a, **_k: (None, "cnt err"))
    assert plugin.solve(req).outcome is SolverOutcomeStatus.ERROR
    monkeypatch.setattr(gn_mod, "_count_exhaustive_class", lambda *_a, **_k: (999, "ok"))
    assert plugin.solve(req).outcome is SolverOutcomeStatus.REJECTED

    # Receipt worker error branches: missing receipt/artifact SHA mismatch/problem_key mismatch
    monkeypatch.undo()
    real_p = GraphNautySolverPlugin(cache_dir=tmp_path / "real_cache")
    res_ok = real_p.solve(req)
    assert res_ok.outcome is SolverOutcomeStatus.VERIFIED
    art_p = Path(req.work_dir) / "graph_nauty_artifact.json"
    pay_p = Path(req.work_dir) / "solver_input_payload.json"
    assert verify_graph_nauty_receipt_on_disk(str(art_p), str(pay_p))[0]
    assert dispatch_replay_mode("graph_nauty", str(art_p), str(pay_p))[0]
    art_obj = json.loads(art_p.read_text("utf-8"))
    art_obj["problem_key"] = "p:other"
    art_p.write_text(json.dumps(art_obj), encoding="utf-8")
    assert (
        verify_receipt_for_request_budgeted(
            res_ok,
            req=req,
            expected_solver_id="graph_nauty_isomorph_free",
            expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
        ).verified
        is False
    )
    # Re-sign preserved receipt with mismatched problem_key inside artifact
    rec_p = Path(req.work_dir) / "graph_nauty_verified_receipt.json"
    rec_obj = json.loads(rec_p.read_text("utf-8"))
    rec_obj["artifact_sha256"] = compute_sha256(art_p)
    rec_p.write_text(json.dumps(rec_obj), encoding="utf-8")
    assert (
        verify_receipt_for_request_budgeted(
            res_ok.model_copy(update={"receipt_sha256": compute_sha256(rec_p)}),
            req=req,
            expected_solver_id="graph_nauty_isomorph_free",
            expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
        ).verified
        is False
    )
    # Invalid preserved receipt (verified=False) across graph_nauty, sat, symbolic, native workers
    rec_obj["verified"] = False
    rec_p.write_text(json.dumps(rec_obj), encoding="utf-8")
    assert (
        verify_receipt_for_request_budgeted(
            res_ok.model_copy(update={"receipt_sha256": compute_sha256(rec_p)}),
            req=req,
            expected_solver_id="graph_nauty_isomorph_free",
            expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
        ).verified
        is False
    )
    obstruction = ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
    assert not verify_symbolic_receipt(rec_p, req, ClaimScope.FINITE_WITNESS, live_b).verified
    assert not verify_native_receipt(rec_p, req, ClaimScope.COMPLETE_THEOREM, live_b).verified
    assert not verify_symbolic_receipt(rec_p, req, obstruction, live_b).verified
    assert not verify_native_receipt(rec_p, req, ClaimScope.FINITE_WITNESS, live_b).verified
    assert not verify_sat_drat_receipt(rec_p, req, ClaimScope.FINITE_WITNESS, live_b).verified

    # Symbolic receipt mismatch against requested SolverInput
    sym_dir = tmp_path / "sym_bad"
    sym_dir.mkdir()
    p_sym = SymbolicElimProblem(
        modulus=0,
        matrix_rows=((UnivariatePolySpec(coeffs=(1, 1)),),),
        required_distinct_roots=2,
        nonvanishing_coeff_note="leading coeff 1",
        exceptional_denominators_note="none",
        root_count_bridge_note="degree 1 < 2",
    )
    art_sym = SymbolicElimCertificateArtifact(
        problem_key="p:wrong",
        problem=p_sym,
    )
    sym_wit_p = sym_dir / "symbolic_elim_witness.json"
    sym_wit_p.write_text(art_sym.model_dump_json(), encoding="utf-8")
    sym_rec_p = sym_dir / "rec.json"
    sym_rec_p.write_text(
        json.dumps(
            {
                "run_id": req.run_id,
                "head_sha": req.head_sha,
                "problem_id": req.problem_key,
                "kind": "exact_witness",
                "artifact_sha256": compute_sha256(sym_wit_p),
                "verified": True,
                "detail": "ok",
            }
        ),
        encoding="utf-8",
    )
    req_sym = req.model_copy(update={"payload_json": p_sym.model_dump_json()})
    assert not verify_symbolic_receipt(sym_rec_p, req_sym, obstruction, live_b).verified

    # SAT receipt: non-equisatisfiable symmetry clause & mismatched CNF artifact_sha256
    sat_dir = tmp_path / "sat_bad"
    sat_dir.mkdir()
    sat_rec_p = sat_dir / "sat_rec.json"
    sat_rec_p.write_text(
        json.dumps(
            {
                "run_id": req.run_id,
                "head_sha": req.head_sha,
                "problem_id": req.problem_key,
                "kind": "sat_witness",
                "artifact_sha256": HEX64_A,
                "verified": True,
                "detail": "ok",
            }
        ),
        encoding="utf-8",
    )
    bad_sym_sat = SatProblemSpec(
        num_vars=1,
        base_clauses=((1,),),
        symmetry_clauses=((-1,),),
        symmetry_justification="none",
        encoding_bridge_note="direct",
    )
    assert not verify_sat_drat_receipt(
        sat_rec_p,
        req.model_copy(update={"payload_json": bad_sym_sat.model_dump_json()}),
        ClaimScope.FINITE_WITNESS,
        live_b,
    ).verified
    ok_sym_sat = SatProblemSpec(
        num_vars=1,
        base_clauses=((1,),),
        symmetry_clauses=(),
        symmetry_justification="none",
        encoding_bridge_note="direct",
    )
    assert not verify_sat_drat_receipt(
        sat_rec_p,
        req.model_copy(update={"payload_json": ok_sym_sat.model_dump_json()}),
        ClaimScope.FINITE_WITNESS,
        live_b,
    ).verified


def test_export_rehydrate_success_and_drift_paths(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    lean_base = tmp_path / "lean_base"
    lean_base.mkdir()
    (lean_base / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
    (lean_base / "lake-manifest.json").write_text('{"v":1}\n', encoding="utf-8")

    cdir = tmp_path / "campaigns" / "c1"
    (cdir / "second_kernel_artifacts").mkdir(parents=True)
    (cdir / "Statement.lean").write_text("def P : Prop := True\n", encoding="utf-8")
    (cdir / "Proof.lean").write_text("import Statement\ntheorem p : P := trivial\n", "utf-8")
    lock = create_statement_lock(
        root_dir=cdir,
        problem_id="p1",
        variant="main",
        primary_source_url="https://example.test/p1",
        primary_source_locator="1",
        canonical_module="Statement",
        canonical_prop="P",
        lean_toolchain="leanprover/lean4:v4.33.1",
        lake_manifest_sha256=compute_sha256(lean_base / "lake-manifest.json"),
        relative_paths=("Statement.lean",),
    )
    ndj_bytes = b'{"ok":true}\n'
    ndj_sha = hashlib.sha256(ndj_bytes).hexdigest()
    cfg_p = cdir / "second_kernel_artifacts" / "nanoda_config.json"
    cfg_p.write_text('{"export_file_path":"_TargetExport.ndjson"}\n', encoding="utf-8")
    out_p = cdir / "second_kernel_artifacts" / "nanoda.stdout.txt"
    out_p.write_text("SUCCESS\n", encoding="utf-8")
    spec = CampaignTargetSpec(
        slug="c1",
        problem_id="p1",
        statement_summary="P",
        canonical_writer_host="worker-a",
        canonical_module="Statement",
        canonical_prop="P",
        statement_relative_paths=("Statement.lean",),
        primary_source_url="https://example.test/p1",
        primary_source_locator="1",
        prior_art_query="p1",
        proof_file_rel="Proof.lean",
        proof_module="Proof",
        proof_declaration="p",
    )
    (cdir / "spec.json").write_text(spec.model_dump_json(), encoding="utf-8")
    state = CampaignState(
        slug="c1",
        canonical_writer_host="worker-a",
        statement_lock=lock,
        goal_dag=GoalDAG(
            root_id="root",
            nodes=(GoalNode(node_id="root", kind="root", status="open", statement="P"),),
        ),
        budget_ledger=BudgetLedger(
            max_actions=10, max_wall_seconds=60.0, max_storage_bytes=1024, max_tokens=100
        ),
        dual_kernel_receipt=DualKernelReceipt(
            statement_sha256=HEX64_A,
            lock_closure_sha256=HEX64_B,
            proof_artifact_sha256=compute_sha256(cdir / "Proof.lean"),
            primary_lean_passed=True,
            stock_replay_passed=True,
            all_owned_expr_passed=True,
            second_kernel_status="PASS",
            second_kernel_detail="ok",
            dual_kernel_certified=True,
            export_ndjson_sha256=ndj_sha,
            config_json_sha256=compute_sha256(cfg_p),
            kernel_stdout_sha256=compute_sha256(out_p),
            retained_artifact_dir="second_kernel_artifacts",
        ),
    )
    (cdir / "state.json").write_text(state.model_dump_json(), encoding="utf-8")

    demo_dir = tmp_path / "demo"
    demo_dir.mkdir()
    (demo_dir / "Statement.lean").write_text("def P : Prop := True\n", encoding="utf-8")
    (demo_dir / "Proof.lean").write_text("import Statement\ntheorem p : P := trivial\n", "utf-8")
    (demo_dir / "lock.json").write_text(lock.model_dump_json(), encoding="utf-8")

    def _fake_verify_lean(**kwargs: object) -> SharedLeanVerificationReport:
        out_dir = kwargs["second_kernel_artifact_dir"]
        assert isinstance(out_dir, Path)
        out_dir.mkdir(parents=True, exist_ok=True)
        (out_dir / "_TargetExport.ndjson").write_bytes(ndj_bytes)
        return SharedLeanVerificationReport(
            problem_id="p1",
            canonical_prop="P",
            proof_module="Proof",
            proof_declaration="p",
            lock_verified=True,
            static_findings=(),
            all_owned_expr_passed=True,
            stock_replay_passed=True,
            passed=True,
            stdout="",
            stderr="",
        )

    monkeypatch.setattr(er_mod, "verify_shared_lean_proof", _fake_verify_lean)

    e1 = ExportManifestEntry(
        target_id="c1",
        kind="campaign",
        target_dir_rel="campaigns/c1",
        export_rel_path="campaigns/c1/second_kernel_artifacts/_TargetExport.ndjson",
        export_ndjson_sha256=ndj_sha,
        export_bytes=len(ndj_bytes),
        pinned_image_digest="sha256:test",
    )
    e2 = ExportManifestEntry(
        target_id="demo1",
        kind="lean_demo",
        target_dir_rel="demo",
        export_rel_path="demo/out/_TargetExport.ndjson",
        export_ndjson_sha256=ndj_sha,
        export_bytes=len(ndj_bytes),
        pinned_image_digest="sha256:test",
        lock_rel_path="demo/lock.json",
        statement_root_rel="demo",
        proof_rel_path="demo/Proof.lean",
        proof_module="Proof",
        proof_declaration="p",
    )
    prov = ExportManifestBundle(
        pinned_image_digest="sha256:test", entries=(e1, e2), manifest_sha256="0" * 64
    )
    bundle = prov.model_copy(update={"manifest_sha256": compute_export_manifest_sha256(prov)})
    man_p = tmp_path / "manifest.json"
    man_p.write_text(bundle.model_dump_json(indent=2) + "\n", encoding="utf-8")

    # Exact match for BOTH campaign & lean_demo without touching sealed nanoda_config.json!
    res = rehydrate_manifest_bundle(
        man_p, repo_root=tmp_path, lean_base_dir=lean_base, executing_image_digest="sha256:test"
    )
    assert all(r.exact_match and r.bundle_verified for r in res)
    # Re-running campaign rehydration over an existing file using ERDOS_IMAGE_DIGEST env pin
    monkeypatch.setenv("ERDOS_IMAGE_DIGEST", "sha256:test")
    res_overwrite = rehydrate_export_entry(e1, repo_root=tmp_path, lean_base_dir=lean_base)
    assert res_overwrite.exact_match and res_overwrite.bundle_verified

    # Image pin mismatch fails closed at both manifest and entry boundaries without touching disk
    with pytest.raises(LedgerIntegrityError, match="image pin mismatch"):
        rehydrate_manifest_bundle(
            man_p,
            repo_root=tmp_path,
            lean_base_dir=lean_base,
            executing_image_digest="sha256:other",
        )
    bad_pin_res = rehydrate_export_entry(
        e1, repo_root=tmp_path, lean_base_dir=lean_base, executing_image_digest="sha256:other"
    )
    assert not bad_pin_res.exact_match and "Pinned image digest mismatch" in bad_pin_res.detail
    prov_epin = ExportManifestBundle(
        pinned_image_digest="sha256:test",
        entries=(e1.model_copy(update={"pinned_image_digest": "sha256:other"}),),
        manifest_sha256="0" * 64,
    )
    man_epin = tmp_path / "manifest_epin.json"
    epin_bundle = prov_epin.model_copy(
        update={"manifest_sha256": compute_export_manifest_sha256(prov_epin)}
    )
    man_epin.write_text(epin_bundle.model_dump_json(indent=2) + "\n", encoding="utf-8")
    with pytest.raises(LedgerIntegrityError, match="image pin"):
        rehydrate_manifest_bundle(
            man_epin,
            repo_root=tmp_path,
            lean_base_dir=lean_base,
            executing_image_digest="sha256:test",
        )

    # Drift detection MUST NOT overwrite existing destination sentinel!
    c1_dest = tmp_path / e1.export_rel_path
    d1_dest = tmp_path / e2.export_rel_path
    sentinel = b"sentinel-must-survive\n"
    c1_dest.write_bytes(sentinel)
    d1_dest.write_bytes(sentinel)
    e1_drift = e1.model_copy(update={"export_ndjson_sha256": HEX64_A})
    e2_drift = e2.model_copy(update={"export_ndjson_sha256": HEX64_B})
    prov_d = ExportManifestBundle(
        pinned_image_digest="sha256:test", entries=(e1_drift, e2_drift), manifest_sha256="0" * 64
    )
    man_d = tmp_path / "manifest_drift.json"
    drift_bundle = prov_d.model_copy(
        update={"manifest_sha256": compute_export_manifest_sha256(prov_d)}
    )
    man_d.write_text(drift_bundle.model_dump_json(indent=2) + "\n", encoding="utf-8")
    res_d = rehydrate_manifest_bundle(
        man_d, repo_root=tmp_path, lean_base_dir=lean_base, executing_image_digest="sha256:test"
    )
    assert all(not r.exact_match for r in res_d)
    assert c1_dest.read_bytes() == sentinel
    assert d1_dest.read_bytes() == sentinel

    # Absent ERDOS_IMAGE_DIGEST MUST fail closed at both entry and bundle boundaries
    monkeypatch.delenv("ERDOS_IMAGE_DIGEST", raising=False)
    c1_dest.write_bytes(sentinel)
    no_env_res = rehydrate_export_entry(e1, repo_root=tmp_path, lean_base_dir=lean_base)
    assert not no_env_res.exact_match and not no_env_res.bundle_verified
    assert c1_dest.read_bytes() == sentinel
    with pytest.raises(LedgerIntegrityError, match="image pin mismatch or absent"):
        rehydrate_manifest_bundle(man_p, repo_root=tmp_path, lean_base_dir=lean_base)

    # Exception during bundle read (e.g. PermissionError) MUST re-raise AND restore sentinel
    def _boom_bundle(*_a: object, **_k: object) -> tuple[bool, str | None]:
        raise PermissionError("unreadable nanoda_config.json")

    monkeypatch.setattr(er_mod, "verify_retained_certificate_bundle", _boom_bundle)
    with pytest.raises(PermissionError, match="unreadable"):
        rehydrate_export_entry(
            e1, repo_root=tmp_path, lean_base_dir=lean_base, executing_image_digest="sha256:test"
        )
    assert c1_dest.read_bytes() == sentinel

    # Bundle verification failure rolls back both pre-existing backup and newly created file
    monkeypatch.setattr(
        er_mod, "verify_retained_certificate_bundle", lambda *_a, **_k: (False, "bad bundle")
    )
    res_rb_existing = rehydrate_export_entry(
        e1, repo_root=tmp_path, lean_base_dir=lean_base, executing_image_digest="sha256:test"
    )
    assert res_rb_existing.exact_match is True and res_rb_existing.bundle_verified is False
    assert c1_dest.read_bytes() == sentinel
    c1_dest.unlink()
    res_rb_new = rehydrate_export_entry(
        e1, repo_root=tmp_path, lean_base_dir=lean_base, executing_image_digest="sha256:test"
    )
    assert res_rb_new.exact_match is True and res_rb_new.bundle_verified is False
    assert not c1_dest.exists()
    # Clean overwrite of pre-existing demo file removes temporary backup cleanly
    res_demo_overwrite = rehydrate_export_entry(
        e2, repo_root=tmp_path, lean_base_dir=lean_base, executing_image_digest="sha256:test"
    )
    assert res_demo_overwrite.exact_match is True and res_demo_overwrite.bundle_verified is True
    assert d1_dest.read_bytes() == ndj_bytes
