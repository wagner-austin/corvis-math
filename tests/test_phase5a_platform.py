"""Behavioral and boundary tests for Phase 5A: mathdb, literature, RoutePolicy, nauty, export."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256, create_statement_lock
from erdos_verifier.models import StatementLock
from math_engine.adapters.export_rehydrate import (
    ExportManifestBundle,
    ExportManifestEntry,
    compute_export_manifest_sha256,
    load_export_manifest_bundle,
    rehydrate_manifest_bundle,
)
from math_engine.brain.state import CampaignState, DualKernelReceipt, GoalDAG, GoalNode
from math_engine.campaign_models import CampaignTargetSpec
from math_engine.catalog.models import (
    CatalogId,
    CatalogStatus,
    PublicProblemProjection,
    SolverFamily,
)
from math_engine.cli import main as cli_main
from math_engine.encoders import build_default_encoder_registry
from math_engine.encoders.models import EncoderContext
from math_engine.exec_core.contracts import BudgetLedger
from math_engine.scorecard_models import LedgerIntegrityError
from math_engine.solvers import build_default_solver_registry
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverInput,
    SolverOutcomeStatus,
)
from math_engine.solvers.graph_nauty import GraphNautySolverPlugin
from math_engine.solvers.graph_nauty_verify import (
    GraphNautyArtifact,
    GraphNautyRawOutput,
    GraphNautySpec,
    decode_graph6_python,
    verify_graph_nauty_artifact,
    verify_graph_witness_against_spec,
)
from math_engine.solvers.receipt_verify import verify_receipt_for_request_budgeted

HEX64_A = "a" * 64
HEX64_B = "b" * 64
HEAD_SHA = "1" * 40


def test_graph_nauty_calibration_encoder_and_negative_controls(tmp_path: Path) -> None:
    plugin = GraphNautySolverPlugin(cache_dir=tmp_path / "g6_cache")
    assert build_default_solver_registry().get("graph_nauty_isomorph_free") is not None

    # Calibration 1: R(3,3) > 5 witness (C_5) + consumer receipt replay
    spec_w = GraphNautySpec(
        mode="ramsey_avoid",
        vertices=5,
        clique_size=3,
        indep_size=3,
        class_coverage_justification="Unsharded nauty-geng 5 enumerates all 34 5-vertex classes.",
    )
    req_w = SolverInput(
        run_id="cal-w",
        problem_key="cal:ramsey5",
        statement_summary="Ramsey R(3,3) > 5 witness",
        head_sha=HEAD_SHA,
        payload_json=spec_w.model_dump_json(),
        work_dir=str(tmp_path / "w1"),
        timeout_seconds=15.0,
    )
    res_w = plugin.solve(req_w)
    assert res_w.outcome is SolverOutcomeStatus.VERIFIED
    assert res_w.claim_scope is ClaimScope.FINITE_WITNESS
    out_w = verify_receipt_for_request_budgeted(
        res_w,
        req=req_w,
        expected_solver_id="graph_nauty_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    )
    assert out_w.verified, out_w.detail

    # Calibration 2: R(3,3) <= 6 exhaustive obstruction (156 classes) + consumer receipt replay
    spec_o = GraphNautySpec(
        mode="ramsey_avoid",
        vertices=6,
        clique_size=3,
        indep_size=3,
        class_coverage_justification="Unsharded nauty-geng 6 enumerates all 156 6-vertex classes.",
    )
    req_o = SolverInput(
        run_id="cal-o",
        problem_key="cal:ramsey6",
        statement_summary="Ramsey R(3,3) <= 6 obstruction",
        head_sha=HEAD_SHA,
        payload_json=spec_o.model_dump_json(),
        work_dir=str(tmp_path / "w2"),
        timeout_seconds=15.0,
    )
    res_o = plugin.solve(req_o)
    assert res_o.outcome is SolverOutcomeStatus.VERIFIED
    assert res_o.claim_scope is ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
    out_o = verify_receipt_for_request_budgeted(
        res_o,
        req=req_o,
        expected_solver_id="graph_nauty_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    )
    assert out_o.verified, out_o.detail

    # Calibration 3: Planar triangle-free extremal obstruction (n=6, m>=9) + witness (m>=8)
    spec_p_obs = GraphNautySpec(
        mode="extremal_forbid",
        vertices=6,
        connected=True,
        planar=True,
        triangle_free_gen=True,
        forbidden_subgraph="C3",
        target_min_edges=9,
        class_coverage_justification=(
            "Unsharded nauty-geng -c -t 6 | nauty-planarg exhausts all planar C3-free 6-vertex "
            "graphs."
        ),
    )
    res_po = plugin.solve(
        SolverInput(
            run_id="cal-po",
            problem_key="cal:planar6_obs",
            statement_summary="Planar C3-free n=6 m>=9 obstruction",
            head_sha=HEAD_SHA,
            payload_json=spec_p_obs.model_dump_json(),
            work_dir=str(tmp_path / "w3"),
            timeout_seconds=15.0,
        )
    )
    assert res_po.outcome is SolverOutcomeStatus.VERIFIED
    assert res_po.claim_scope is ClaimScope.CERTIFIED_FINITE_OBSTRUCTION

    spec_p_wit = spec_p_obs.model_copy(update={"target_min_edges": 8, "bipartite_gen": True})
    res_pw = plugin.solve(
        SolverInput(
            run_id="cal-pw",
            problem_key="cal:planar6_wit",
            statement_summary="Planar C3-free n=6 m>=8 witness",
            head_sha=HEAD_SHA,
            payload_json=spec_p_wit.model_dump_json(),
            work_dir=str(tmp_path / "w4"),
            timeout_seconds=15.0,
        )
    )
    assert res_pw.outcome is SolverOutcomeStatus.VERIFIED
    assert res_pw.claim_scope is ClaimScope.FINITE_WITNESS

    # Extremal C4 + chromatic_girth witness + capped max_graphs inconclusive (never obstruction)
    spec_cg = GraphNautySpec(
        mode="chromatic_girth",
        vertices=5,
        min_girth=5,
        min_chromatic=3,
        class_coverage_justification="Unsharded nauty-geng 5 checks odd 5-cycle C_5.",
    )
    res_cg = plugin.solve(
        SolverInput(
            run_id="cal-cg",
            problem_key="cal:c5_girth",
            statement_summary="Girth >= 5 chi >= 3 witness",
            head_sha=HEAD_SHA,
            payload_json=spec_cg.model_dump_json(),
            work_dir=str(tmp_path / "w5"),
            timeout_seconds=15.0,
        )
    )
    assert res_cg.outcome is SolverOutcomeStatus.VERIFIED

    spec_cap = spec_o.model_copy(update={"max_graphs": 5})
    res_cap = plugin.solve(
        SolverInput(
            run_id="cal-cap",
            problem_key="cal:capped",
            statement_summary="Capped search inconclusive",
            head_sha=HEAD_SHA,
            payload_json=spec_cap.model_dump_json(),
            work_dir=str(tmp_path / "w6"),
            timeout_seconds=15.0,
        )
    )
    assert res_cap.outcome is SolverOutcomeStatus.DISPATCHED_INCONCLUSIVE

    # Encoder GRAPH_NAUTY_JSON wiring (valid + malformed fallback)
    enc = build_default_encoder_registry().get(CatalogId.ERDOS_PROBLEMS)
    assert enc is not None
    proj = PublicProblemProjection(
        problem_key="erdos:g6_enc",
        catalog_id=CatalogId.ERDOS_PROBLEMS,
        source_id="g6",
        title="Ramsey 5",
        statement_summary=f"GRAPH_NAUTY_JSON:{spec_w.model_dump_json()}",
        source_url="https://example.test/g6",
        catalog_status=CatalogStatus.SOURCE_OPEN,
        claimed_resolution=False,
        independently_checked_resolution=False,
        requires_semantic_readback=False,
        formalization_available=False,
        raw_body_sha256=HEX64_A,
    )
    job = enc.encode(proj, context=EncoderContext())
    assert job.supported is True and job.solver_id == "graph_nauty_isomorph_free"
    bad_job = enc.encode(
        proj.model_copy(update={"statement_summary": "GRAPH_NAUTY_JSON:{bad}"}),
        context=EncoderContext(),
    )
    assert bad_job.supported is False
    titled = proj.model_copy(update={"statement_summary": f"Ramsey 5. {proj.statement_summary}"})
    assert enc.encode(titled, context=EncoderContext()).supported is False

    # Negative controls: missing binaries, invalid payload, missing cpp, decode/verify errors
    no_bin = GraphNautySolverPlugin(which_fn=lambda _b: None)
    assert no_bin.solve(req_w).outcome is SolverOutcomeStatus.UNSUPPORTED
    assert (
        plugin.solve(req_w.model_copy(update={"payload_json": "{bad"})).outcome
        is SolverOutcomeStatus.ERROR
    )
    no_cpp = GraphNautySolverPlugin(cpp_source=tmp_path / "missing.cpp", cache_dir=tmp_path / "c2")
    assert no_cpp.solve(req_w).outcome is SolverOutcomeStatus.ERROR

    # Expired monotonic budget returns TIMEOUT
    expired_budget = MonotonicBudget(started_monotonic=0.0, budget_seconds=0.0001)
    assert plugin.solve(req_w, budget=expired_budget).outcome is SolverOutcomeStatus.TIMEOUT

    # Decode & artifact verifier edge checks
    for bad_g6 in ("", "!", "?", "D!", "D"):
        with pytest.raises(ValueError):
            decode_graph6_python(bad_g6)
    art_w = GraphNautyArtifact.model_validate_json(
        (Path(req_w.work_dir) / "graph_nauty_artifact.json").read_text("utf-8")
    )
    assert verify_graph_nauty_artifact(art_w, spec_o)[0] is False
    assert (
        verify_graph_witness_against_spec(
            GraphNautyRawOutput(mode="ramsey_avoid", checked_graphs=1, found=False, n=0, edges=0),
            spec_w,
        )[0]
        is False
    )
    # Wrong scope on consumer receipt verify
    assert (
        verify_receipt_for_request_budgeted(
            res_w.model_copy(update={"claim_scope": ClaimScope.COMPLETE_THEOREM}),
            req=req_w,
            expected_solver_id="graph_nauty_isomorph_free",
            expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
        ).verified
        is False
    )
    assert (
        verify_receipt_for_request_budgeted(
            res_w.model_copy(update={"claim_scope": ClaimScope.CERTIFIED_FINITE_OBSTRUCTION}),
            req=req_w,
            expected_solver_id="graph_nauty_isomorph_free",
            expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
        ).verified
        is False
    )


def test_export_rehydrate_manifest_and_cli(tmp_path: Path) -> None:
    lean_base = tmp_path / "lean_base"
    lean_base.mkdir()
    (lean_base / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
    (lean_base / "lake-manifest.json").write_text('{"v":1}\n', encoding="utf-8")

    # Synthetic campaign dir with failing Lean base to cover error path & seal checks cleanly
    cdir = tmp_path / "campaigns" / "c1"
    cdir.mkdir(parents=True)
    (cdir / "Statement.lean").write_text("def P : Prop := True\n", encoding="utf-8")
    (cdir / "Proof.lean").write_text("import Statement\ntheorem p : P := trivial\n", "utf-8")
    lock = create_statement_lock(
        root_dir=cdir,
        problem_id="p1",
        variant="main",
        primary_source_url="https://example.test/p1",
        primary_source_locator="sec 1",
        canonical_module="Statement",
        canonical_prop="P",
        lean_toolchain="leanprover/lean4:v4.33.1",
        lake_manifest_sha256=compute_sha256(lean_base / "lake-manifest.json"),
        relative_paths=("Statement.lean",),
    )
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
            max_actions=10,
            max_wall_seconds=60.0,
            max_storage_bytes=1024 * 1024,
            max_tokens=1000,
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
        ),
    )
    (cdir / "state.json").write_text(state.model_dump_json(), encoding="utf-8")

    # Demo lock
    demo_dir = tmp_path / "demo"
    demo_dir.mkdir()
    (demo_dir / "Statement.lean").write_text("def P : Prop := True\n", encoding="utf-8")
    (demo_dir / "Proof.lean").write_text("import Statement\ntheorem p : P := trivial\n", "utf-8")
    demo_lock = StatementLock.model_validate_json(lock.model_dump_json())
    (demo_dir / "lock.json").write_text(demo_lock.model_dump_json(), encoding="utf-8")

    e1 = ExportManifestEntry(
        target_id="c1",
        kind="campaign",
        target_dir_rel="campaigns/c1",
        export_rel_path="campaigns/c1/second_kernel_artifacts/_TargetExport.ndjson",
        export_ndjson_sha256=HEX64_A,
        export_bytes=12,
        pinned_image_digest="sha256:test",
    )
    e2 = ExportManifestEntry(
        target_id="demo1",
        kind="lean_demo",
        target_dir_rel="demo",
        export_rel_path="demo/out/_TargetExport.ndjson",
        export_ndjson_sha256=HEX64_B,
        export_bytes=12,
        pinned_image_digest="sha256:test",
        lock_rel_path="demo/lock.json",
        statement_root_rel="demo",
        proof_rel_path="demo/Proof.lean",
        proof_module="Proof",
        proof_declaration="p",
    )
    prov = ExportManifestBundle(
        pinned_image_digest="sha256:test",
        entries=(e1, e2),
        manifest_sha256="0" * 64,
    )
    bundle = prov.model_copy(update={"manifest_sha256": compute_export_manifest_sha256(prov)})
    man_p = tmp_path / "manifest.json"
    man_p.write_text(bundle.model_dump_json(indent=2) + "\n", encoding="utf-8")
    assert load_export_manifest_bundle(man_p).manifest_sha256 == bundle.manifest_sha256

    raw_m = json.loads(man_p.read_text("utf-8"))
    raw_m["pinned_image_digest"] = "tampered"
    bad_m = tmp_path / "bad_manifest.json"
    bad_m.write_text(json.dumps(raw_m), encoding="utf-8")
    with pytest.raises(LedgerIntegrityError, match="ExportManifestBundle SHA-256 mismatch"):
        load_export_manifest_bundle(bad_m)

    with pytest.raises(ValueError, match="not found"):
        rehydrate_manifest_bundle(
            man_p,
            repo_root=tmp_path,
            lean_base_dir=lean_base,
            target_id="missing",
            executing_image_digest="sha256:test",
        )

    # Missing lean toolchain triggers clean failure result (exit code 1 via CLI)
    rc_fail = cli_main(
        [
            "export",
            "rehydrate",
            "--manifest",
            str(man_p),
            "--repo-root",
            str(tmp_path),
            "--lean-base-dir",
            str(tmp_path / "no_lean"),
            "--executing-image-digest",
            "sha256:test",
        ]
    )
    assert rc_fail == 1
