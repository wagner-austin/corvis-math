"""Direct src-coverage and broken-invariant tests for host-certified outcome evaluation."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest

from erdos_verifier import ndjson_cert
from erdos_verifier.lock import compute_sha256, create_statement_lock
from math_engine import campaign_outcome_evidence
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.brain.state import (
    CampaignState,
    DualKernelReceipt,
    GoalDAG,
    GoalNode,
    ObligationEdge,
    SemanticReadbackReceipt,
    lock_closure_sha256,
)
from math_engine.campaign_metadata import CampaignTelemetryMetadata, write_campaign_metadata
from math_engine.campaign_models import (
    CampaignRunSummary,
    CampaignTargetSpec,
    compute_spec_sha256,
)
from math_engine.campaign_outcome import (
    CampaignOutcomeRefusalError,
    evaluate_campaign_outcome,
    evaluate_host_certified_outcome,
    observed_agenda_decision,
)
from math_engine.campaign_outcome_evidence import is_final_audit_authorized
from math_engine.exec_core.contracts import BudgetLedger, Mode, StopCode
from math_engine.host_verification_models import (
    HostExactWitnessVerificationReceipt,
    HostKernelVerificationReceipt,
)
from math_engine.scorecard import build_host_certified_scorecard
from math_engine.scorecard_models import OutcomeClass
from tests.host_rederive_fixtures import lean_base_dir

_PROOF_REL = "proposals/msketch_r001/ComposedProof.lean"
_NANODA_CFG = (
    json.dumps(
        {"permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "use_stdin": False}
    )
    + "\n"
)
_NANODA_OUT = "Checked 2 declarations with no typechecker errors\n"
_SYNTHETIC_EXPORT = (
    "\n".join(
        (
            '{"meta":{"format":{"version":"3.1.0"}}}',
            '{"in":1,"str":{"pre":0,"str":"P"}}',
            '{"in":2,"str":{"pre":0,"str":"_erdos_verifier_target"}}',
            '{"ie":0,"sort":0}',
            '{"ie":1,"const":{"name":1,"us":[]}}',
            '{"def":{"name":1,"levelParams":[],"type":0,"value":0,"safety":"safe"}}',
            '{"thm":{"name":2,"levelParams":[],"type":1,"value":1}}',
        )
    )
    + "\n"
).encode("utf-8")


def _build_certified_dir(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    *,
    slug: str,
    final_mode: Mode = Mode.PAUSED,
    final_activity: str | None = "ADVERSARIAL_AUDIT",
    final_stop_code: StopCode = StopCode.PAUSED_AWAITING_PROPOSAL,
    final_audit_passed: bool = False,
    final_audit_artifact_sha256: str | None = None,
    quarantine_reason: str | None = None,
    drop_readback: bool = False,
    drop_lean_receipt: bool = False,
    drop_sealed_artifact_rel_path: bool = False,
) -> tuple[Path, CampaignTargetSpec, str, str]:
    """Create a self-contained host-verified campaign directory for `def P : Prop := True`."""
    cdir = tmp_path / slug
    cdir.mkdir(parents=True, exist_ok=True)
    (cdir / "Statement.lean").write_text("def P : Prop := True\n", encoding="utf-8")
    stmt_sha = compute_sha256(cdir / "Statement.lean")

    spec = CampaignTargetSpec(
        slug=slug,
        problem_id="mathlib:Nat.add_comm",
        variant="calibration",
        canonical_module="Statement",
        canonical_prop="P",
        statement_summary="P",
        calibration_mode=True,
        canonical_writer_host="worker-a",
        prior_art_query="q",
        statement_relative_paths=("Statement.lean",),
        primary_source_url="https://example.test/p",
        primary_source_locator="L",
        proposer_id="model_sketch_proposer",
        retrieval_excluded_premises=("Nat.mul_comm",),
    )
    (cdir / "spec.json").write_text(spec.model_dump_json(indent=2) + "\n", encoding="utf-8")
    lb = lean_base_dir(tmp_path)
    lock = create_statement_lock(
        root_dir=cdir,
        problem_id=spec.problem_id,
        variant=spec.variant,
        canonical_module=spec.canonical_module,
        canonical_prop=spec.canonical_prop,
        lean_toolchain=(lb / "lean-toolchain").read_text(encoding="utf-8").strip(),
        lake_manifest_sha256=compute_sha256(lb / "lake-manifest.json"),
        relative_paths=spec.statement_relative_paths,
        primary_source_url=spec.primary_source_url,
        primary_source_locator=spec.primary_source_locator,
    )
    (cdir / "lock.json").write_text(lock.model_dump_json(indent=2) + "\n", encoding="utf-8")
    closure_sha = lock_closure_sha256(lock)
    rb = SemanticReadbackReceipt(
        statement_sha256=stmt_sha,
        readback_sha256=stmt_sha,
        lock_closure_sha256=closure_sha,
        reviewer_id="codex",
        verdict="GO",
        summary="matches P",
    )
    (cdir / "readback_receipt.json").write_text(rb.model_dump_json(indent=2) + "\n", "utf-8")
    write_campaign_metadata(
        cdir, CampaignTelemetryMetadata(slug=slug, spec_sha256=compute_spec_sha256(spec))
    )

    proof_text = "import Statement\ntheorem target_proof : P := trivial\n"
    proof_path = cdir / _PROOF_REL
    proof_path.parent.mkdir(parents=True, exist_ok=True)
    proof_path.write_text(proof_text, encoding="utf-8")
    proof_sha = compute_sha256(proof_path)

    blob_rel = f"sealed_artifacts/{proof_sha}.blob"
    (cdir / blob_rel).parent.mkdir(parents=True, exist_ok=True)
    (cdir / blob_rel).write_text(proof_text, encoding="utf-8")

    cert_dir = cdir / "second_kernel_artifacts"
    cert_dir.mkdir(exist_ok=True)
    exp_f = cert_dir / "_TargetExport.ndjson"
    cfg_f = cert_dir / "nanoda_config.json"
    out_f = cert_dir / "nanoda.stdout.txt"
    exp_f.write_bytes(_SYNTHETIC_EXPORT)
    cfg_f.write_text(_NANODA_CFG, encoding="utf-8")
    out_f.write_text(_NANODA_OUT, encoding="utf-8")
    exp_sha = hashlib.sha256(_SYNTHETIC_EXPORT).hexdigest()
    ref_sha = "e" * 64
    core_sha = ndjson_cert.PINNED_CORE_REF_SHA256
    monkeypatch.setattr(campaign_outcome_evidence, "PINNED_CORE_REF_SHA256", core_sha)

    host_rec = HostKernelVerificationReceipt(
        schema_version=2,
        verified=True,
        target_declaration="_erdos_verifier_target",
        export_ndjson_sha256=exp_sha,
        proof_blob_sha256=proof_sha,
        statement_sha256=stmt_sha,
        statement_ref_sha256=ref_sha,
        core_ref_sha256=core_sha,
        axioms=(),
        forbidden_constants_checked=("Nat.add_comm", "Nat.mul_comm"),
        statement_closure_excluded_premises=(),
        checked_constants_count=2,
        detail="host_kernel_verified",
        verified_utc="2026-12-25T00:00:00+00:00",
    )
    (cdir / "host_kernel_verification.json").write_text(
        host_rec.model_dump_json(indent=2) + "\n", encoding="utf-8"
    )

    cert = DualKernelReceipt(
        statement_sha256=stmt_sha,
        lock_closure_sha256=closure_sha,
        proof_artifact_sha256=proof_sha,
        primary_lean_passed=True,
        stock_replay_passed=True,
        all_owned_expr_passed=True,
        second_kernel_status="PASS",
        second_kernel_detail="ok",
        dual_kernel_certified=True,
        retained_artifact_dir="second_kernel_artifacts",
        export_ndjson_sha256=exp_sha,
        config_json_sha256=compute_sha256(cfg_f),
        kernel_stdout_sha256=compute_sha256(out_f),
    )
    dag = GoalDAG(
        root_id="root",
        nodes=(
            GoalNode(node_id="root", kind="root", status="active", statement="P"),
            GoalNode(node_id="formal_proof", kind="formalization", status="proved", statement="P"),
        ),
        edges=(
            ObligationEdge(
                source_id="formal_proof", dependent_user_id="root", obligation_kind="entails"
            ),
        ),
    )
    audit_sha = (
        proof_sha
        if final_audit_passed and final_audit_artifact_sha256 is None
        else final_audit_artifact_sha256
    )
    state = CampaignState(
        slug=slug,
        canonical_writer_host="worker-a",
        calibration_mode=True,
        novelty_claim_allowed=False,
        statement_lock=lock,
        readback_receipt=None if drop_readback else rb,
        prior_art_screened=True,
        mathlib_recon_passed=True,
        finite_probe_completed=True,
        goal_dag=dag,
        lean_status="full",
        sealed_artifact_rel_path=None if drop_sealed_artifact_rel_path else _PROOF_REL,
        sealed_artifact_sha256=proof_sha,
        sealed_blob_rel_path=blob_rel,
        dual_kernel_receipt=cert,
        final_audit_passed=final_audit_passed,
        final_audit_artifact_sha256=audit_sha,
        quarantine_reason=quarantine_reason,
        active_activity=final_activity,
        budget_ledger=BudgetLedger(
            max_actions=10,
            max_wall_seconds=60.0,
            max_storage_bytes=1 << 20,
            max_tokens=1 << 20,
        ),
        revision=2,
    )
    (cdir / "state.json").write_text(state.model_dump_json(indent=2) + "\n", encoding="utf-8")
    (cdir / "journal.jsonl").write_text("", encoding="utf-8")

    summary = CampaignRunSummary(
        slug=slug,
        final_mode=final_mode.value,
        final_activity=final_activity,
        final_stop_code=final_stop_code.value,
        statement_sha256=stmt_sha,
        lock_closure_sha256=closure_sha,
        prior_art_hits=0,
        prior_art_gaps=0,
        mathlib_all_present=True,
        lean_report_passed=True,
        sealed_artifact_sha256=proof_sha,
        revision=2,
    )
    (cdir / "run_summary.json").write_text(summary.model_dump_json(indent=2) + "\n", "utf-8")
    if not drop_lean_receipt:
        rep = SharedLeanVerificationReport(
            problem_id=spec.problem_id,
            proof_module="ComposedSketchProof",
            proof_declaration="target_proof",
            canonical_prop=spec.canonical_prop,
            lock_verified=True,
            static_findings=(),
            all_owned_expr_passed=True,
            stock_replay_passed=True,
            forbidden_constants_checked=("Nat.add_comm", "Nat.mul_comm"),
            passed=True,
            stdout="",
            stderr="",
        )
        (cdir / "lean_verification_receipt.json").write_text(
            rep.model_dump_json(indent=2) + "\n", encoding="utf-8"
        )
    return cdir, spec, proof_sha, ref_sha


def test_is_final_audit_authorized_checks_exact_host_hash() -> None:
    """Host audit authorization requires a non-None hash matching the authorized set."""
    sha = "a" * 64
    assert is_final_audit_authorized(None, ()) is False
    assert is_final_audit_authorized(sha, ()) is False
    assert is_final_audit_authorized(sha, ("b" * 64,)) is False
    assert is_final_audit_authorized(sha, ("b" * 64, sha)) is True


def test_build_host_certified_scorecard_admits_awaiting_audit_and_authorized_goal(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Both admitted host-certified dispositions produce verified/unverified scorecards cleanly."""
    cdir, spec, proof_sha, ref_sha = _build_certified_dir(tmp_path, monkeypatch, slug="await_ok")
    card_wait, disp_wait = build_host_certified_scorecard(
        cdir,
        spec=spec,
        rederive=observed_agenda_decision(cdir, spec, lean_base_dir(tmp_path)),
        expected_statement_ref_sha256=ref_sha,
        authorized_final_audit_shas=(),
    )
    assert disp_wait == "awaiting_final_audit"
    assert card_wait.outcome_class is OutcomeClass.AWAITING_EXTERNAL_INPUT
    assert card_wait.verified is False
    assert card_wait.sealed_artifact_sha256 == proof_sha

    cdir_g, spec_g, proof_g, ref_g = _build_certified_dir(
        tmp_path,
        monkeypatch,
        slug="goal_ok",
        final_mode=Mode.COMPLETE,
        final_activity="ADVERSARIAL_AUDIT",
        final_stop_code=StopCode.GOAL_VERIFIED,
        final_audit_passed=True,
    )
    with pytest.raises(CampaignOutcomeRefusalError, match="not authorized"):
        build_host_certified_scorecard(
            cdir_g,
            spec=spec_g,
            rederive=observed_agenda_decision(cdir_g, spec_g, lean_base_dir(tmp_path)),
            expected_statement_ref_sha256=ref_g,
            authorized_final_audit_shas=(),
        )
    card_g, disp_g = build_host_certified_scorecard(
        cdir_g,
        spec=spec_g,
        rederive=observed_agenda_decision(cdir_g, spec_g, lean_base_dir(tmp_path)),
        expected_statement_ref_sha256=ref_g,
        authorized_final_audit_shas=(proof_g,),
    )
    assert disp_g == "goal_verified"
    assert card_g.outcome_class is OutcomeClass.COMPLETE_THEOREM
    assert card_g.verified is True


def test_evaluate_host_certified_outcome_refuses_all_tamper_branches(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Every refusal branch in evaluate_host_certified_outcome fails closed with exact detail."""
    # 1) Unadmitted disposition (PAUSED / PROOF_CAMPAIGN / PAUSED_AWAITING_PROPOSAL).
    cdir_u, spec_u, _, ref_u = _build_certified_dir(
        tmp_path, monkeypatch, slug="unadmitted", final_activity="PROOF_CAMPAIGN"
    )
    with pytest.raises(
        CampaignOutcomeRefusalError,
        match="unadmitted disposition PAUSED/PROOF_CAMPAIGN/PAUSED_AWAITING_PROPOSAL",
    ):
        evaluate_host_certified_outcome(
            cdir_u,
            spec=spec_u,
            rederive=observed_agenda_decision(cdir_u, spec_u, lean_base_dir(tmp_path)),
            expected_statement_ref_sha256=ref_u,
        )

    # 2) Quarantined state (decision.stop is not None) contrasted with plain outcome evaluator.
    cdir_q, spec_q, _, ref_q = _build_certified_dir(
        tmp_path, monkeypatch, slug="quarantined", quarantine_reason="tamper"
    )
    rederive_q = observed_agenda_decision(cdir_q, spec_q, lean_base_dir(tmp_path))
    assert evaluate_campaign_outcome(
        cdir_q, spec=spec_q, rederive=rederive_q
    ).outcome_class is OutcomeClass.AWAITING_EXTERNAL_INPUT
    with pytest.raises(CampaignOutcomeRefusalError, match="QUARANTINED/HASH_MISMATCH"):
        evaluate_host_certified_outcome(
            cdir_q, spec=spec_q, rederive=rederive_q, expected_statement_ref_sha256=ref_q
        )

    # 3) Missing readback (decision.stop is None -> agenda decides INTAKE_NOVELTY).
    cdir_r, spec_r, _, ref_r = _build_certified_dir(
        tmp_path, monkeypatch, slug="no_readback", drop_readback=True
    )
    with pytest.raises(CampaignOutcomeRefusalError, match="INTAKE_NOVELTY"):
        evaluate_host_certified_outcome(
            cdir_r,
            spec=spec_r,
            rederive=observed_agenda_decision(cdir_r, spec_r, lean_base_dir(tmp_path)),
            expected_statement_ref_sha256=ref_r,
        )

    # 4) Missing theorem evidence on awaiting-audit (missing lean verification receipt).
    cdir_m, spec_m, _, ref_m = _build_certified_dir(
        tmp_path, monkeypatch, slug="no_lean_rec", drop_lean_receipt=True
    )
    with pytest.raises(CampaignOutcomeRefusalError, match="lean verification receipt"):
        evaluate_host_certified_outcome(
            cdir_m,
            spec=spec_m,
            rederive=observed_agenda_decision(cdir_m, spec_m, lean_base_dir(tmp_path)),
            expected_statement_ref_sha256=ref_m,
        )

    # 5) Null sealed_artifact_rel_path refused on BOTH awaiting_final_audit and GOAL_VERIFIED.
    cdir_na, spec_na, _, ref_na = _build_certified_dir(
        tmp_path, monkeypatch, slug="await_no_rel", drop_sealed_artifact_rel_path=True
    )
    with pytest.raises(CampaignOutcomeRefusalError, match="sealed artifact path"):
        evaluate_host_certified_outcome(
            cdir_na,
            spec=spec_na,
            rederive=observed_agenda_decision(cdir_na, spec_na, lean_base_dir(tmp_path)),
            expected_statement_ref_sha256=ref_na,
        )

    cdir_ng, spec_ng, proof_ng, ref_ng = _build_certified_dir(
        tmp_path,
        monkeypatch,
        slug="goal_no_rel",
        final_mode=Mode.COMPLETE,
        final_activity="ADVERSARIAL_AUDIT",
        final_stop_code=StopCode.GOAL_VERIFIED,
        final_audit_passed=True,
        drop_sealed_artifact_rel_path=True,
    )
    with pytest.raises(CampaignOutcomeRefusalError, match="sealed artifact path"):
        evaluate_host_certified_outcome(
            cdir_ng,
            spec=spec_ng,
            rederive=observed_agenda_decision(cdir_ng, spec_ng, lean_base_dir(tmp_path)),
            expected_statement_ref_sha256=ref_ng,
            authorized_final_audit_shas=(proof_ng,),
        )


def test_exact_witness_route_requires_host_verification_and_refuses_mixed_export(
    tmp_path: Path,
) -> None:
    """Exact-witness route requires host_exact_witness_verification.json & refuses mixed exports."""
    cdir = tmp_path / "wit_camp"
    cdir.mkdir()
    (cdir / "Statement.lean").write_text("def P : Prop := True\n", encoding="utf-8")
    wit_bytes = b'{"counterexample": [1, 2, 3]}\n'
    (cdir / "witness.json").write_bytes(wit_bytes)
    wit_sha = hashlib.sha256(wit_bytes).hexdigest()
    (cdir / "sealed_artifacts").mkdir()
    (cdir / "sealed_artifacts" / f"{wit_sha}.blob").write_bytes(wit_bytes)
    lb = tmp_path / "lb"
    lb.mkdir()
    (lb / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
    (lb / "lake-manifest.json").write_text("{}\n", encoding="utf-8")
    spec = CampaignTargetSpec(
        slug="wit_camp",
        problem_id="erdos-wit-1",
        variant="main",
        statement_summary="Witness test",
        infinite_domain=False,
        calibration_mode=True,
        canonical_writer_host="worker-a",
        canonical_module="Statement",
        canonical_prop="P",
        statement_relative_paths=("Statement.lean",),
        primary_source_url="https://example.test/wit",
        primary_source_locator="L1",
        prior_art_query="wit",
        exact_witness_file_rel="witness.json",
        exact_witness_verifier_cmd=("python3", "check.py"),
    )
    lock = create_statement_lock(
        root_dir=cdir,
        problem_id=spec.problem_id,
        variant=spec.variant,
        canonical_module=spec.canonical_module,
        canonical_prop=spec.canonical_prop,
        lean_toolchain="leanprover/lean4:v4.33.1",
        lake_manifest_sha256=compute_sha256(lb / "lake-manifest.json"),
        relative_paths=spec.statement_relative_paths,
        primary_source_url=spec.primary_source_url,
        primary_source_locator=spec.primary_source_locator,
    )
    (cdir / "lock.json").write_text(lock.model_dump_json(indent=2) + "\n", encoding="utf-8")
    stmt_sha = lock.statement_files[0].sha256
    closure_sha = lock_closure_sha256(lock)
    dag = (
        GoalDAG(
            root_id="root",
            nodes=(
                GoalNode(
                    node_id="root",
                    kind="root",
                    status="active",
                    statement="P",
                    infinite_domain=False,
                ),
            ),
            edges=(),
        )
        .with_node(
            GoalNode(
                node_id="exact_witness",
                kind="counterexample_probe",
                status="proved",
                statement="P",
                evidence_paths=("witness.json",),
            )
        )
        .with_edge(
            ObligationEdge(
                source_id="exact_witness", dependent_user_id="root", obligation_kind="refutes"
            )
        )
    )
    state = CampaignState(
        slug=spec.slug,
        canonical_writer_host="worker-a",
        calibration_mode=True,
        novelty_claim_allowed=False,
        statement_lock=lock,
        readback_receipt=SemanticReadbackReceipt(
            statement_sha256=stmt_sha,
            readback_sha256=stmt_sha,
            lock_closure_sha256=closure_sha,
            reviewer_id="codex",
            verdict="GO",
            summary="ok",
        ),
        prior_art_screened=True,
        mathlib_recon_passed=True,
        finite_probe_completed=True,
        goal_dag=dag,
        sealed_artifact_sha256=wit_sha,
        sealed_artifact_rel_path="witness.json",
        sealed_blob_rel_path=f"sealed_artifacts/{wit_sha}.blob",
        dual_kernel_receipt=None,
        final_audit_passed=True,
        final_audit_artifact_sha256=wit_sha,
        budget_ledger=BudgetLedger(
            max_actions=10, max_wall_seconds=60.0, max_storage_bytes=10**6, max_tokens=10**6
        ),
    )
    (cdir / "state.json").write_text(state.model_dump_json(indent=2) + "\n", encoding="utf-8")
    summary = CampaignRunSummary(
        slug=spec.slug,
        final_mode=Mode.COMPLETE.value,
        final_activity="ADVERSARIAL_AUDIT",
        final_stop_code=StopCode.GOAL_VERIFIED.value,
        statement_sha256=stmt_sha,
        lock_closure_sha256=closure_sha,
        prior_art_hits=0,
        prior_art_gaps=0,
        mathlib_all_present=True,
        witness_verified=True,
        sealed_artifact_sha256=wit_sha,
        revision=0,
    )
    (cdir / "run_summary.json").write_text(summary.model_dump_json(indent=2) + "\n", "utf-8")
    write_campaign_metadata(
        cdir, CampaignTelemetryMetadata(slug=spec.slug, spec_sha256=compute_spec_sha256(spec))
    )
    rederive = observed_agenda_decision(cdir, spec, lb)
    pres = PreservedReceipt(
        kind="exact_witness",
        problem_id=spec.problem_id,
        run_id="r1",
        head_sha="a" * 40,
        verified=True,
        artifact_sha256=wit_sha,
        detail="ok",
    )

    # 1) Missing exact_witness_receipt.json -> refused.
    with pytest.raises(CampaignOutcomeRefusalError, match=r"exact_witness_receipt\.json"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=rederive)
    # Bad exact_witness_receipt (unverified / wrong artifact_sha256).
    (cdir / "exact_witness_receipt.json").write_text(
        pres.model_copy(update={"verified": False}).model_dump_json(), "utf-8"
    )
    with pytest.raises(CampaignOutcomeRefusalError, match=r"verified exact_witness_receipt\.json"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=rederive)
    (cdir / "exact_witness_receipt.json").write_text(
        pres.model_copy(update={"artifact_sha256": "0" * 64}).model_dump_json(), "utf-8"
    )
    with pytest.raises(CampaignOutcomeRefusalError, match="witness receipt artifact"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=rederive)
    (cdir / "exact_witness_receipt.json").write_text(pres.model_dump_json(), "utf-8")

    # 2) Missing host_exact_witness_verification.json -> refused by default, allowed with False.
    with pytest.raises(CampaignOutcomeRefusalError, match="host exact-witness verification"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=rederive)
    assert (
        evaluate_campaign_outcome(
            cdir, spec=spec, rederive=rederive, require_host_verification=False
        ).verified
        is True
    )

    # 3) Malformed / mismatched host receipt -> refused.
    hpath = cdir / campaign_outcome_evidence.HOST_EXACT_WITNESS_RECEIPT_REL
    hpath.write_text("{bad", encoding="utf-8")
    with pytest.raises(CampaignOutcomeRefusalError, match="host exact-witness verification"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=rederive)
    hrec = HostExactWitnessVerificationReceipt(
        schema_version=1,
        verified=True,
        problem_id=spec.problem_id,
        witness_rel_path="witness.json",
        witness_sha256=wit_sha,
        verifier_cmd=spec.exact_witness_verifier_cmd,
        detail="host ok",
        verified_utc="2026-12-25T00:00:00Z",
    )
    hpath.write_text(hrec.model_copy(update={"verified": False}).model_dump_json(), "utf-8")
    with pytest.raises(CampaignOutcomeRefusalError, match="matching host exact-witness"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=rederive)
    hpath.write_text(hrec.model_dump_json(), encoding="utf-8")

    # 4) Valid host witness receipt -> accepted by evaluate_campaign_outcome & host_certified!
    assert evaluate_campaign_outcome(cdir, spec=spec, rederive=rederive).verified is True
    out_hc, disp_hc = evaluate_host_certified_outcome(
        cdir, spec=spec, rederive=rederive, authorized_final_audit_shas=(wit_sha,)
    )
    assert out_hc.verified is True and disp_hc == "goal_verified"

    # 5) Mixed _TargetExport.ndjson alongside witness route -> refused!
    (cdir / "second_kernel_artifacts").mkdir()
    exp = cdir / "second_kernel_artifacts" / "_TargetExport.ndjson"
    exp.write_text("{}\n", encoding="utf-8")
    with pytest.raises(CampaignOutcomeRefusalError, match="unmixed exact-witness"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=rederive)
    exp.unlink()

    # 6) Modified or missing witness file -> refused by agenda AND defense-in-depth host check!
    saved_ok = rederive(state)
    (cdir / "witness.json").write_bytes(b"tampered\n")
    with pytest.raises(CampaignOutcomeRefusalError, match="Sealed artifact drift"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=rederive)
    with pytest.raises(CampaignOutcomeRefusalError, match="host witness file digest"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=lambda _s: saved_ok)
    (cdir / "witness.json").unlink()
    with pytest.raises(CampaignOutcomeRefusalError, match="host witness file"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=lambda _s: saved_ok)
