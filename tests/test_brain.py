"""Strict behavioral unit tests for math_engine.brain (100% statement + branch coverage)."""

from __future__ import annotations

import pytest
from pydantic import ValidationError

from erdos_verifier.models import FileHashEntry, StatementLock
from math_engine.brain import (
    ActivityName,
    CampaignAgenda,
    CampaignState,
    CampaignView,
    DualKernelReceipt,
    GoalDAG,
    GoalDagError,
    GoalNode,
    ObligationEdge,
    PriorArtResolutionReceipt,
    ReleaseReason,
    SecondKernelStatus,
    SemanticReadbackReceipt,
    canonical_statement_sha256,
    default_activity_catalog,
    evaluate_global_reflexes,
    lock_closure_sha256,
)
from math_engine.exec_core import BudgetLedger, Mode, Receipt, ReceiptStatus, StopCode

SHA_STMT = "a" * 64
SHA_DEF = "d" * 64
SHA_PROOF = "b" * 64
SHA_MAN = "c" * 64
SHA_OTHER = "e" * 64


def _lock(*, with_defs: bool = True) -> StatementLock:
    files = (
        (
            FileHashEntry(path="Definitions.lean", sha256=SHA_DEF),
            FileHashEntry(path="Statement.lean", sha256=SHA_STMT),
        )
        if with_defs
        else (FileHashEntry(path="Statement.lean", sha256=SHA_STMT),)
    )
    return StatementLock(
        problem_id="p1",
        variant="main",
        canonical_module="Statement",
        canonical_prop="Target",
        lean_toolchain="leanprover/lean4:v4.33.1",
        lake_manifest_sha256=SHA_MAN,
        statement_files=files,
        primary_source_url="https://example.org/p1",
        primary_source_locator="Section 1",
    )


def _budget(*, used_actions: int = 0) -> BudgetLedger:
    return BudgetLedger(
        max_actions=10,
        used_actions=used_actions,
        max_wall_seconds=60.0,
        max_storage_bytes=4096,
        max_tokens=1000,
    )


def _dual(
    *,
    second_status: SecondKernelStatus = "PASS",
    primary: bool = True,
    replay: bool = True,
    expr: bool = True,
    certified: bool | None = None,
    stmt_sha: str = SHA_STMT,
    proof_sha: str = SHA_PROOF,
    closure_sha: str | None = None,
) -> DualKernelReceipt:
    cert = (
        certified
        if certified is not None
        else (primary and replay and expr and second_status == "PASS")
    )
    return DualKernelReceipt(
        statement_sha256=stmt_sha,
        lock_closure_sha256=closure_sha,
        proof_artifact_sha256=proof_sha,
        primary_lean_passed=primary,
        stock_replay_passed=replay,
        all_owned_expr_passed=expr,
        second_kernel_status=second_status,
        second_kernel_detail=f"status={second_status}",
        dual_kernel_certified=cert,
    )


def _base_state(
    *,
    dag: GoalDAG | None = None,
    lock: StatementLock | None = None,
    with_lock: bool = True,
    readback: SemanticReadbackReceipt | None = None,
    prior_screened: bool = True,
    recon: bool = True,
    finite_done: bool = True,
    sealed_sha: str | None = None,
    dual: DualKernelReceipt | None = None,
    audit_ok: bool = False,
    audit_sha: str | None = None,
    calibration: bool = False,
    quarantine: str | None = None,
    used_actions: int = 0,
) -> CampaignState:
    actual_lock = lock if lock is not None else (_lock() if with_lock else None)
    actual_dag = dag or GoalDAG(
        root_id="root",
        nodes=(GoalNode(node_id="root", kind="root", statement="Target"),),
    )
    actual_rb = readback
    if actual_rb is None and actual_lock is not None:
        actual_rb = SemanticReadbackReceipt(
            statement_sha256=SHA_STMT,
            readback_sha256=SHA_STMT,
            lock_closure_sha256=lock_closure_sha256(actual_lock),
            reviewer_id="codex",
            verdict="GO",
            summary="matches",
        )
    return CampaignState(
        slug="p1",
        canonical_writer_host="worker-a",
        calibration_mode=calibration,
        novelty_claim_allowed=not calibration,
        statement_lock=actual_lock,
        readback_receipt=actual_rb,
        prior_art_screened=prior_screened,
        mathlib_recon_passed=recon,
        finite_probe_completed=finite_done,
        goal_dag=actual_dag,
        budget_ledger=_budget(used_actions=used_actions),
        sealed_artifact_sha256=sealed_sha,
        dual_kernel_receipt=dual,
        final_audit_passed=audit_ok,
        final_audit_artifact_sha256=audit_sha,
        quarantine_reason=quarantine,
    )


def test_goal_dag_invariants_cascade_and_discharge() -> None:
    with pytest.raises(ValidationError):
        ObligationEdge(source_id="a", dependent_user_id="a", obligation_kind="entails")
    with pytest.raises(ValidationError):
        GoalDAG(
            root_id="root",
            nodes=(
                GoalNode(node_id="root", kind="root", statement="T"),
                GoalNode(node_id="root", kind="root", statement="T"),
            ),
        )
    with pytest.raises(ValidationError):
        GoalDAG(
            root_id="missing",
            nodes=(GoalNode(node_id="root", kind="root", statement="T"),),
        )
    with pytest.raises(ValidationError):
        GoalDAG(
            root_id="sub",
            nodes=(GoalNode(node_id="sub", kind="sublemma", statement="S"),),
        )
    with pytest.raises(ValidationError):
        GoalDAG(
            root_id="root",
            nodes=(GoalNode(node_id="root", kind="root", statement="T"),),
            edges=(
                ObligationEdge(
                    source_id="ghost", dependent_user_id="root", obligation_kind="entails"
                ),
            ),
        )

    dag = GoalDAG(
        root_id="root",
        nodes=(
            GoalNode(node_id="root", kind="root", statement="T"),
            GoalNode(node_id="l1", kind="sublemma", statement="L1", assumptions=("A1",)),
            GoalNode(node_id="l2", kind="sublemma", statement="L2", assumptions=("A2",)),
            GoalNode(node_id="l3", kind="sublemma", statement="L3"),
        ),
        edges=(
            ObligationEdge(source_id="l1", dependent_user_id="l3", obligation_kind="entails"),
            ObligationEdge(source_id="l1", dependent_user_id="l2", obligation_kind="entails"),
            ObligationEdge(source_id="l2", dependent_user_id="l3", obligation_kind="entails"),
        ),
    )
    with pytest.raises(GoalDagError):
        dag.get_node("nope")
    with pytest.raises(GoalDagError):
        dag.with_node(GoalNode(node_id="l1", kind="sublemma", statement="dup"))
    with pytest.raises(GoalDagError):
        dag.with_edge(
            ObligationEdge(source_id="l1", dependent_user_id="l2", obligation_kind="entails")
        )
    with pytest.raises(GoalDagError):
        dag.with_edge(
            ObligationEdge(source_id="l3", dependent_user_id="l1", obligation_kind="entails")
        )

    # Diamond with l1 queued twice from both l3 and l2 hits revisit branches
    dag_rev = GoalDAG(
        root_id="root",
        nodes=(
            GoalNode(node_id="root", kind="root", statement="T"),
            GoalNode(node_id="a", kind="sublemma", statement="A", assumptions=("A1",)),
            GoalNode(node_id="b", kind="sublemma", statement="B"),
            GoalNode(node_id="c", kind="sublemma", statement="C", assumptions=("A2",)),
            GoalNode(node_id="d", kind="sublemma", statement="D"),
        ),
        edges=(
            ObligationEdge(source_id="a", dependent_user_id="b", obligation_kind="entails"),
            ObligationEdge(source_id="a", dependent_user_id="c", obligation_kind="entails"),
            ObligationEdge(source_id="b", dependent_user_id="d", obligation_kind="entails"),
            ObligationEdge(source_id="c", dependent_user_id="d", obligation_kind="entails"),
        ),
    )
    assert dag_rev.effective_assumptions("d") == ("A1", "A2")
    assert dag.effective_assumptions("l3") == ("A1", "A2")
    assert len(dag.open_attackable_nodes()) == 3

    # Mark status preserves deduplicated evidence
    marked = dag.mark_node_status("l1", "active", evidence_path="e1.json")
    marked = marked.mark_node_status("l1", "active", evidence_path="e1.json")
    assert marked.get_node("l1").evidence_paths == ("e1.json",)

    # Root discharge rules
    d2 = GoalDAG(
        root_id="root",
        nodes=(
            GoalNode(node_id="root", kind="root", statement="T", infinite_domain=True),
            GoalNode(node_id="sup", kind="sublemma", status="proved", statement="S"),
            GoalNode(node_id="open_f", kind="formalization", status="open", statement="F"),
            GoalNode(
                node_id="extra",
                kind="formalization",
                status="proved",
                statement="E",
                assumptions=("False",),
            ),
            GoalNode(node_id="no_ev", kind="counterexample_probe", status="proved", statement="W"),
            GoalNode(
                node_id="bounded", kind="counterexample_probe", status="proved", statement="U"
            ),
            GoalNode(node_id="sub_ent", kind="sublemma", status="proved", statement="Sub"),
            GoalNode(node_id="unver_red", kind="reduction", status="proved", statement="R"),
        ),
        edges=(
            ObligationEdge(source_id="sup", dependent_user_id="root", obligation_kind="supports"),
            ObligationEdge(source_id="open_f", dependent_user_id="root", obligation_kind="entails"),
            ObligationEdge(source_id="extra", dependent_user_id="root", obligation_kind="entails"),
            ObligationEdge(source_id="no_ev", dependent_user_id="root", obligation_kind="refutes"),
            ObligationEdge(
                source_id="bounded", dependent_user_id="root", obligation_kind="entails"
            ),
            ObligationEdge(
                source_id="sub_ent", dependent_user_id="root", obligation_kind="entails"
            ),
            ObligationEdge(
                source_id="unver_red", dependent_user_id="root", obligation_kind="reduces_to"
            ),
        ),
    )
    assert not d2.can_discharge_root()[0]

    # Verified reduction discharges root
    d_red = d2.with_node(
        GoalNode(node_id="ver_red", kind="reduction", status="proved", statement="R2")
    ).with_edge(
        ObligationEdge(
            source_id="ver_red",
            dependent_user_id="root",
            obligation_kind="reduces_to",
            verified_reduction_receipt_sha256=SHA_PROOF,
        )
    )
    assert d_red.can_discharge_root()[0]

    # Exact witness discharges root
    d_wit = GoalDAG(
        root_id="root",
        nodes=(
            GoalNode(node_id="root", kind="root", statement="T"),
            GoalNode(
                node_id="w",
                kind="counterexample_probe",
                status="proved",
                statement="W",
                evidence_paths=("w.json",),
            ),
        ),
        edges=(ObligationEdge(source_id="w", dependent_user_id="root", obligation_kind="refutes"),),
    )
    assert d_wit.can_discharge_root()[0]

    # Formal provider discharges root
    d_form = GoalDAG(
        root_id="root",
        nodes=(
            GoalNode(node_id="root", kind="root", statement="T"),
            GoalNode(node_id="formal", kind="formalization", status="proved", statement="T"),
            GoalNode(node_id="dep", kind="sublemma", status="proved", statement="D"),
        ),
        edges=(
            ObligationEdge(source_id="formal", dependent_user_id="root", obligation_kind="entails"),
            ObligationEdge(source_id="formal", dependent_user_id="dep", obligation_kind="entails"),
        ),
    )
    assert d_form.can_discharge_root()[0]


def test_lock_identity_state_invariants_and_reflexes() -> None:
    lock = _lock(with_defs=True)
    assert canonical_statement_sha256(lock) == SHA_STMT
    bad_lock = lock.model_copy(update={"canonical_module": "MissingMod"})
    with pytest.raises(ValueError, match="MissingMod"):
        canonical_statement_sha256(bad_lock)

    with pytest.raises(ValidationError):
        _dual(second_status="REJECT", certified=True)
    with pytest.raises(ValidationError):
        CampaignState(
            slug="c",
            canonical_writer_host="worker-a",
            calibration_mode=True,
            novelty_claim_allowed=True,
            goal_dag=GoalDAG(
                root_id="r", nodes=(GoalNode(node_id="r", kind="root", statement="T"),)
            ),
            budget_ledger=_budget(),
        )
    with pytest.raises(ValidationError):
        _base_state(sealed_sha=SHA_PROOF, audit_ok=True, audit_sha=SHA_OTHER)

    unlocked = _base_state(with_lock=False)
    assert unlocked.primary_statement_sha256() is None
    assert unlocked.current_lock_closure_sha256() is None

    st = _base_state(
        dag=GoalDAG(
            root_id="root",
            nodes=(
                GoalNode(node_id="root", kind="root", statement="T"),
                GoalNode(node_id="f", kind="formalization", status="proved", statement="T"),
            ),
            edges=(
                ObligationEdge(source_id="f", dependent_user_id="root", obligation_kind="entails"),
            ),
        ),
        sealed_sha=SHA_PROOF,
        dual=_dual(),
        audit_ok=True,
        audit_sha=SHA_PROOF,
    )

    # Reflexes
    bad_run = evaluate_global_reflexes(
        st,
        CampaignView(
            run_id="r1",
            latest_receipt=Receipt(
                run_id="other",
                intent_sequence_id=1,
                capability="c",
                target_id="t",
                statement_sha256=SHA_STMT,
                epoch=0,
                status=ReceiptStatus.SUCCEEDED,
                detail="d",
                elapsed_seconds=0.1,
            ),
        ),
    )
    assert bad_run.triggered and bad_run.stop is not None
    assert bad_run.stop.code is StopCode.RECEIPT_MISMATCH

    bad_seq = evaluate_global_reflexes(
        st,
        CampaignView(
            run_id="r1",
            expected_intent_sequence_id=2,
            latest_receipt=Receipt(
                run_id="r1",
                intent_sequence_id=1,
                capability="c",
                target_id="t",
                statement_sha256=SHA_STMT,
                epoch=0,
                status=ReceiptStatus.SUCCEEDED,
                detail="d",
                elapsed_seconds=0.1,
            ),
        ),
    )
    assert bad_seq.triggered and bad_seq.stop is not None
    assert bad_seq.stop.code is StopCode.RECEIPT_MISMATCH

    bad_r_sha = evaluate_global_reflexes(
        st,
        CampaignView(
            run_id="r1",
            expected_intent_sequence_id=1,
            latest_receipt=Receipt(
                run_id="r1",
                intent_sequence_id=1,
                capability="c",
                target_id="t",
                statement_sha256=SHA_OTHER,
                epoch=0,
                status=ReceiptStatus.SUCCEEDED,
                detail="d",
                elapsed_seconds=0.1,
            ),
        ),
    )
    assert bad_r_sha.triggered and bad_r_sha.stop is not None
    assert bad_r_sha.stop.code is StopCode.HASH_MISMATCH

    # Matching valid receipt passes pre-mutation receipt guard without triggering quarantine
    ok_receipt = evaluate_global_reflexes(
        st,
        CampaignView(
            run_id="r1",
            expected_intent_sequence_id=1,
            latest_receipt=Receipt(
                run_id="r1",
                intent_sequence_id=1,
                capability="c",
                target_id="t",
                statement_sha256=SHA_STMT,
                epoch=0,
                status=ReceiptStatus.SUCCEEDED,
                detail="ok",
                elapsed_seconds=0.1,
            ),
        ),
    )
    assert not ok_receipt.triggered

    drift_stmt = evaluate_global_reflexes(
        st,
        CampaignView(run_id="r1", observed_statement_sha256=SHA_OTHER),
    )
    assert drift_stmt.triggered and drift_stmt.target_mode is Mode.QUARANTINED

    drift_closure = evaluate_global_reflexes(
        st,
        CampaignView(
            run_id="r1",
            observed_statement_sha256=SHA_STMT,
            observed_lock_closure_sha256=SHA_OTHER,
        ),
    )
    assert drift_closure.triggered and drift_closure.target_mode is Mode.QUARANTINED

    ax_esc = evaluate_global_reflexes(
        st,
        CampaignView(run_id="r1", axiom_violation_detected=True),
    )
    assert ax_esc.triggered and ax_esc.stop is not None
    assert ax_esc.stop.code is StopCode.AXIOM_VIOLATION

    # PriorArtVerifiedReflex requires exact match + checked implication + matching hash
    partial = PriorArtResolutionReceipt(
        venue_id="palomar",
        source_url="https://example.org/p",
        raw_body_sha256=SHA_OTHER,
        target_statement_sha256=SHA_STMT,
        exact_statement_match=True,
        implication_checked=False,
        verified_by="codex",
        summary="conditional",
    )
    assert not evaluate_global_reflexes(
        st, CampaignView(run_id="r1", verified_prior_art_receipt=partial)
    ).triggered
    exact = partial.model_copy(update={"implication_checked": True})
    hit = evaluate_global_reflexes(st, CampaignView(run_id="r1", verified_prior_art_receipt=exact))
    assert hit.triggered and hit.stop is not None and hit.stop.code is StopCode.PRIOR_ART_VERIFIED


def test_campaign_agenda_ordering_and_fail_closed_kernel_gates() -> None:
    agenda = CampaignAgenda()
    assert len(agenda.activities) == len(default_activity_catalog())
    view = CampaignView(run_id="r1")

    assert agenda.decide(_base_state(quarantine="bad"), view).mode is Mode.QUARANTINED
    assert (
        agenda.decide(_base_state(), CampaignView(run_id="r1", axiom_violation_detected=True)).mode
        is Mode.QUARANTINED
    )
    assert agenda.decide(_base_state(used_actions=10), view).stop == (
        agenda.decide(_base_state(used_actions=10), view).stop
    )
    assert agenda.decide(_base_state(used_actions=10), view).mode is Mode.PAUSED

    # Intake stages
    d_pa = agenda.decide(_base_state(prior_screened=False), view)
    assert d_pa.activity is ActivityName.INTAKE_NOVELTY and d_pa.substate == "SCREEN_PRIOR_ART"
    d_rec = agenda.decide(_base_state(recon=False), view)
    assert d_rec.substate == "RECON_MATHLIB"
    d_ul = agenda.decide(_base_state(with_lock=False), view)
    assert d_ul.substate == "LOCK_STATEMENT_AND_READBACK"
    bad_rb = SemanticReadbackReceipt(
        statement_sha256=SHA_STMT,
        readback_sha256=SHA_STMT,
        lock_closure_sha256=SHA_OTHER,
        reviewer_id="codex",
        verdict="GO",
        summary="stale closure",
    )
    assert (
        agenda.decide(_base_state(readback=bad_rb), view).substate == "LOCK_STATEMENT_AND_READBACK"
    )

    # Counterexample -> ProofCampaign (open/active/exhausted)
    assert (
        agenda.decide(_base_state(finite_done=False), view).activity
        is ActivityName.COUNTEREXAMPLE_SEARCH
    )
    d_exh = agenda.decide(_base_state(), view)
    assert d_exh.mode is Mode.PAUSED and d_exh.release is not None
    assert d_exh.release.reason is ReleaseReason.AWAITING_PROPOSAL

    dag_sub = GoalDAG(
        root_id="root",
        nodes=(
            GoalNode(node_id="root", kind="root", statement="T"),
            GoalNode(node_id="s1", kind="sublemma", status="open", statement="S1"),
        ),
    )
    assert agenda.decide(_base_state(dag=dag_sub), view).substate == "STRESS_TEST"
    assert (
        agenda.decide(_base_state(dag=dag_sub.mark_node_status("s1", "active")), view).substate
        == "PROVE_SUBLEMMA"
    )

    # Discharged formalization -> LEAN_FORMALIZE -> kernel gates -> ADVERSARIAL_AUDIT -> COMPLETE
    dag_f = GoalDAG(
        root_id="root",
        nodes=(
            GoalNode(node_id="root", kind="root", statement="T"),
            GoalNode(node_id="f", kind="formalization", status="proved", statement="T"),
        ),
        edges=(ObligationEdge(source_id="f", dependent_user_id="root", obligation_kind="entails"),),
    )
    assert agenda.decide(_base_state(dag=dag_f), view).activity is ActivityName.LEAN_FORMALIZE

    # Kernel hash mismatch -> QUARANTINED
    assert (
        agenda.decide(
            _base_state(
                dag=dag_f,
                sealed_sha=SHA_PROOF,
                dual=_dual(stmt_sha=SHA_OTHER),
                audit_ok=True,
                audit_sha=SHA_PROOF,
            ),
            view,
        ).mode
        is Mode.QUARANTINED
    )
    # Kernel REJECT -> QUARANTINED (never COMPLETE even with final_audit_passed=True!)
    assert (
        agenda.decide(
            _base_state(
                dag=dag_f,
                sealed_sha=SHA_PROOF,
                dual=_dual(second_status="REJECT"),
                audit_ok=True,
                audit_sha=SHA_PROOF,
            ),
            view,
        ).mode
        is Mode.QUARANTINED
    )
    # Kernel UNSUPPORTED or TIMEOUT -> PAUSED_INFRA_UNAVAILABLE (never COMPLETE!)
    for st_val in ("UNSUPPORTED", "TIMEOUT", "INFRA_ERROR"):
        dec = agenda.decide(
            _base_state(
                dag=dag_f,
                sealed_sha=SHA_PROOF,
                dual=_dual(second_status=st_val),
                audit_ok=True,
                audit_sha=SHA_PROOF,
            ),
            view,
        )
        assert dec.mode is Mode.PAUSED and dec.stop is not None
        assert dec.stop.code is StopCode.PAUSED_INFRA_UNAVAILABLE

    # Kernel PASS + un-audited -> ADVERSARIAL_AUDIT
    d_aud = agenda.decide(
        _base_state(dag=dag_f, sealed_sha=SHA_PROOF, dual=_dual(second_status="PASS")),
        view,
    )
    assert d_aud.activity is ActivityName.ADVERSARIAL_AUDIT

    # Exact counterexample witness (no dual_kernel_receipt) + final_audit_passed -> COMPLETE
    dag_w = GoalDAG(
        root_id="root",
        nodes=(
            GoalNode(node_id="root", kind="root", statement="T"),
            GoalNode(
                node_id="w",
                kind="counterexample_probe",
                status="proved",
                statement="W",
                evidence_paths=("w.json",),
            ),
        ),
        edges=(ObligationEdge(source_id="w", dependent_user_id="root", obligation_kind="refutes"),),
    )
    d_ok_w = agenda.decide(
        _base_state(dag=dag_w, sealed_sha=SHA_PROOF, audit_ok=True, audit_sha=SHA_PROOF),
        view,
    )
    assert d_ok_w.mode is Mode.COMPLETE and d_ok_w.stop is not None
    assert d_ok_w.stop.code is StopCode.GOAL_VERIFIED

    # Formalization + DualKernel PASS + final_audit_passed -> COMPLETE
    d_ok_f = agenda.decide(
        _base_state(
            dag=dag_f,
            sealed_sha=SHA_PROOF,
            dual=_dual(second_status="PASS"),
            audit_ok=True,
            audit_sha=SHA_PROOF,
            calibration=True,
        ),
        view,
    )
    assert d_ok_f.mode is Mode.COMPLETE
