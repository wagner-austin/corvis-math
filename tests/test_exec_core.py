"""Strict behavioral unit tests for math_engine.exec_core (100% statement + branch coverage)."""

from __future__ import annotations

import pytest
from pydantic import ValidationError

from math_engine.exec_core import (
    AnsweredGuard,
    BudgetLedger,
    Capability,
    Catalog,
    Coordinator,
    CoordinatorError,
    CycleConfig,
    Intent,
    MacroStateCycle,
    Mode,
    Phase,
    Proposal,
    ProposedStep,
    Receipt,
    ReceiptStatus,
    RecoveryDecision,
    RepeatedCycle,
    SequenceLimits,
    SideEffectClass,
    StepStop,
    StopCode,
    evaluate_recovery,
)

SHA_A = "a" * 64
SHA_B = "b" * 64


def _catalog() -> Catalog:
    return Catalog(
        version="v1",
        capabilities=(
            Capability(
                name="read_op",
                side_effect=SideEffectClass.READ,
                idempotent=True,
                description="Read-only query",
            ),
            Capability(
                name="rev_idem",
                side_effect=SideEffectClass.REVERSIBLE_WRITE,
                idempotent=True,
                description="Idempotent reversible scratch write",
            ),
            Capability(
                name="rev_nonidem",
                side_effect=SideEffectClass.REVERSIBLE_WRITE,
                idempotent=False,
                description="Non-idempotent reversible write",
            ),
            Capability(
                name="irrev_seal",
                side_effect=SideEffectClass.IRREVERSIBLE_WRITE,
                idempotent=False,
                description="Irreversible external publication or lock",
            ),
        ),
    )


def _budget(
    *,
    max_actions: int = 10,
    used_actions: int = 0,
    max_wall: float = 60.0,
    used_wall: float = 0.0,
    max_storage: int = 1000,
    used_storage: int = 0,
    max_tokens: int = 1000,
    used_tokens: int = 0,
) -> BudgetLedger:
    return BudgetLedger(
        max_actions=max_actions,
        used_actions=used_actions,
        max_wall_seconds=max_wall,
        used_wall_seconds=used_wall,
        max_storage_bytes=max_storage,
        used_storage_bytes=used_storage,
        max_tokens=max_tokens,
        used_tokens=used_tokens,
    )


def _coordinator(
    *,
    max_actions: int = 10,
    max_recoveries: int = 1,
    stall_horizon: int = 3,
) -> Coordinator:
    return Coordinator(
        run_id="run-1",
        catalog=_catalog(),
        limits=SequenceLimits(
            max_actions=max_actions,
            max_recoveries=max_recoveries,
            step_timeout_seconds=10.0,
        ),
        cycle_config=CycleConfig(max_period=2, max_repeats=2, stall_horizon=stall_horizon),
    )


def _proposal(
    *,
    cap: str = "read_op",
    target: str = "root",
    rev: int = 0,
    epoch: int = 0,
    ver: str = "v1",
    prereqs: tuple[str, ...] = (),
    extra_steps: tuple[ProposedStep, ...] = (),
) -> Proposal:
    return Proposal(
        proposal_id="prop-1",
        catalog_version=ver,
        observation_revision=rev,
        epoch=epoch,
        steps=(
            ProposedStep(
                capability=cap,
                target_id=target,
                payload_json="{}",
                prerequisite_keys=prereqs,
            ),
            *extra_steps,
        ),
    )


def _receipt(
    *,
    run_id: str = "run-1",
    seq: int = 1,
    cap: str = "read_op",
    target: str = "root",
    sha: str = SHA_A,
    epoch: int = 0,
    status: ReceiptStatus = ReceiptStatus.SUCCEEDED,
) -> Receipt:
    return Receipt(
        run_id=run_id,
        intent_sequence_id=seq,
        capability=cap,
        target_id=target,
        statement_sha256=sha,
        epoch=epoch,
        status=status,
        detail="outcome",
        elapsed_seconds=0.05,
    )


def test_catalog_and_budget_contracts() -> None:
    cat = _catalog()
    assert cat.lookup("read_op") is not None
    assert cat.lookup("missing") is None
    with pytest.raises(ValidationError):
        Catalog(
            version="v1",
            capabilities=(cat.capabilities[0], cat.capabilities[0]),
        )

    b = _budget()
    assert b.exceeded_reason() is None
    b2 = b.consume(actions=2, wall_seconds=1.5, storage_bytes=10, tokens=5)
    assert b2.used_actions == 2
    assert b2.used_wall_seconds == 1.5
    with pytest.raises(ValueError, match="non-negative"):
        b.consume(actions=-1)
    assert "actions" in (_budget(max_actions=1, used_actions=1).exceeded_reason() or "")
    assert "wall_seconds" in (_budget(max_wall=1.0, used_wall=1.0).exceeded_reason() or "")
    assert "storage_bytes" in (_budget(max_storage=1, used_storage=1).exceeded_reason() or "")
    assert "tokens" in (_budget(max_tokens=1, used_tokens=1).exceeded_reason() or "")


def test_macro_and_repeated_cycles() -> None:
    with pytest.raises(ValueError, match="stall_horizon"):
        MacroStateCycle(1)

    macro = MacroStateCycle(3)
    assert macro.observe(earned_progress=1, checkpoint_key="a") is None
    assert macro.high_water_progress == 1
    assert macro.observe(earned_progress=1, checkpoint_key="b") is None
    recur = macro.observe(earned_progress=1, checkpoint_key="a")
    assert recur is not None and recur.code is StopCode.MACRO_STATE_CYCLE

    macro.reset()
    assert macro.observe(earned_progress=0, checkpoint_key="x1") is None
    assert macro.observe(earned_progress=0, checkpoint_key="x2") is None
    assert macro.observe(earned_progress=0, checkpoint_key="x3") is None
    stall = macro.observe(earned_progress=0, checkpoint_key="x4")
    assert stall is not None and stall.code is StopCode.MACRO_STATE_CYCLE

    rep = RepeatedCycle(CycleConfig(max_period=2, max_repeats=2, stall_horizon=3))
    assert rep.observe(earned_progress=0, step_signature="s1") is None
    assert rep.observe(earned_progress=0, step_signature="s2") is None
    assert rep.observe(earned_progress=0, step_signature="s1") is None
    loop = rep.observe(earned_progress=0, step_signature="s2")
    assert loop is not None and loop.code is StopCode.REPEATED_CYCLE

    # Window trimming when no cycle repeats
    rep.reset()
    for sig in ("a", "b", "c", "d", "e", "f"):
        assert rep.observe(earned_progress=0, step_signature=sig) is None
    assert rep.observe(earned_progress=2, step_signature="g") is None


def test_recovery_policy_and_answered_guard() -> None:
    def _intent(se: SideEffectClass, idem: bool) -> Intent:
        return Intent(
            run_id="r",
            sequence_id=1,
            capability="c",
            target_id="t",
            statement_sha256=SHA_A,
            epoch=0,
            revision=0,
            payload_json="{}",
            side_effect=se,
            idempotent=idem,
        )

    assert (
        evaluate_recovery(
            intent=_intent(SideEffectClass.IRREVERSIBLE_WRITE, False),
            receipt=_receipt(status=ReceiptStatus.UNKNOWN),
            preconditions_valid=True,
        )
        is RecoveryDecision.STOP_UNKNOWN
    )
    assert (
        evaluate_recovery(
            intent=_intent(SideEffectClass.IRREVERSIBLE_WRITE, False),
            receipt=_receipt(status=ReceiptStatus.FAILED),
            preconditions_valid=True,
        )
        is RecoveryDecision.RECOVER_BRANCH
    )
    assert (
        evaluate_recovery(
            intent=_intent(SideEffectClass.REVERSIBLE_WRITE, False),
            receipt=_receipt(status=ReceiptStatus.UNKNOWN),
            preconditions_valid=True,
        )
        is RecoveryDecision.STOP_UNKNOWN
    )
    assert (
        evaluate_recovery(
            intent=_intent(SideEffectClass.REVERSIBLE_WRITE, True),
            receipt=_receipt(status=ReceiptStatus.FAILED),
            preconditions_valid=True,
        )
        is RecoveryDecision.RETRY
    )
    assert (
        evaluate_recovery(
            intent=_intent(SideEffectClass.REVERSIBLE_WRITE, True),
            receipt=_receipt(status=ReceiptStatus.FAILED),
            preconditions_valid=False,
        )
        is RecoveryDecision.RECOVER_BRANCH
    )
    assert (
        evaluate_recovery(
            intent=_intent(SideEffectClass.READ, True),
            receipt=_receipt(status=ReceiptStatus.TIMED_OUT),
            preconditions_valid=True,
        )
        is RecoveryDecision.RETRY
    )
    assert (
        evaluate_recovery(
            intent=_intent(SideEffectClass.READ, True),
            receipt=_receipt(status=ReceiptStatus.REJECTED),
            preconditions_valid=True,
        )
        is RecoveryDecision.RECOVER_BRANCH
    )

    guard = AnsweredGuard()
    guard.record_failure(revision=1, target_id="n1", failure_key="cap")
    assert guard.is_blocked(revision=1, target_id="n1", failure_key="cap")
    assert not guard.is_blocked(revision=2, target_id="n1", failure_key="cap")
    guard.record_failure(revision=1, target_id="n2", failure_key="cap")
    assert guard.is_blocked(revision=1, target_id="n2", failure_key="cap")
    guard.record_failure(revision=2, target_id="n3", failure_key="cap")
    assert not guard.is_blocked(revision=1, target_id="n1", failure_key="cap")
    guard.clear()
    assert not guard.is_blocked(revision=2, target_id="n3", failure_key="cap")


def test_coordinator_init_proposal_and_dispatch_gates() -> None:
    with pytest.raises(CoordinatorError):
        Coordinator(
            run_id="",
            catalog=_catalog(),
            limits=SequenceLimits(max_actions=1, max_recoveries=0, step_timeout_seconds=1.0),
            cycle_config=CycleConfig(max_period=1, max_repeats=2, stall_horizon=2),
        )
    with pytest.raises(CoordinatorError):
        Coordinator(
            run_id="r",
            catalog=_catalog(),
            limits=SequenceLimits(max_actions=1, max_recoveries=0, step_timeout_seconds=1.0),
            cycle_config=CycleConfig(max_period=1, max_repeats=2, stall_horizon=2),
            initial_revision=-1,
        )

    c = _coordinator(max_actions=1)
    assert c.run_id == "run-1"
    assert c.phase is Phase.NONE
    assert c.epoch == 0
    assert c.last_revision == 0
    assert c.pending_intent is None
    assert c.last_stop is None
    assert c.action_count == 0
    assert c.recovery_count == 0
    assert c.unreconciled_effects == frozenset()

    with pytest.raises(CoordinatorError):
        c.dispatch_next(statement_sha256=SHA_A, budget=_budget())

    assert (
        c.accept_proposal(
            proposal=_proposal(ver="bad"),
            current_revision=0,
            satisfied_prerequisites=frozenset(),
        )
        is not None
    )
    assert (
        c.accept_proposal(
            proposal=_proposal(rev=1),
            current_revision=0,
            satisfied_prerequisites=frozenset(),
        )
        is not None
    )
    assert (
        c.accept_proposal(
            proposal=_proposal(epoch=1),
            current_revision=0,
            satisfied_prerequisites=frozenset(),
        )
        is not None
    )
    assert (
        c.accept_proposal(
            proposal=_proposal(cap="unknown"),
            current_revision=0,
            satisfied_prerequisites=frozenset(),
        )
        is not None
    )
    assert (
        c.accept_proposal(
            proposal=_proposal(prereqs=("lock",)),
            current_revision=0,
            satisfied_prerequisites=frozenset(),
        )
        is not None
    )

    # Accept valid proposal, test budget pause
    assert (
        c.accept_proposal(
            proposal=_proposal(rev=1, prereqs=("lock",)),
            current_revision=1,
            satisfied_prerequisites=frozenset({"lock"}),
        )
        is None
    )
    assert (
        c.accept_proposal(
            proposal=_proposal(rev=0),
            current_revision=0,
            satisfied_prerequisites=frozenset(),
        )
        is not None
    )

    intent, stop = c.dispatch_next(
        statement_sha256=SHA_A,
        budget=_budget(max_actions=1, used_actions=1),
    )
    assert intent is None and stop is not None and stop.code is StopCode.PAUSED_BUDGET

    # Re-accept and dispatch to hit pending guard and then action limit
    assert (
        c.accept_proposal(
            proposal=_proposal(
                rev=1,
                extra_steps=(
                    ProposedStep(capability="read_op", target_id="n2", payload_json="{}"),
                ),
            ),
            current_revision=1,
            satisfied_prerequisites=frozenset(),
        )
        is None
    )
    intent, stop = c.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    assert intent is not None and stop is None
    refused_pending = c.accept_proposal(
        proposal=_proposal(rev=1),
        current_revision=1,
        satisfied_prerequisites=frozenset(),
    )
    assert refused_pending is not None and refused_pending.code is StopCode.ENTRY_REFUSED

    out = c.handle_receipt(
        receipt=_receipt(seq=1),
        expected_statement_sha256=SHA_A,
        new_revision=2,
        earned_progress=1,
        checkpoint_key="step1",
        step_signature="sig1",
        preconditions_valid=True,
    )
    assert out.accepted and out.phase is Phase.READY
    intent2, stop2 = c.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    assert intent2 is None and stop2 is not None and stop2.code is StopCode.ACTION_LIMIT


def test_coordinator_integrity_quarantine_and_unreconciled_effects() -> None:
    c = _coordinator(max_actions=5, max_recoveries=1)
    # Unsolicited receipt rejected without state mutation
    unsolicited = c.handle_receipt(
        receipt=_receipt(seq=99),
        expected_statement_sha256=SHA_A,
        new_revision=0,
        earned_progress=0,
        checkpoint_key="k",
        step_signature="s",
        preconditions_valid=True,
    )
    assert not unsolicited.accepted and unsolicited.stop is not None
    assert unsolicited.stop.code is StopCode.RECEIPT_MISMATCH

    # A -> B statement mismatch quarantines coordinator, and quarantine is sticky
    assert (
        c.accept_proposal(
            proposal=_proposal(cap="irrev_seal"),
            current_revision=0,
            satisfied_prerequisites=frozenset(),
        )
        is None
    )
    intent, _ = c.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    assert intent is not None
    # Mismatched seq/run/epoch rejected without mutating pending
    bad_meta = c.handle_receipt(
        receipt=_receipt(cap="irrev_seal", seq=999),
        expected_statement_sha256=SHA_A,
        new_revision=1,
        earned_progress=0,
        checkpoint_key="k",
        step_signature="s",
        preconditions_valid=True,
    )
    assert not bad_meta.accepted and c.pending_intent is not None
    # Regressive revision rejected without mutating
    c2 = _coordinator()
    assert (
        c2.accept_proposal(
            proposal=_proposal(rev=2),
            current_revision=2,
            satisfied_prerequisites=frozenset(),
        )
        is None
    )
    c2.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    regr = c2.handle_receipt(
        receipt=_receipt(seq=1),
        expected_statement_sha256=SHA_A,
        new_revision=1,
        earned_progress=0,
        checkpoint_key="k",
        step_signature="s",
        preconditions_valid=True,
    )
    assert not regr.accepted and regr.stop is not None
    assert regr.stop.code is StopCode.PREREQUISITE_CHANGED

    # A->B mismatch triggers sticky quarantine
    ab = c.handle_receipt(
        receipt=_receipt(cap="irrev_seal", sha=SHA_B),
        expected_statement_sha256=SHA_B,
        new_revision=1,
        earned_progress=1,
        checkpoint_key="k",
        step_signature="s",
        preconditions_valid=True,
    )
    assert not ab.accepted and c.mode is Mode.QUARANTINED
    c.apply_stop(StepStop(code=StopCode.PAUSED_BUDGET, detail="must not clear quarantine"))
    assert c.mode is Mode.QUARANTINED
    with pytest.raises(CoordinatorError):
        c.advance_epoch()
    assert (
        c.accept_proposal(
            proposal=_proposal(rev=1),
            current_revision=1,
            satisfied_prerequisites=frozenset(),
        )
        is not None
    )

    # UNKNOWN irreversible write blocks re-submission until explicitly reconciled
    c3 = _coordinator()
    assert (
        c3.accept_proposal(
            proposal=_proposal(cap="irrev_seal"),
            current_revision=0,
            satisfied_prerequisites=frozenset(),
        )
        is None
    )
    c3.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    unk = c3.handle_receipt(
        receipt=_receipt(cap="irrev_seal", status=ReceiptStatus.UNKNOWN),
        expected_statement_sha256=SHA_A,
        new_revision=1,
        earned_progress=0,
        checkpoint_key="k",
        step_signature="s",
        preconditions_valid=True,
    )
    assert unk.accepted and unk.decision is RecoveryDecision.STOP_UNKNOWN
    assert ("irrev_seal", "root") in c3.unreconciled_effects
    blocked = c3.accept_proposal(
        proposal=_proposal(cap="irrev_seal", rev=1),
        current_revision=1,
        satisfied_prerequisites=frozenset(),
    )
    assert blocked is not None and blocked.code is StopCode.ENTRY_REFUSED
    c3.reconcile_effect(capability="irrev_seal", target_id="root")
    assert (
        c3.accept_proposal(
            proposal=_proposal(cap="irrev_seal", rev=1),
            current_revision=1,
            satisfied_prerequisites=frozenset(),
        )
        is None
    )


def test_coordinator_retries_cycles_and_terminal_complete() -> None:
    c = _coordinator(max_actions=10, max_recoveries=1)
    assert (
        c.accept_proposal(
            proposal=_proposal(cap="read_op"),
            current_revision=0,
            satisfied_prerequisites=frozenset(),
        )
        is None
    )
    c.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    # First failure triggers RETRY
    r1 = c.handle_receipt(
        receipt=_receipt(seq=1, status=ReceiptStatus.FAILED),
        expected_statement_sha256=SHA_A,
        new_revision=0,
        earned_progress=0,
        checkpoint_key="k",
        step_signature="s",
        preconditions_valid=True,
    )
    assert r1.accepted and r1.decision is RecoveryDecision.RETRY and r1.stop is None
    # Duplicate receipt ignored idempotently
    dup = c.handle_receipt(
        receipt=_receipt(seq=1, status=ReceiptStatus.FAILED),
        expected_statement_sha256=SHA_A,
        new_revision=0,
        earned_progress=0,
        checkpoint_key="k",
        step_signature="s",
        preconditions_valid=True,
    )
    assert not dup.accepted and dup.stop is None

    # Second failure exceeds recovery limit
    c.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    r2 = c.handle_receipt(
        receipt=_receipt(seq=2, status=ReceiptStatus.FAILED),
        expected_statement_sha256=SHA_A,
        new_revision=0,
        earned_progress=0,
        checkpoint_key="k",
        step_signature="s",
        preconditions_valid=True,
    )
    assert r2.stop is not None and r2.stop.code is StopCode.RECOVERY_LIMIT

    # RECOVER_BRANCH records AnsweredGuard and blocks exact same failure at same revision
    c4 = _coordinator(max_actions=10, max_recoveries=1)
    assert (
        c4.accept_proposal(
            proposal=_proposal(cap="read_op"),
            current_revision=0,
            satisfied_prerequisites=frozenset(),
        )
        is None
    )
    c4.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    rb = c4.handle_receipt(
        receipt=_receipt(seq=1, status=ReceiptStatus.REJECTED),
        expected_statement_sha256=SHA_A,
        new_revision=0,
        earned_progress=0,
        checkpoint_key="k",
        step_signature="s",
        preconditions_valid=True,
    )
    assert rb.stop is not None and rb.stop.code is StopCode.BRANCH_EXHAUSTED
    assert (
        c4.accept_proposal(
            proposal=_proposal(cap="read_op", rev=0),
            current_revision=0,
            satisfied_prerequisites=frozenset(),
        )
        is None
    )
    intent_blk, stop_blk = c4.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    assert (
        intent_blk is None and stop_blk is not None and stop_blk.code is StopCode.BRANCH_EXHAUSTED
    )

    # Exhausted proposal dispatch + macro cycle + repeated cycle + epoch + terminal complete
    c5 = _coordinator(max_actions=10, max_recoveries=1, stall_horizon=5)
    assert (
        c5.accept_proposal(
            proposal=_proposal(
                cap="read_op",
                extra_steps=(
                    ProposedStep(capability="read_op", target_id="t2", payload_json="{}"),
                ),
            ),
            current_revision=0,
            satisfied_prerequisites=frozenset(),
        )
        is None
    )
    c5.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    ok1 = c5.handle_receipt(
        receipt=_receipt(seq=1),
        expected_statement_sha256=SHA_A,
        new_revision=1,
        earned_progress=0,
        checkpoint_key="cp1",
        step_signature="sig",
        preconditions_valid=True,
    )
    assert ok1.accepted and ok1.stop is None
    c5.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    rep_hit = c5.handle_receipt(
        receipt=_receipt(seq=2, target="t2"),
        expected_statement_sha256=SHA_A,
        new_revision=2,
        earned_progress=0,
        checkpoint_key="cp2",
        step_signature="sig",
        preconditions_valid=True,
    )
    assert rep_hit.stop is not None and rep_hit.stop.code is StopCode.REPEATED_CYCLE

    # Macro cycle trigger + advance_epoch + single-step planning finish + terminal complete
    assert c5.advance_epoch() == 1
    assert (
        c5.accept_proposal(
            proposal=_proposal(
                cap="read_op",
                rev=2,
                epoch=1,
                extra_steps=(
                    ProposedStep(capability="read_op", target_id="t2", payload_json="{}"),
                ),
            ),
            current_revision=2,
            satisfied_prerequisites=frozenset(),
        )
        is None
    )
    c5.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    c5.handle_receipt(
        receipt=_receipt(seq=3, epoch=1),
        expected_statement_sha256=SHA_A,
        new_revision=3,
        earned_progress=1,
        checkpoint_key="same_cp",
        step_signature="u1",
        preconditions_valid=True,
    )
    c5.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    mac_hit = c5.handle_receipt(
        receipt=_receipt(seq=4, target="t2", epoch=1),
        expected_statement_sha256=SHA_A,
        new_revision=4,
        earned_progress=1,
        checkpoint_key="same_cp",
        step_signature="u2",
        preconditions_valid=True,
    )
    assert mac_hit.stop is not None and mac_hit.stop.code is StopCode.MACRO_STATE_CYCLE

    # Complete single-step proposal transitions to Phase.PLANNING, and apply_stop(GOAL_VERIFIED)
    assert (
        c5.accept_proposal(
            proposal=_proposal(cap="read_op", rev=4, epoch=1),
            current_revision=4,
            satisfied_prerequisites=frozenset(),
        )
        is None
    )
    c5.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    done_step = c5.handle_receipt(
        receipt=_receipt(seq=5, epoch=1),
        expected_statement_sha256=SHA_A,
        new_revision=5,
        earned_progress=5,
        checkpoint_key="final_cp",
        step_signature="u3",
        preconditions_valid=True,
    )
    assert done_step.phase is Phase.PLANNING
    # Force READY past end of steps to cover exhausted-proposal branch
    c5._phase = Phase.READY
    none_intent, await_stop = c5.dispatch_next(statement_sha256=SHA_A, budget=_budget())
    assert none_intent is None and await_stop is not None
    assert await_stop.code is StopCode.PAUSED_AWAITING_PROPOSAL

    c5.apply_stop(StepStop(code=StopCode.GOAL_VERIFIED, detail="proved"))
    assert c5.mode is Mode.COMPLETE
