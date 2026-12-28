"""Outer-precedence global integrity reflexes (run unconditionally even when unowned)."""

from __future__ import annotations

from dataclasses import dataclass

from math_engine.brain.state import CampaignState, CampaignView
from math_engine.exec_core.contracts import Mode, StepStop, StopCode


@dataclass(frozen=True)
class ReflexResult:
    """Result of evaluating all mandatory global integrity and preemption reflexes."""

    triggered: bool
    stop: StepStop | None
    target_mode: Mode | None


def evaluate_global_reflexes(state: CampaignState, view: CampaignView) -> ReflexResult:
    """Evaluate mandatory outer reflexes BEFORE any activity or agenda dispatch.

    Precedence order (explicitly inverted from osrs-lab Agenda.reflexes so global math
    integrity invariants are always armed even when no activity owns control):
    0. Pre-mutation receipt guard (run_id, intent_sequence_id, epoch, locked statement hash).
    1. HashDriftReflex (observed statement SHA-256 != locked statement SHA-256).
    2. AxiomEscapeReflex (sorryAx / native_decide / disallowed axiom detected).
    3. PriorArtVerifiedReflex (ONLY verified exact-statement + implication-checked resolution).
    """
    locked_sha = state.primary_statement_sha256()

    # 0. Pre-mutation async receipt integrity guard
    if view.latest_receipt is not None:
        receipt = view.latest_receipt
        if receipt.run_id != view.run_id or receipt.epoch != state.epoch:
            return ReflexResult(
                triggered=True,
                stop=StepStop(
                    code=StopCode.RECEIPT_MISMATCH,
                    detail=(
                        f"Receipt (run={receipt.run_id}, epoch={receipt.epoch}) does not match "
                        f"active campaign (run={view.run_id}, epoch={state.epoch})"
                    ),
                    trigger_target=receipt.target_id,
                ),
                target_mode=Mode.QUARANTINED,
            )
        if (
            view.expected_intent_sequence_id is not None
            and receipt.intent_sequence_id != view.expected_intent_sequence_id
        ):
            return ReflexResult(
                triggered=True,
                stop=StepStop(
                    code=StopCode.RECEIPT_MISMATCH,
                    detail=(
                        f"Receipt sequence {receipt.intent_sequence_id} != expected "
                        f"{view.expected_intent_sequence_id}"
                    ),
                    trigger_target=receipt.target_id,
                ),
                target_mode=Mode.QUARANTINED,
            )
        if locked_sha is not None and receipt.statement_sha256 != locked_sha:
            return ReflexResult(
                triggered=True,
                stop=StepStop(
                    code=StopCode.HASH_MISMATCH,
                    detail=(
                        f"Receipt statement hash {receipt.statement_sha256} != locked {locked_sha}"
                    ),
                    trigger_target=receipt.target_id,
                ),
                target_mode=Mode.QUARANTINED,
            )

    # 1. HashDriftReflex (checks BOTH canonical statement file AND full lock closure)
    if (
        locked_sha is not None
        and view.observed_statement_sha256 is not None
        and view.observed_statement_sha256 != locked_sha
    ):
        return ReflexResult(
            triggered=True,
            stop=StepStop(
                code=StopCode.HASH_MISMATCH,
                detail=(
                    f"Locked statement hash drift detected: expected {locked_sha}, "
                    f"observed {view.observed_statement_sha256}"
                ),
            ),
            target_mode=Mode.QUARANTINED,
        )
    closure_sha = state.current_lock_closure_sha256()
    if (
        closure_sha is not None
        and view.observed_lock_closure_sha256 is not None
        and view.observed_lock_closure_sha256 != closure_sha
    ):
        return ReflexResult(
            triggered=True,
            stop=StepStop(
                code=StopCode.HASH_MISMATCH,
                detail=(
                    f"StatementLock closure drift detected: expected {closure_sha}, "
                    f"observed {view.observed_lock_closure_sha256}"
                ),
            ),
            target_mode=Mode.QUARANTINED,
        )
    sealed_sha = state.sealed_artifact_sha256
    if sealed_sha is not None and (
        (
            view.observed_sealed_artifact_sha256 is not None
            and view.observed_sealed_artifact_sha256 != sealed_sha
        )
        or (
            view.observed_sealed_blob_sha256 is not None
            and view.observed_sealed_blob_sha256 != sealed_sha
        )
    ):
        return ReflexResult(
            triggered=True,
            stop=StepStop(
                code=StopCode.HASH_MISMATCH,
                detail=(
                    f"Sealed artifact drift detected: expected {sealed_sha}, "
                    f"observed_file={view.observed_sealed_artifact_sha256}, "
                    f"observed_blob={view.observed_sealed_blob_sha256}"
                ),
            ),
            target_mode=Mode.QUARANTINED,
        )
    if not view.certificate_bundle_intact:
        return ReflexResult(
            triggered=True,
            stop=StepStop(
                code=StopCode.HASH_MISMATCH,
                detail=view.certificate_bundle_detail
                or "Retained second-kernel certificate bundle missing or drifted on disk",
            ),
            target_mode=Mode.QUARANTINED,
        )

    # 2. AxiomEscapeReflex
    if view.axiom_violation_detected:
        return ReflexResult(
            triggered=True,
            stop=StepStop(
                code=StopCode.AXIOM_VIOLATION,
                detail=view.axiom_violation_detail
                or "Disallowed axiom, sorryAx, or forbidden native trust detected",
            ),
            target_mode=Mode.QUARANTINED,
        )

    # 3. PriorArtVerifiedReflex (strict exact-statement + checked-implication gate)
    prior = view.verified_prior_art_receipt or state.prior_art_verified
    if (
        prior is not None
        and prior.exact_statement_match
        and prior.implication_checked
        and (locked_sha is None or prior.target_statement_sha256 == locked_sha)
    ):
        return ReflexResult(
            triggered=True,
            stop=StepStop(
                code=StopCode.PRIOR_ART_VERIFIED,
                detail=(
                    f"Verified exact prior resolution from {prior.venue_id} "
                    f"({prior.source_url}): {prior.summary}"
                ),
            ),
            target_mode=Mode.COMPLETE,
        )

    return ReflexResult(triggered=False, stop=None, target_mode=None)
