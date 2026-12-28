"""Side-effect-aware recovery policy and same-failure-same-target anti-retry guard."""

from __future__ import annotations

from enum import StrEnum

from math_engine.exec_core.contracts import Intent, Receipt, ReceiptStatus, SideEffectClass


class RecoveryDecision(StrEnum):
    """Action selected by RecoveryPolicy when a dispatched Intent does not succeed."""

    RETRY = "RETRY"
    STOP_UNKNOWN = "STOP_UNKNOWN"
    RECOVER_BRANCH = "RECOVER_BRANCH"


def evaluate_recovery(
    *,
    intent: Intent,
    receipt: Receipt,
    preconditions_valid: bool,
) -> RecoveryDecision:
    """Decide whether a non-succeeded intent may auto-retry, stop as UNKNOWN, or pivot.

    Invariants:
    - IRREVERSIBLE_WRITE with UNKNOWN or TIMED_OUT never auto-retries (stops as UNKNOWN).
    - REVERSIBLE_WRITE auto-retries ONLY when intent.idempotent is True AND preconditions hold.
    - READ auto-retries on transient failure/timeout only when preconditions still hold.
    """
    if intent.side_effect is SideEffectClass.IRREVERSIBLE_WRITE:
        if receipt.status in {ReceiptStatus.UNKNOWN, ReceiptStatus.TIMED_OUT}:
            return RecoveryDecision.STOP_UNKNOWN
        return RecoveryDecision.RECOVER_BRANCH

    if intent.side_effect is SideEffectClass.REVERSIBLE_WRITE:
        if receipt.status is ReceiptStatus.UNKNOWN and not intent.idempotent:
            return RecoveryDecision.STOP_UNKNOWN
        if (
            intent.idempotent
            and preconditions_valid
            and receipt.status
            in {
                ReceiptStatus.FAILED,
                ReceiptStatus.TIMED_OUT,
                ReceiptStatus.UNKNOWN,
            }
        ):
            return RecoveryDecision.RETRY
        return RecoveryDecision.RECOVER_BRANCH

    # SideEffectClass.READ
    if preconditions_valid and receipt.status in {
        ReceiptStatus.FAILED,
        ReceiptStatus.TIMED_OUT,
        ReceiptStatus.UNKNOWN,
    }:
        return RecoveryDecision.RETRY
    return RecoveryDecision.RECOVER_BRANCH


class AnsweredGuard:
    """Prevents re-dispatching the exact same failing target/failure pair at an unchanged revision.

    Direct port of osrs-lab StepSequence.Answered anti-retry invariant.
    """

    def __init__(self) -> None:
        self._revision: int = -1
        self._answered: set[tuple[str, str]] = set()

    def record_failure(self, *, revision: int, target_id: str, failure_key: str) -> None:
        """Remember a failed (target_id, failure_key) pair for the current revision."""
        if revision != self._revision:
            self._revision = revision
            self._answered = set()
        self._answered.add((target_id, failure_key))

    def is_blocked(self, *, revision: int, target_id: str, failure_key: str) -> bool:
        """Return True if (target_id, failure_key) already failed at this exact revision."""
        return revision == self._revision and (target_id, failure_key) in self._answered

    def clear(self) -> None:
        """Reset recorded failures on explicit branch reset."""
        self._revision = -1
        self._answered.clear()
