"""Event-driven single-owner HFSM Coordinator with pre-mutation receipt integrity guard."""

from __future__ import annotations

from dataclasses import dataclass

from math_engine.exec_core.contracts import (
    QUARANTINE_STOP_CODES,
    SUSPENSION_STOP_CODES,
    TERMINAL_STOP_CODES,
    BudgetLedger,
    Catalog,
    CycleConfig,
    Intent,
    Mode,
    Phase,
    Proposal,
    Receipt,
    ReceiptStatus,
    SequenceLimits,
    StepStop,
    StopCode,
)
from math_engine.exec_core.cycles import MacroStateCycle, RepeatedCycle
from math_engine.exec_core.recovery import AnsweredGuard, RecoveryDecision, evaluate_recovery


class CoordinatorError(ValueError):
    """Raised when a caller violates single-owner coordinator preconditions."""


@dataclass(frozen=True)
class ReceiptOutcome:
    """Result of feeding a Receipt through the coordinator's guard and recovery pipeline."""

    accepted: bool
    mode: Mode
    phase: Phase
    decision: RecoveryDecision | None
    stop: StepStop | None


class Coordinator:
    """Single-owner deterministic HFSM controller for math research campaigns.

    Enforces:
    - Monotonic observation revision and catalog version matching on proposals.
    - Single in-flight Intent at a time with monotonic sequence IDs.
    - Pre-mutation receipt guard checking (run_id, sequence_id, statement_sha256, epoch).
    - Immediate transition to Mode.QUARANTINED on any integrity violation.
    - Separation of terminal stops, quarantine stops, and resumable suspensions.
    """

    def __init__(
        self,
        *,
        run_id: str,
        catalog: Catalog,
        limits: SequenceLimits,
        cycle_config: CycleConfig,
        initial_revision: int = 0,
        initial_epoch: int = 0,
        next_sequence_id: int = 1,
    ) -> None:
        if not run_id:
            raise CoordinatorError("run_id must be non-empty")
        if initial_revision < 0 or initial_epoch < 0 or next_sequence_id < 1:
            raise CoordinatorError("Invalid initial revision, epoch, or sequence_id")
        self._run_id = run_id
        self._catalog = catalog
        self._limits = limits
        self._cycle_config = cycle_config
        self._mode: Mode = Mode.PAUSED
        self._phase: Phase = Phase.NONE
        self._last_revision: int = initial_revision
        self._epoch: int = initial_epoch
        self._next_sequence_id: int = next_sequence_id
        self._active_proposal: Proposal | None = None
        self._step_index: int = 0
        self._pending_intent: Intent | None = None
        self._action_count: int = 0
        self._recovery_count: int = 0
        self._last_stop: StepStop | None = None
        self._macro_cycle = MacroStateCycle(cycle_config.stall_horizon)
        self._repeated_cycle = RepeatedCycle(cycle_config)
        self._answered = AnsweredGuard()
        self._seen_receipt_keys: set[tuple[str, int]] = set()
        self._unreconciled_effects: set[tuple[str, str]] = set()

    @property
    def run_id(self) -> str:
        return self._run_id

    @property
    def limits(self) -> SequenceLimits:
        return self._limits

    @property
    def mode(self) -> Mode:
        return self._mode

    @property
    def phase(self) -> Phase:
        return self._phase

    @property
    def epoch(self) -> int:
        return self._epoch

    @property
    def last_revision(self) -> int:
        return self._last_revision

    @property
    def pending_intent(self) -> Intent | None:
        return self._pending_intent

    @property
    def last_stop(self) -> StepStop | None:
        return self._last_stop

    @property
    def action_count(self) -> int:
        return self._action_count

    @property
    def recovery_count(self) -> int:
        return self._recovery_count

    @property
    def unreconciled_effects(self) -> frozenset[tuple[str, str]]:
        """Return (capability, target_id) pairs blocked pending external reconciliation."""
        return frozenset(self._unreconciled_effects)

    def reconcile_effect(self, *, capability: str, target_id: str) -> None:
        """Explicitly clear an ambiguous effect after verified external reconciliation."""
        self._unreconciled_effects.discard((capability, target_id))

    def advance_epoch(self) -> int:
        """Increment campaign epoch and clear stale in-flight proposal state."""
        if self._mode is Mode.QUARANTINED:
            raise CoordinatorError("Cannot advance epoch while coordinator is QUARANTINED")
        self._epoch += 1
        self._active_proposal = None
        self._pending_intent = None
        self._step_index = 0
        self._phase = Phase.NONE
        self._macro_cycle.reset()
        self._repeated_cycle.reset()
        self._answered.clear()
        return self._epoch

    def accept_proposal(
        self,
        *,
        proposal: Proposal,
        current_revision: int,
        satisfied_prerequisites: frozenset[str],
    ) -> StepStop | None:
        """Validate a proposal against catalog, revision, epoch, and prerequisites."""
        if self._mode in {Mode.QUARANTINED, Mode.COMPLETE}:
            return StepStop(
                code=StopCode.ENTRY_REFUSED,
                detail=f"Coordinator in {self._mode.value} cannot accept proposals",
            )
        if self._pending_intent is not None:
            return StepStop(
                code=StopCode.ENTRY_REFUSED,
                detail="Cannot accept a new proposal while an Intent is still awaiting a Receipt",
            )
        if current_revision < self._last_revision:
            return StepStop(
                code=StopCode.PREREQUISITE_CHANGED,
                detail=(
                    f"Stale observation revision {current_revision} < "
                    f"last_revision {self._last_revision}"
                ),
            )
        if proposal.catalog_version != self._catalog.version:
            return StepStop(
                code=StopCode.ENTRY_REFUSED,
                detail=(
                    f"Catalog version mismatch: expected {self._catalog.version!r}, "
                    f"got {proposal.catalog_version!r}"
                ),
            )
        if proposal.observation_revision != current_revision:
            return StepStop(
                code=StopCode.PREREQUISITE_CHANGED,
                detail=(
                    f"Stale proposal revision {proposal.observation_revision} != "
                    f"current {current_revision}"
                ),
            )
        if proposal.epoch != self._epoch:
            return StepStop(
                code=StopCode.PREREQUISITE_CHANGED,
                detail=f"Stale proposal epoch {proposal.epoch} != current {self._epoch}",
            )

        for step in proposal.steps:
            if self._catalog.lookup(step.capability) is None:
                return StepStop(
                    code=StopCode.ENTRY_REFUSED,
                    detail=f"Unknown capability {step.capability!r} in proposal",
                    trigger_target=step.target_id,
                )
            if (step.capability, step.target_id) in self._unreconciled_effects:
                return StepStop(
                    code=StopCode.ENTRY_REFUSED,
                    detail=(
                        f"Unreconciled ambiguous effect on ({step.capability!r}, "
                        f"{step.target_id!r}); reconcile before re-submitting"
                    ),
                    trigger_target=step.target_id,
                )
            missing = [k for k in step.prerequisite_keys if k not in satisfied_prerequisites]
            if missing:
                return StepStop(
                    code=StopCode.PREREQUISITE_CHANGED,
                    detail=f"Missing prerequisites {missing} for target {step.target_id!r}",
                    trigger_target=step.target_id,
                )

        self._last_revision = current_revision
        self._active_proposal = proposal
        self._step_index = 0
        self._mode = Mode.ACTIVE
        self._phase = Phase.READY
        self._last_stop = None
        return None

    def dispatch_next(
        self,
        *,
        statement_sha256: str,
        budget: BudgetLedger,
    ) -> tuple[Intent | None, StepStop | None]:
        """Dispatch the next single-owner Intent or emit a typed budget/limit stop."""
        if self._mode is not Mode.ACTIVE or self._phase is not Phase.READY:
            raise CoordinatorError(
                f"dispatch_next requires ACTIVE/READY, got {self._mode.value}/{self._phase.value}"
            )
        if self._active_proposal is None or self._step_index >= len(self._active_proposal.steps):
            stop = StepStop(
                code=StopCode.PAUSED_AWAITING_PROPOSAL,
                detail="Active proposal exhausted; awaiting next proposal",
            )
            self.apply_stop(stop)
            return None, stop

        budget_reason = budget.exceeded_reason()
        if budget_reason is not None:
            stop = StepStop(
                code=StopCode.PAUSED_BUDGET,
                detail=f"Campaign budget slice exhausted: {budget_reason}",
            )
            self.apply_stop(stop)
            return None, stop

        if self._action_count >= self._limits.max_actions:
            stop = StepStop(
                code=StopCode.ACTION_LIMIT,
                detail=(
                    f"Sequence action limit reached "
                    f"({self._action_count}/{self._limits.max_actions})"
                ),
            )
            self.apply_stop(stop)
            return None, stop

        step = self._active_proposal.steps[self._step_index]
        capability = self._catalog.lookup(step.capability)
        assert capability is not None  # validated in accept_proposal

        if self._answered.is_blocked(
            revision=self._last_revision,
            target_id=step.target_id,
            failure_key=step.capability,
        ):
            stop = StepStop(
                code=StopCode.BRANCH_EXHAUSTED,
                detail=(
                    f"Blocked duplicate retry of failed capability {step.capability!r} "
                    f"on target {step.target_id!r} at unchanged revision {self._last_revision}"
                ),
                trigger_target=step.target_id,
            )
            self.apply_stop(stop)
            return None, stop

        intent = Intent(
            run_id=self._run_id,
            sequence_id=self._next_sequence_id,
            capability=capability.name,
            target_id=step.target_id,
            statement_sha256=statement_sha256,
            epoch=self._epoch,
            revision=self._last_revision,
            payload_json=step.payload_json,
            side_effect=capability.side_effect,
            idempotent=capability.idempotent,
        )
        self._next_sequence_id += 1
        self._action_count += 1
        self._pending_intent = intent
        self._phase = Phase.AWAITING
        return intent, None

    def handle_receipt(
        self,
        *,
        receipt: Receipt,
        expected_statement_sha256: str,
        new_revision: int,
        earned_progress: int,
        checkpoint_key: str,
        step_signature: str,
        preconditions_valid: bool,
    ) -> ReceiptOutcome:
        """Validate receipt before state mutation, evaluate recovery, and check cycle breakers."""
        receipt_key = (receipt.run_id, receipt.intent_sequence_id)
        if receipt_key in self._seen_receipt_keys:
            return ReceiptOutcome(
                accepted=False,
                mode=self._mode,
                phase=self._phase,
                decision=None,
                stop=None,
            )

        if self._pending_intent is None:
            return ReceiptOutcome(
                accepted=False,
                mode=self._mode,
                phase=self._phase,
                decision=None,
                stop=StepStop(
                    code=StopCode.RECEIPT_MISMATCH,
                    detail="Rejected unsolicited receipt with no in-flight Intent",
                    trigger_target=receipt.target_id,
                ),
            )

        pending = self._pending_intent
        if (
            receipt.run_id != pending.run_id
            or receipt.intent_sequence_id != pending.sequence_id
            or receipt.epoch != pending.epoch
            or receipt.capability != pending.capability
            or receipt.target_id != pending.target_id
        ):
            return ReceiptOutcome(
                accepted=False,
                mode=self._mode,
                phase=self._phase,
                decision=None,
                stop=StepStop(
                    code=StopCode.RECEIPT_MISMATCH,
                    detail=(
                        f"Rejected mismatched receipt (run={receipt.run_id}, "
                        f"seq={receipt.intent_sequence_id}, epoch={receipt.epoch}) "
                        f"against pending (run={pending.run_id}, seq={pending.sequence_id}, "
                        f"epoch={pending.epoch})"
                    ),
                    trigger_target=receipt.target_id,
                ),
            )

        if (
            receipt.statement_sha256 != pending.statement_sha256
            or receipt.statement_sha256 != expected_statement_sha256
        ):
            stop = StepStop(
                code=StopCode.HASH_MISMATCH,
                detail=(
                    f"Receipt statement hash {receipt.statement_sha256} mismatches "
                    f"dispatched {pending.statement_sha256} or locked {expected_statement_sha256}"
                ),
                trigger_target=receipt.target_id,
            )
            self.apply_stop(stop)
            return ReceiptOutcome(
                accepted=False,
                mode=self._mode,
                phase=self._phase,
                decision=None,
                stop=stop,
            )

        if new_revision < self._last_revision:
            return ReceiptOutcome(
                accepted=False,
                mode=self._mode,
                phase=self._phase,
                decision=None,
                stop=StepStop(
                    code=StopCode.PREREQUISITE_CHANGED,
                    detail=f"Rejected regressive revision {new_revision} < {self._last_revision}",
                    trigger_target=receipt.target_id,
                ),
            )

        # Receipt passed all pre-mutation integrity checks — now commit state update.
        self._seen_receipt_keys.add(receipt_key)
        self._pending_intent = None
        self._last_revision = new_revision

        if receipt.status is ReceiptStatus.SUCCEEDED:
            self._step_index += 1
            macro_stop = self._macro_cycle.observe(
                earned_progress=earned_progress,
                checkpoint_key=checkpoint_key,
            )
            if macro_stop is not None:
                self.apply_stop(macro_stop)
                return ReceiptOutcome(
                    accepted=True,
                    mode=self._mode,
                    phase=self._phase,
                    decision=None,
                    stop=macro_stop,
                )
            rep_stop = self._repeated_cycle.observe(
                earned_progress=earned_progress,
                step_signature=step_signature,
            )
            if rep_stop is not None:
                self.apply_stop(rep_stop)
                return ReceiptOutcome(
                    accepted=True,
                    mode=self._mode,
                    phase=self._phase,
                    decision=None,
                    stop=rep_stop,
                )
            if self._active_proposal is not None and self._step_index >= len(
                self._active_proposal.steps
            ):
                self._phase = Phase.PLANNING
            else:
                self._phase = Phase.READY
            return ReceiptOutcome(
                accepted=True,
                mode=self._mode,
                phase=self._phase,
                decision=None,
                stop=None,
            )

        decision = evaluate_recovery(
            intent=pending,
            receipt=receipt,
            preconditions_valid=preconditions_valid,
        )
        if decision is RecoveryDecision.STOP_UNKNOWN:
            self._unreconciled_effects.add((pending.capability, pending.target_id))
            stop = StepStop(
                code=StopCode.OUTCOME_TIMEOUT
                if receipt.status is ReceiptStatus.TIMED_OUT
                else StopCode.PAUSED_INFRA_UNAVAILABLE,
                detail=(
                    f"Non-retryable ambiguous outcome ({receipt.status.value}) on "
                    f"{pending.side_effect.value} capability {pending.capability!r}"
                ),
                trigger_target=pending.target_id,
            )
            self.apply_stop(stop)
            return ReceiptOutcome(
                accepted=True,
                mode=self._mode,
                phase=self._phase,
                decision=decision,
                stop=stop,
            )

        if decision is RecoveryDecision.RETRY:
            if self._recovery_count >= self._limits.max_recoveries:
                stop = StepStop(
                    code=StopCode.RECOVERY_LIMIT,
                    detail=(
                        f"Recovery limit reached "
                        f"({self._recovery_count}/{self._limits.max_recoveries})"
                    ),
                    trigger_target=pending.target_id,
                )
                self.apply_stop(stop)
                return ReceiptOutcome(
                    accepted=True,
                    mode=self._mode,
                    phase=self._phase,
                    decision=decision,
                    stop=stop,
                )
            self._recovery_count += 1
            self._phase = Phase.READY
            return ReceiptOutcome(
                accepted=True,
                mode=self._mode,
                phase=self._phase,
                decision=decision,
                stop=None,
            )

        # RECOVER_BRANCH: remember failure at current revision so exact step is not re-looped.
        self._answered.record_failure(
            revision=self._last_revision,
            target_id=pending.target_id,
            failure_key=pending.capability,
        )
        stop = StepStop(
            code=StopCode.BRANCH_EXHAUSTED,
            detail=f"Step {pending.capability!r} failed ({receipt.status.value}): {receipt.detail}",
            trigger_target=pending.target_id,
        )
        self.apply_stop(stop)
        return ReceiptOutcome(
            accepted=True,
            mode=self._mode,
            phase=self._phase,
            decision=decision,
            stop=stop,
        )

    def apply_stop(self, stop: StepStop) -> None:
        """Apply a typed StepStop, preserving sticky Mode.QUARANTINED against later stops."""
        if self._mode is Mode.QUARANTINED:
            return
        self._last_stop = stop
        self._pending_intent = None
        if stop.code in QUARANTINE_STOP_CODES:
            self._mode = Mode.QUARANTINED
            self._phase = Phase.NONE
            return
        if stop.code in TERMINAL_STOP_CODES:
            self._mode = Mode.COMPLETE
            self._phase = Phase.NONE
            return
        if stop.code in SUSPENSION_STOP_CODES:
            self._mode = Mode.PAUSED
            self._phase = Phase.NONE
            return
        # Branch/sequence stop: pause sequence for Agenda pivot (never silently quit target).
        self._mode = Mode.PAUSED
        self._phase = Phase.PLANNING
