"""Strict Pydantic v2 execution contracts for the event-driven math HFSM core.

Direct strict-Python port of osrs-lab exec-core Contracts/SequenceLimits/StopCode,
adapted to discrete mathematical verification receipts (no game-tick SETTLING/deferred
fields, orthogonal idempotency beside SideEffectClass, explicit QUARANTINED mode,
and persistent cumulative BudgetLedger).
"""

from __future__ import annotations

from enum import StrEnum

from pydantic import BaseModel, ConfigDict, Field, model_validator

STRICT_CONFIG = ConfigDict(strict=True, extra="forbid", frozen=True)


class SideEffectClass(StrEnum):
    """Side-effect category of a math campaign capability."""

    READ = "READ"
    REVERSIBLE_WRITE = "REVERSIBLE_WRITE"
    IRREVERSIBLE_WRITE = "IRREVERSIBLE_WRITE"


class ReceiptStatus(StrEnum):
    """Terminal status returned by an adapter for a single dispatched Intent."""

    SUCCEEDED = "SUCCEEDED"
    FAILED = "FAILED"
    REJECTED = "REJECTED"
    UNKNOWN = "UNKNOWN"
    TIMED_OUT = "TIMED_OUT"


class Mode(StrEnum):
    """Top-level HFSM coordinator operating mode."""

    PAUSED = "PAUSED"
    ACTIVE = "ACTIVE"
    COMPLETE = "COMPLETE"
    FAILED = "FAILED"
    QUARANTINED = "QUARANTINED"


class Phase(StrEnum):
    """Single-owner execution phase inside the coordinator."""

    NONE = "NONE"
    PLANNING = "PLANNING"
    READY = "READY"
    AWAITING = "AWAITING"


class StopCode(StrEnum):
    """Closed vocabulary of terminal, quarantine, suspension, and branch control stops."""

    # Terminal stops
    GOAL_VERIFIED = "GOAL_VERIFIED"
    PRIOR_ART_VERIFIED = "PRIOR_ART_VERIFIED"
    OPERATOR_CANCELLED = "OPERATOR_CANCELLED"

    # Hard quarantine integrity violations (never recoverable as BRANCH_EXHAUSTED)
    HASH_MISMATCH = "HASH_MISMATCH"
    AXIOM_VIOLATION = "AXIOM_VIOLATION"
    RECEIPT_MISMATCH = "RECEIPT_MISMATCH"

    # Resumable durable suspensions (preserve cumulative BudgetLedger + GoalDAG)
    PAUSED_BUDGET = "PAUSED_BUDGET"
    PAUSED_AWAITING_PROPOSAL = "PAUSED_AWAITING_PROPOSAL"
    PAUSED_INFRA_UNAVAILABLE = "PAUSED_INFRA_UNAVAILABLE"

    # Branch and sequence control codes
    MACRO_STATE_CYCLE = "MACRO_STATE_CYCLE"
    REPEATED_CYCLE = "REPEATED_CYCLE"
    BRANCH_EXHAUSTED = "BRANCH_EXHAUSTED"
    OUTCOME_TIMEOUT = "OUTCOME_TIMEOUT"
    ACTION_LIMIT = "ACTION_LIMIT"
    RECOVERY_LIMIT = "RECOVERY_LIMIT"
    ENTRY_REFUSED = "ENTRY_REFUSED"
    PREREQUISITE_CHANGED = "PREREQUISITE_CHANGED"
    INTERRUPTED = "INTERRUPTED"


TERMINAL_STOP_CODES: frozenset[StopCode] = frozenset(
    {
        StopCode.GOAL_VERIFIED,
        StopCode.PRIOR_ART_VERIFIED,
        StopCode.OPERATOR_CANCELLED,
    }
)

QUARANTINE_STOP_CODES: frozenset[StopCode] = frozenset(
    {
        StopCode.HASH_MISMATCH,
        StopCode.AXIOM_VIOLATION,
        StopCode.RECEIPT_MISMATCH,
    }
)

SUSPENSION_STOP_CODES: frozenset[StopCode] = frozenset(
    {
        StopCode.PAUSED_BUDGET,
        StopCode.PAUSED_AWAITING_PROPOSAL,
        StopCode.PAUSED_INFRA_UNAVAILABLE,
    }
)


class Capability(BaseModel):
    """Registered adapter capability with orthogonal side-effect class and idempotency."""

    model_config = STRICT_CONFIG

    name: str = Field(min_length=1)
    side_effect: SideEffectClass
    idempotent: bool
    description: str = Field(min_length=1)


class Catalog(BaseModel):
    """Versioned immutable catalog of capabilities authorized for a campaign."""

    model_config = STRICT_CONFIG

    version: str = Field(min_length=1)
    capabilities: tuple[Capability, ...] = Field(min_length=1)

    @model_validator(mode="after")
    def _validate_unique_names(self) -> Catalog:
        seen: set[str] = set()
        for cap in self.capabilities:
            if cap.name in seen:
                raise ValueError(f"Duplicate capability name in catalog: {cap.name!r}")
            seen.add(cap.name)
        return self

    def lookup(self, name: str) -> Capability | None:
        """Return the named capability or None if absent from this catalog version."""
        for cap in self.capabilities:
            if cap.name == name:
                return cap
        return None


class BudgetLedger(BaseModel):
    """Persistent cumulative resource budgets preserved across resumable suspensions."""

    model_config = STRICT_CONFIG

    max_actions: int = Field(ge=1)
    used_actions: int = Field(ge=0, default=0)
    max_wall_seconds: float = Field(gt=0.0)
    used_wall_seconds: float = Field(ge=0.0, default=0.0)
    max_storage_bytes: int = Field(ge=1)
    used_storage_bytes: int = Field(ge=0, default=0)
    max_tokens: int = Field(ge=1)
    used_tokens: int = Field(ge=0, default=0)

    def exceeded_reason(self) -> str | None:
        """Return the first exceeded budget dimension or None if all budgets have headroom."""
        if self.used_actions >= self.max_actions:
            return f"actions {self.used_actions}/{self.max_actions}"
        if self.used_wall_seconds >= self.max_wall_seconds:
            return f"wall_seconds {self.used_wall_seconds:.2f}/{self.max_wall_seconds:.2f}"
        if self.used_storage_bytes >= self.max_storage_bytes:
            return f"storage_bytes {self.used_storage_bytes}/{self.max_storage_bytes}"
        if self.used_tokens >= self.max_tokens:
            return f"tokens {self.used_tokens}/{self.max_tokens}"
        return None

    def consume(
        self,
        *,
        actions: int = 0,
        wall_seconds: float = 0.0,
        storage_bytes: int = 0,
        tokens: int = 0,
    ) -> BudgetLedger:
        """Return a new BudgetLedger with non-negative cumulative increments applied."""
        if actions < 0 or wall_seconds < 0.0 or storage_bytes < 0 or tokens < 0:
            raise ValueError("Budget consumption increments must be non-negative")
        return BudgetLedger(
            max_actions=self.max_actions,
            used_actions=self.used_actions + actions,
            max_wall_seconds=self.max_wall_seconds,
            used_wall_seconds=self.used_wall_seconds + wall_seconds,
            max_storage_bytes=self.max_storage_bytes,
            used_storage_bytes=self.used_storage_bytes + storage_bytes,
            max_tokens=self.max_tokens,
            used_tokens=self.used_tokens + tokens,
        )


class SequenceLimits(BaseModel):
    """Per-sequence execution caps enforced by the coordinator."""

    model_config = STRICT_CONFIG

    max_actions: int = Field(ge=1)
    max_recoveries: int = Field(ge=0)
    step_timeout_seconds: float = Field(gt=0.0)


class CycleConfig(BaseModel):
    """Configurable semantic cycle-detection parameters (no hardcoded game defaults)."""

    model_config = STRICT_CONFIG

    max_period: int = Field(ge=1)
    max_repeats: int = Field(ge=2)
    stall_horizon: int = Field(ge=2)


class ProposedStep(BaseModel):
    """Single step proposed by a planner or async reasoning proposer."""

    model_config = STRICT_CONFIG

    capability: str = Field(min_length=1)
    target_id: str = Field(min_length=1)
    payload_json: str = Field(min_length=2)
    prerequisite_keys: tuple[str, ...] = ()


class Proposal(BaseModel):
    """Ordered sequence of steps bound to a catalog version, revision, and epoch."""

    model_config = STRICT_CONFIG

    proposal_id: str = Field(min_length=1)
    catalog_version: str = Field(min_length=1)
    observation_revision: int = Field(ge=0)
    epoch: int = Field(ge=0)
    steps: tuple[ProposedStep, ...] = Field(min_length=1)


class Intent(BaseModel):
    """Single-owner adapter intent written ahead of execution in the campaign journal."""

    model_config = STRICT_CONFIG

    run_id: str = Field(min_length=1)
    sequence_id: int = Field(ge=1)
    capability: str = Field(min_length=1)
    target_id: str = Field(min_length=1)
    statement_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    epoch: int = Field(ge=0)
    revision: int = Field(ge=0)
    payload_json: str = Field(min_length=2)
    side_effect: SideEffectClass
    idempotent: bool


class Receipt(BaseModel):
    """Immutable adapter outcome verified by the pre-mutation receipt guard."""

    model_config = STRICT_CONFIG

    run_id: str = Field(min_length=1)
    intent_sequence_id: int = Field(ge=1)
    capability: str = Field(min_length=1)
    target_id: str = Field(min_length=1)
    statement_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    epoch: int = Field(ge=0)
    status: ReceiptStatus
    detail: str = Field(min_length=1)
    elapsed_seconds: float = Field(ge=0.0)
    artifact_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")


class StepStop(BaseModel):
    """Typed stop or suspension emitted by the HFSM core or reflexes."""

    model_config = STRICT_CONFIG

    code: StopCode
    detail: str = Field(min_length=1)
    trigger_target: str | None = None
