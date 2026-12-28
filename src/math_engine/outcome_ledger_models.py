"""Strict Pydantic v2 models for the canonical outcome ledger and per-family outcome stats."""

from __future__ import annotations

import hashlib
from collections.abc import Mapping
from types import MappingProxyType

from pydantic import BaseModel, Field, model_validator

from math_engine.catalog.models import RouteDecisionSource, SolverFamily
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.scorecard_models import (
    BOARD_TASK_ID_PATTERN,
    DragFinding,
    OutcomeClass,
    TokenBreakdown,
)


class OutcomeLedgerEntry(BaseModel):
    """Canonical per-problem outcome & resource record feeding Phase 5A RoutePolicy."""

    model_config = STRICT_CONFIG

    entry_id: str = Field(min_length=1)
    problem_key: str = Field(min_length=1)
    board_task_id: str | None = Field(default=None, pattern=BOARD_TASK_ID_PATTERN)
    source_catalog: str = Field(min_length=1)
    source_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    statement_lock_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    statement_contract_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    encoding_payload_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    predicted_family: SolverFamily | None = None
    executed_solver_id: str | None = None
    executed_family: SolverFamily | None = None
    executed_arm_id: str | None = Field(default=None, exclude_if=lambda v: v is None)
    baseline_arm_id: str | None = Field(default=None, exclude_if=lambda v: v is None)
    route_source: RouteDecisionSource | None = Field(default=None, exclude_if=lambda v: v is None)
    requested_timeout_seconds: float | None = Field(
        default=None, gt=0.0, exclude_if=lambda v: v is None
    )
    requested_max_memory_mb: int | None = Field(
        default=None, ge=128, exclude_if=lambda v: v is None
    )
    requested_max_iterations: int | None = Field(
        default=None, ge=1, le=20, exclude_if=lambda v: v is None
    )
    requested_max_finite_order: int | None = Field(
        default=None, ge=1, exclude_if=lambda v: v is None
    )
    requested_atp_slice_seconds: float | None = Field(
        default=None, gt=0.0, exclude_if=lambda v: v is None
    )
    requested_max_retrieved_premises: int | None = Field(
        default=None, ge=1, exclude_if=lambda v: v is None
    )
    method_annotation: str | None = None
    engine_version: str = Field(min_length=1)
    image_digest: str | None = None
    budget_mode: str | None = None
    seed: int | None = None
    policy_version: str | None = None
    policy_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    host: str | None = None
    outcome_class: OutcomeClass
    verified: bool
    measured_wall_ms: float | None = Field(default=None, ge=0.0)
    solve_wall_ms: float | None = Field(default=None, ge=0.0)
    replay_wall_ms: float | None = Field(default=None, ge=0.0)
    measured_cpu_ms: float | None = Field(default=None, ge=0.0)
    peak_rss_mb: float | None = Field(default=None, ge=0.0)
    llm_calls: int | None = Field(default=None, ge=0)
    token_breakdown: TokenBreakdown | None = None
    retry_count: int | None = Field(default=None, ge=0)
    storage_bytes: int | None = Field(default=None, ge=0)
    certificate_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    result_file_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    repair_report_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    source_receipt_path: str = Field(min_length=1)
    retained_certificate_paths: tuple[str, ...] | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    retained_manifest_path: str | None = Field(default=None, exclude_if=lambda v: v is None)
    retained_manifest_sha256: str | None = Field(
        default=None, pattern=r"^[0-9a-f]{64}$", exclude_if=lambda v: v is None
    )
    recorded_utc: str = Field(min_length=1)


# The FamilyOutcomeStats field counting each outcome class; every class has exactly one.
FAMILY_COUNT_FIELD: Mapping[OutcomeClass, str] = MappingProxyType(
    {
        OutcomeClass.COMPLETE_THEOREM: "complete_theorems",
        OutcomeClass.FINITE_WITNESS: "finite_witnesses",
        OutcomeClass.CERTIFIED_FINITE_OBSTRUCTION: "certified_obstructions",
        OutcomeClass.BOUNDED_SEARCH_FAILURE: "bounded_failures",
        OutcomeClass.CENSORED_TIMEOUT: "censored_timeouts",
        OutcomeClass.NOVELTY_VETO: "novelty_vetoes",
        OutcomeClass.INFRASTRUCTURE_FAILURE: "infra_failures",
        OutcomeClass.UNSUPPORTED_SCHEMA: "unsupported",
        OutcomeClass.AWAITING_EXTERNAL_INPUT: "awaiting_external_input",
        OutcomeClass.BUDGET_SUSPENDED: "budget_suspensions",
        OutcomeClass.INTEGRITY_REJECTED: "integrity_rejections",
        OutcomeClass.OPERATOR_CANCELLED: "operator_cancellations",
        OutcomeClass.CONTROL_STOP: "control_stops",
    }
)


def family_outcome_counts(counts: Mapping[OutcomeClass, int]) -> dict[str, int]:
    """FamilyOutcomeStats count fields for a family's per-class outcome counts."""
    return {field: counts.get(cls, 0) for cls, field in FAMILY_COUNT_FIELD.items()}


class FamilyOutcomeStats(BaseModel):
    """Per-solver-family aggregated outcome, retry, divergence, and timing breakdown."""

    model_config = STRICT_CONFIG

    family: str = Field(min_length=1)
    attempted: int = Field(ge=0)
    complete_theorems: int = Field(ge=0)
    finite_witnesses: int = Field(ge=0)
    certified_obstructions: int = Field(ge=0)
    bounded_failures: int = Field(ge=0)
    censored_timeouts: int = Field(ge=0)
    novelty_vetoes: int = Field(ge=0)
    infra_failures: int = Field(ge=0)
    unsupported: int = Field(ge=0)
    # Campaign dispositions: omitted from the sealed form while zero, so a solver-batch ledger
    # (which cannot hold them) serializes, and keeps its seal, exactly as before they existed.
    awaiting_external_input: int = Field(default=0, ge=0, exclude_if=lambda v: v == 0)
    budget_suspensions: int = Field(default=0, ge=0, exclude_if=lambda v: v == 0)
    integrity_rejections: int = Field(default=0, ge=0, exclude_if=lambda v: v == 0)
    operator_cancellations: int = Field(default=0, ge=0, exclude_if=lambda v: v == 0)
    control_stops: int = Field(default=0, ge=0, exclude_if=lambda v: v == 0)
    known_retry_total: int = Field(ge=0)
    unknown_retry_entries: int = Field(default=0, ge=0)
    route_divergence_count: int = Field(ge=0)
    median_measured_wall_ms: float | None = Field(default=None, ge=0.0)
    total_measured_wall_ms: float = Field(ge=0.0)

    @model_validator(mode="after")
    def _validate_every_attempt_counted(self) -> FamilyOutcomeStats:
        counted = (
            self.complete_theorems
            + self.finite_witnesses
            + self.certified_obstructions
            + self.bounded_failures
            + self.censored_timeouts
            + self.novelty_vetoes
            + self.infra_failures
            + self.unsupported
            + self.awaiting_external_input
            + self.budget_suspensions
            + self.integrity_rejections
            + self.operator_cancellations
            + self.control_stops
        )
        if counted != self.attempted:
            raise ValueError(
                f"family {self.family!r} counts {counted} outcomes for {self.attempted} attempts"
            )
        return self


class OutcomeLedger(BaseModel):
    """Immutable SHA-256-sealed outcome ledger with top-3 bottlenecks and shadow-eval gate."""

    model_config = STRICT_CONFIG

    schema_version: int = Field(default=1, ge=1)
    ledger_id: str = Field(min_length=1)
    generated_utc: str = Field(min_length=1)
    entry_count: int = Field(ge=0)
    unique_problem_count: int = Field(ge=0)
    non_unsupported_count: int = Field(ge=0)
    unique_eligible_problem_count: int = Field(default=0, ge=0)
    families_covered: int = Field(ge=0)
    eligible_for_shadow_policy_eval: bool
    policy_update_gate_reason: str = Field(min_length=1)
    budget_mode_counts: dict[str, int] = Field(default_factory=dict)
    outcome_counts: dict[str, int] = Field(default_factory=dict)
    family_stats: tuple[FamilyOutcomeStats, ...] = ()
    top_bottlenecks: tuple[DragFinding, ...] = Field(default=(), max_length=3)
    action_required_code: str | None = None
    outcome_variance_line: str = Field(min_length=1)
    entries: tuple[OutcomeLedgerEntry, ...] = ()
    ledger_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")


def compute_ledger_sha256(ledger: OutcomeLedger) -> str:
    """Compute a deterministic SHA-256 over an OutcomeLedger excluding `ledger_sha256`."""
    payload = ledger.model_copy(update={"ledger_sha256": "0" * 64}).model_dump_json()
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()
