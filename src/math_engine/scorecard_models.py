"""Strict Pydantic v2 models for per-solve drag scorecards and the canonical outcome ledger.

Enforces zero-fabrication telemetry (Codex 4cc6 scorecard-review.md):
- Unmeasured historical phases, CPU/RSS, predicted/executed plugin families, original source
  hashes, and LLM token counts MUST remain explicit `None` / `unmeasured` (never zeros).
- Distinguishes `measured` vs `engine_only_partial` vs `unmeasured` phase scope so offline
  bookkeeping or replay checks are never presented as end-to-end solve wall time.
- Separates token categories (`input_tokens`, `cached_input_tokens`, `output_tokens`,
  `reasoning_tokens`) rather than blindly summing potentially overlapping provider subsets.
- Separates `encoding_payload_sha256` from `statement_contract_sha256`, and `source_sha256`
  from `statement_lock_sha256`, preserving `budget_mode` (`live_combined` vs
  `imported_replay_only`) and supplemental file hashes.
"""

from __future__ import annotations

import hashlib
import re
from collections.abc import Mapping
from enum import StrEnum
from types import MappingProxyType
from typing import Literal

from pydantic import BaseModel, Field, model_validator

from math_engine.catalog.models import RouteDecisionSource, SolverFamily
from math_engine.exec_core.contracts import (
    QUARANTINE_STOP_CODES,
    STRICT_CONFIG,
    TERMINAL_STOP_CODES,
    Mode,
    StopCode,
)
from math_engine.host_verification_models import HostKernelVerificationReceipt

MeasurementStatus = Literal["measured", "engine_only_partial", "unmeasured"]
FindingSeverity = Literal["info", "warn", "action_required"]
BOARD_TASK_ID_PATTERN = (
    r"^[0-9a-f]{8}(?:-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})?$"
)
_BOARD_TASK_ID_RE = re.compile(BOARD_TASK_ID_PATTERN)


def validate_board_task_id(task_id: str | None) -> str | None:
    """Validate optional Corvis board task UUID or 8-hex prefix (None stays None)."""
    if task_id is None:
        return None
    if not _BOARD_TASK_ID_RE.fullmatch(task_id):
        raise ValueError(
            f"board_task_id must be a lowercase UUID or 8-hex prefix, got {task_id!r}"
        )
    return task_id


class TelemetryFormatError(ValueError):
    """Raised when a retained telemetry or repair-report JSON file is malformed or mismatched."""


class LedgerConflictError(ValueError):
    """Raised when two OutcomeLedgerEntries share an entry_id with conflicting content."""


class LedgerIntegrityError(ValueError):
    """Raised when a persisted scorecard or ledger fails SHA-256 seal or consistency checks."""


class ScorecardPhase(StrEnum):
    """Canonical non-overlapping phases of an end-to-end mathematical solve."""

    SCREENING = "screening"
    NATIVE_SEARCH = "native_search"
    LEAN_FORMALIZATION_REPAIR = "lean_formalization_repair"
    DUAL_KERNEL_VERIFICATION = "dual_kernel_verification"
    AUDIT_WAIT = "audit_wait"
    PUBLICATION = "publication"


class OutcomeClass(StrEnum):
    """Distinct mathematical vs. operational outcome categories.

    The last five are campaign dispositions with no solver-batch counterpart.
    """

    COMPLETE_THEOREM = "complete_theorem"
    FINITE_WITNESS = "finite_witness"
    CERTIFIED_FINITE_OBSTRUCTION = "certified_finite_obstruction"
    BOUNDED_SEARCH_FAILURE = "bounded_search_failure"
    CENSORED_TIMEOUT = "censored_timeout"
    NOVELTY_VETO = "novelty_veto"
    INFRASTRUCTURE_FAILURE = "infrastructure_failure"
    UNSUPPORTED_SCHEMA = "unsupported_schema"
    AWAITING_EXTERNAL_INPUT = "awaiting_external_input"
    BUDGET_SUSPENDED = "budget_suspended"
    INTEGRITY_REJECTED = "integrity_rejected"
    OPERATOR_CANCELLED = "operator_cancelled"
    CONTROL_STOP = "control_stop"


_CAMPAIGN_OUTCOME_BY_STOP: Mapping[StopCode, OutcomeClass] = MappingProxyType(
    {
        StopCode.GOAL_VERIFIED: OutcomeClass.COMPLETE_THEOREM,
        StopCode.PRIOR_ART_VERIFIED: OutcomeClass.NOVELTY_VETO,
        StopCode.OPERATOR_CANCELLED: OutcomeClass.OPERATOR_CANCELLED,
        StopCode.HASH_MISMATCH: OutcomeClass.INTEGRITY_REJECTED,
        StopCode.AXIOM_VIOLATION: OutcomeClass.INTEGRITY_REJECTED,
        StopCode.RECEIPT_MISMATCH: OutcomeClass.INTEGRITY_REJECTED,
        StopCode.PAUSED_BUDGET: OutcomeClass.BUDGET_SUSPENDED,
        StopCode.PAUSED_AWAITING_PROPOSAL: OutcomeClass.AWAITING_EXTERNAL_INPUT,
        StopCode.PAUSED_INFRA_UNAVAILABLE: OutcomeClass.INFRASTRUCTURE_FAILURE,
        StopCode.BRANCH_EXHAUSTED: OutcomeClass.BOUNDED_SEARCH_FAILURE,
        StopCode.OUTCOME_TIMEOUT: OutcomeClass.CENSORED_TIMEOUT,
        StopCode.MACRO_STATE_CYCLE: OutcomeClass.CONTROL_STOP,
        StopCode.REPEATED_CYCLE: OutcomeClass.CONTROL_STOP,
        StopCode.ACTION_LIMIT: OutcomeClass.CONTROL_STOP,
        StopCode.RECOVERY_LIMIT: OutcomeClass.CONTROL_STOP,
        StopCode.ENTRY_REFUSED: OutcomeClass.CONTROL_STOP,
        StopCode.PREREQUISITE_CHANGED: OutcomeClass.CONTROL_STOP,
        StopCode.INTERRUPTED: OutcomeClass.CONTROL_STOP,
    }
)


def campaign_outcome_class(mode: Mode, stop: StopCode) -> OutcomeClass:
    """Map a campaign's recorded mode and frozen stop to its reported outcome class.

    A quarantined campaign is an integrity rejection whatever stop it later recorded (the
    coordinator keeps quarantine sticky). Otherwise every StopCode has exactly one class, with
    no fallback: a stop missing from the table raises, and the suite checks it against the enum.
    """
    if mode is Mode.QUARANTINED:
        return OutcomeClass.INTEGRITY_REJECTED
    return _CAMPAIGN_OUTCOME_BY_STOP[stop]


def campaign_claims_theorem(mode: Mode, stop: StopCode) -> bool:
    """A recorded outcome claims a verified theorem only as COMPLETE with GOAL_VERIFIED."""
    return mode is Mode.COMPLETE and stop is StopCode.GOAL_VERIFIED


def campaign_modes_for_stop(stop: StopCode) -> frozenset[Mode]:
    """Every mode the coordinator can leave a campaign in beside `stop`.

    Its apply_stop groups give one mode per stop; a quarantine stays sticky against any later
    stop; and a quarantined or completed coordinator refuses entry without applying the stop.
    """
    if stop in QUARANTINE_STOP_CODES:
        applied = Mode.QUARANTINED
    elif stop in TERMINAL_STOP_CODES:
        applied = Mode.COMPLETE
    else:
        applied = Mode.PAUSED
    refused_entry = {Mode.COMPLETE} if stop is StopCode.ENTRY_REFUSED else set()
    return frozenset({applied, Mode.QUARANTINED, *refused_entry})


ExternalInputKind = Literal[
    "semantic_readback", "prior_art_resolution", "proof_artifact", "final_audit"
]
ExternalCostStatus = Literal["external_untracked", "measured"]
MAX_EXTERNAL_WALL_MS: float = 1e12
MAX_EXTERNAL_LLM_CALLS: int = 10_000_000
MAX_EXTERNAL_TOKENS: int = 10**12


class TokenBreakdown(BaseModel):
    """Non-conflated LLM token categories (cached/reasoning may overlap parent totals by vendor)."""

    model_config = STRICT_CONFIG
    input_tokens: int = Field(ge=0)
    cached_input_tokens: int = Field(ge=0, default=0)
    output_tokens: int = Field(ge=0)
    reasoning_tokens: int = Field(ge=0, default=0)


class ExternalTokenBreakdown(BaseModel):
    """External session token counts; all four keys are required and null means unreported."""

    model_config = STRICT_CONFIG
    input_tokens: int | None = Field(ge=0, le=MAX_EXTERNAL_TOKENS)
    cached_input_tokens: int | None = Field(ge=0, le=MAX_EXTERNAL_TOKENS)
    output_tokens: int | None = Field(ge=0, le=MAX_EXTERNAL_TOKENS)
    reasoning_tokens: int | None = Field(ge=0, le=MAX_EXTERNAL_TOKENS)

    def values(self) -> tuple[int | None, ...]:
        """Return the four token counts in canonical field order."""
        return (self.input_tokens, self.cached_input_tokens,
                self.output_tokens, self.reasoning_tokens)


class ExternalInputRecord(BaseModel):
    """One campaign input supplied by an outside session, untracked or with measured cost."""

    model_config = STRICT_CONFIG

    kind: ExternalInputKind
    supplied_by: str | None = Field(min_length=1)
    evidence_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    cost_status: ExternalCostStatus = "external_untracked"
    wall_ms: float | None = Field(
        default=None, gt=0.0, le=MAX_EXTERNAL_WALL_MS, allow_inf_nan=False,
        exclude_if=lambda v: v is None,
    )
    llm_calls: int | None = Field(
        default=None, ge=0, le=MAX_EXTERNAL_LLM_CALLS, exclude_if=lambda v: v is None,
    )
    token_breakdown: ExternalTokenBreakdown | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    model: str | None = Field(default=None, min_length=1, exclude_if=lambda v: v is None)

    @model_validator(mode="after")
    def _validate_cost_truthfulness(self) -> ExternalInputRecord:
        if self.supplied_by is not None and not self.supplied_by.strip():
            raise ValueError("supplied_by must not be blank")
        if self.model is not None and not self.model.strip():
            raise ValueError("model must not be blank")
        if self.cost_status == "external_untracked":
            if (
                self.wall_ms is not None
                or self.llm_calls is not None
                or self.token_breakdown is not None
                or self.model is not None
            ):
                raise ValueError(
                    "external_untracked record must leave wall_ms, llm_calls, "
                    "token_breakdown, and model null"
                )
            return self
        if self.supplied_by is None:
            raise ValueError("measured external input requires non-null supplied_by")
        if self.wall_ms is None and self.token_breakdown is None:
            raise ValueError("measured external input requires wall_ms and/or token_breakdown")
        if self.token_breakdown is not None:
            if sum(v for v in self.token_breakdown.values() if v is not None) <= 0:
                raise ValueError("measured external token_breakdown must have positive total")
            if self.llm_calls is None or self.llm_calls < 1:
                raise ValueError("measured external token_breakdown requires llm_calls >= 1")
        elif (self.llm_calls is not None and self.llm_calls > 0) or self.model is not None:
            raise ValueError("llm_calls > 0 or model requires non-null token_breakdown")
        return self


class ExternalCostSummary(BaseModel):
    """Aggregated measured external session costs (never fabricates zero for untracked inputs)."""

    model_config = STRICT_CONFIG

    measured_input_count: int = Field(ge=1)
    untracked_input_count: int = Field(ge=0)
    all_external_inputs_measured: bool
    untracked_kinds: tuple[ExternalInputKind, ...] = ()
    measured_wall_ms: float | None = Field(default=None, gt=0.0, allow_inf_nan=False)
    wall_ms_complete: bool
    missing_wall_ms_kinds: tuple[ExternalInputKind, ...] = ()
    measured_llm_calls: int | None = Field(default=None, ge=0)
    token_breakdown: ExternalTokenBreakdown | None = None
    tokens_complete: bool
    missing_token_kinds: tuple[ExternalInputKind, ...] = ()


def _sum_optional_tokens(vals: tuple[int | None, ...]) -> int | None:
    total = 0
    for val in vals:
        if val is None:
            return None
        total += val
    return total


def summarize_external_costs(
    records: tuple[ExternalInputRecord, ...],
) -> ExternalCostSummary | None:
    """Aggregate measured external session costs; returns None when all inputs are untracked."""
    measured = tuple(r for r in records if r.cost_status == "measured")
    if not measured:
        return None
    untracked = tuple(r.kind for r in records if r.cost_status != "measured")
    missing_wall = tuple(r.kind for r in records if r.wall_ms is None)
    missing_tok = tuple(
        r.kind for r in records
        if r.llm_calls is None
        or (r.token_breakdown is not None and any(v is None for v in r.token_breakdown.values()))
    )
    walls = tuple(r.wall_ms for r in measured if r.wall_ms is not None)
    total_wall: float | None = None
    if walls:
        raw_wall = sum(walls)
        total_wall = round(raw_wall, 3) if raw_wall >= 0.001 else raw_wall
    calls = tuple(r.llm_calls for r in measured if r.llm_calls is not None)
    toks = tuple(r.token_breakdown for r in measured if r.token_breakdown is not None)
    tok_summary = (
        ExternalTokenBreakdown(
            input_tokens=_sum_optional_tokens(tuple(t.input_tokens for t in toks)),
            cached_input_tokens=_sum_optional_tokens(tuple(t.cached_input_tokens for t in toks)),
            output_tokens=_sum_optional_tokens(tuple(t.output_tokens for t in toks)),
            reasoning_tokens=_sum_optional_tokens(tuple(t.reasoning_tokens for t in toks)),
        )
        if toks else None
    )
    return ExternalCostSummary(
        measured_input_count=len(measured), untracked_input_count=len(untracked),
        all_external_inputs_measured=(not untracked), untracked_kinds=untracked,
        measured_wall_ms=total_wall, wall_ms_complete=(not missing_wall),
        missing_wall_ms_kinds=missing_wall, measured_llm_calls=sum(calls) if calls else None,
        token_breakdown=tok_summary, tokens_complete=(not missing_tok),
        missing_token_kinds=missing_tok,
    )


class PhaseCostRecord(BaseModel):
    """Measured, engine-only-partial, or unmeasured cost breakdown for one solve phase."""

    model_config = STRICT_CONFIG

    phase: ScorecardPhase
    measurement_status: MeasurementStatus
    wall_ms: float | None = Field(default=None, ge=0.0)
    cpu_ms: float | None = Field(default=None, ge=0.0)
    peak_rss_mb: float | None = Field(default=None, ge=0.0)
    llm_calls: int | None = Field(default=None, ge=0)
    token_breakdown: TokenBreakdown | None = None
    wall_share_of_measured_engine: float | None = Field(default=None, ge=0.0, le=1.0)
    action_count: int = Field(default=0, ge=0)
    failed_action_count: int = Field(default=0, ge=0)
    retry_count: int = Field(default=0, ge=0)
    storage_bytes: int | None = Field(default=None, ge=0)
    source_receipts: tuple[str, ...] = ()
    notes: str = Field(min_length=1)

    @model_validator(mode="after")
    def _validate_truthfulness(self) -> PhaseCostRecord:
        if self.measurement_status == "unmeasured":
            if self.wall_ms is not None or self.wall_share_of_measured_engine is not None:
                raise ValueError(
                    "unmeasured phase must have wall_ms=None and wall_share_of_measured_engine=None"
                )
        elif self.wall_ms is None:
            raise ValueError(f"{self.measurement_status} phase requires non-null wall_ms")
        if self.llm_calls is None and self.token_breakdown is not None:
            raise ValueError("token_breakdown must be None when llm_calls is None (unmeasured)")
        return self


class DragFinding(BaseModel):
    """Single actionable signal-vs-noise or drag bottleneck (capped at top 3 per summary)."""

    model_config = STRICT_CONFIG

    cause_code: str = Field(min_length=1)
    severity: FindingSeverity
    phase: ScorecardPhase | None = None
    metric_summary: str = Field(min_length=1)
    detail: str = Field(min_length=1)
    recommended_action: str = Field(min_length=1)


class SolveScorecard(BaseModel):
    """Immutable, SHA-256-sealed per-solve wall/CPU/RSS/token drag scorecard.

    Schema 2 reports the campaign's own stop through `campaign_outcome_class`; `verified` is
    set only by the evidence-bound completion check. `llm_calls` and `token_breakdown` count
    engine LLM callbacks only; inputs outside sessions supplied are in `external_inputs`,
    whose cost is untracked rather than zero.
    """

    model_config = STRICT_CONFIG

    schema_version: Literal[2] = 2
    slug: str = Field(min_length=1)
    problem_id: str = Field(min_length=1)
    board_task_id: str | None = Field(default=None, pattern=BOARD_TASK_ID_PATTERN)
    source_url: str = Field(min_length=1)
    final_mode: Mode
    final_stop_code: StopCode
    outcome_class: OutcomeClass
    verified: bool
    external_inputs: tuple[ExternalInputRecord, ...] = ()
    inactive_external_inputs: tuple[ExternalInputRecord, ...] = Field(
        default=(), exclude_if=lambda v: not v
    )
    external_cost_summary: ExternalCostSummary | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    predicted_family: SolverFamily | None = None
    executed_family: SolverFamily | None = None
    route_policy_id: str | None = Field(default=None, exclude_if=lambda v: v is None)
    route_policy_sha256: str | None = Field(
        default=None, pattern=r"^[0-9a-f]{64}$", exclude_if=lambda v: v is None
    )
    executed_arm_id: str | None = Field(default=None, exclude_if=lambda v: v is None)
    baseline_arm_id: str | None = Field(default=None, exclude_if=lambda v: v is None)
    route_source: RouteDecisionSource | None = Field(default=None, exclude_if=lambda v: v is None)
    method_annotation: str | None = None
    host: str | None = None
    image_digest: str | None = None
    statement_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    sealed_artifact_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    export_ndjson_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    export_bytes: int | None = Field(default=None, ge=0)
    host_kernel_verification: HostKernelVerificationReceipt | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    prior_art_hits: int = Field(ge=0)
    prior_art_gaps: int = Field(ge=0)
    total_actions: int = Field(ge=0)
    failed_actions: int = Field(default=0, ge=0)
    total_retries: int = Field(ge=0)
    bookkeeping_actions: int = Field(default=0, ge=0)
    bookkeeping_wall_ms: float = Field(default=0.0, ge=0.0)
    unclassified_actions: int = Field(default=0, ge=0)
    unclassified_wall_ms: float = Field(default=0.0, ge=0.0)
    used_storage_bytes: int | None = Field(default=None, ge=0)
    total_measured_engine_wall_ms: float = Field(ge=0.0)
    end_to_end_wall_ms_complete: bool = False
    independent_audit_wall_ms: float | None = Field(default=None, ge=0.0)
    measured_phase_count: int = Field(ge=0)
    unmeasured_phases: tuple[ScorecardPhase, ...] = ()
    total_measured_cpu_ms: float | None = Field(default=None, ge=0.0)
    peak_rss_mb: float | None = Field(default=None, ge=0.0)
    llm_calls: int | None = Field(default=None, ge=0)
    token_breakdown: TokenBreakdown | None = None
    phases: tuple[PhaseCostRecord, ...] = Field(min_length=1)
    top_drag_causes: tuple[DragFinding, ...] = Field(default=(), max_length=3)
    action_required_code: str | None = None
    outcome_variance_line: str = Field(min_length=1)
    scorecard_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")

    @model_validator(mode="after")
    def _validate_phases_unique(self) -> SolveScorecard:
        phase_ids = [p.phase for p in self.phases]
        if len(phase_ids) != len(set(phase_ids)):
            raise ValueError("SolveScorecard.phases contains duplicate ScorecardPhase entries")
        return self

    @model_validator(mode="after")
    def _validate_stop_outcome(self) -> SolveScorecard:
        if self.final_mode not in campaign_modes_for_stop(self.final_stop_code):
            raise ValueError(
                f"final_mode {self.final_mode.value} is impossible for stop "
                f"{self.final_stop_code.value}"
            )
        if self.outcome_class is not campaign_outcome_class(self.final_mode, self.final_stop_code):
            raise ValueError(
                f"outcome_class {self.outcome_class.value} does not report "
                f"{self.final_mode.value}/{self.final_stop_code.value}"
            )
        if self.verified is not campaign_claims_theorem(self.final_mode, self.final_stop_code):
            raise ValueError(
                "verified must hold exactly for an evidence-bound COMPLETE/GOAL_VERIFIED"
            )
        return self

    @model_validator(mode="after")
    def _validate_host_kernel_verification(self) -> SolveScorecard:
        rec = self.host_kernel_verification
        if rec is None:
            return self
        if (
            not rec.verified
            or not _host_kernel_proof_blob_matches(rec, self.sealed_artifact_sha256)
            or rec.statement_sha256 != self.statement_sha256
            or rec.export_ndjson_sha256 != self.export_ndjson_sha256
        ):
            raise ValueError(
                "host_kernel_verification must be verified and match scorecard "
                "proof_blob_sha256, statement_sha256, and export_ndjson_sha256"
            )
        return self

    @model_validator(mode="after")
    def _validate_external_cost_summary(self) -> SolveScorecard:
        expected = summarize_external_costs(self.external_inputs)
        if self.external_cost_summary != expected:
            raise ValueError(
                "external_cost_summary must match the summary derived from external_inputs"
            )
        active_keys = {(r.kind, r.evidence_sha256) for r in self.external_inputs}
        for rec in self.inactive_external_inputs:
            if rec.cost_status != "measured" or (rec.kind, rec.evidence_sha256) in active_keys:
                raise ValueError(
                    "inactive_external_inputs must hold only non-active measured records"
                )
        return self


def _host_kernel_proof_blob_matches(
    rec: HostKernelVerificationReceipt,
    sealed_artifact_sha256: str | None,
) -> bool:
    return rec.proof_blob_sha256 == sealed_artifact_sha256


def compute_scorecard_sha256(card: SolveScorecard) -> str:
    """Compute a deterministic SHA-256 over a SolveScorecard excluding `scorecard_sha256`."""
    payload = card.model_copy(update={"scorecard_sha256": "0" * 64}).model_dump_json()
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()
