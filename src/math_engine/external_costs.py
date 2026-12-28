"""Typed external session cost report ingestion, binding, merging, and resolution.

One-way layer below `campaign_metadata`: validates `ExternalCostReport` files bound to
`(campaign_slug, spec_sha256)`, reconciles measured external costs while preserving base
append-only semantics for untracked-only records, and binds active/inactive campaign slots
through a single canonical digest and session comparison.
"""

from __future__ import annotations

from pathlib import Path
from typing import Literal

from pydantic import BaseModel, Field, ValidationError, model_validator

from erdos_verifier.lock import compute_sha256
from math_engine.brain.state import CampaignState, SemanticReadbackReceipt
from math_engine.campaign_models import CampaignTargetSpec
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.scorecard_models import (
    MAX_EXTERNAL_LLM_CALLS,
    MAX_EXTERNAL_WALL_MS,
    ExternalInputKind,
    ExternalInputRecord,
    ExternalTokenBreakdown,
    TelemetryFormatError,
)


class AttributionBindingError(ValueError):
    """An outside-input attribution that cannot be bound to this campaign's own evidence."""


class ExternalCostRecord(BaseModel):
    """One measured external session cost entry bound to an artifact digest and session ID."""

    model_config = STRICT_CONFIG

    kind: ExternalInputKind
    session_id: str = Field(min_length=1)
    evidence_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    wall_ms: float | None = Field(
        default=None, gt=0.0, le=MAX_EXTERNAL_WALL_MS, allow_inf_nan=False
    )
    llm_calls: int | None = Field(default=None, ge=0, le=MAX_EXTERNAL_LLM_CALLS)
    token_breakdown: ExternalTokenBreakdown | None = None
    model: str | None = Field(default=None, min_length=1)

    def to_external_input_record(self) -> ExternalInputRecord:
        """Convert into a validated measured ExternalInputRecord."""
        return ExternalInputRecord(
            kind=self.kind,
            supplied_by=self.session_id,
            evidence_sha256=self.evidence_sha256,
            cost_status="measured",
            wall_ms=self.wall_ms,
            llm_calls=self.llm_calls,
            token_breakdown=self.token_breakdown,
            model=self.model,
        )

    @model_validator(mode="after")
    def _validate_measured_record(self) -> ExternalCostRecord:
        self.to_external_input_record()
        return self


class ExternalCostReport(BaseModel):
    """Typed external session cost report bound to one campaign slug and pinned spec digest."""

    model_config = STRICT_CONFIG

    schema_version: Literal[1]
    campaign_slug: str = Field(min_length=1)
    spec_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    records: tuple[ExternalCostRecord, ...] = Field(min_length=1)

    @model_validator(mode="after")
    def _validate_report(self) -> ExternalCostReport:
        if not self.campaign_slug.strip():
            raise ValueError("campaign_slug must not be blank")
        seen: set[tuple[ExternalInputKind, str]] = set()
        for rec in self.records:
            key = (rec.kind, rec.evidence_sha256)
            if key in seen:
                raise ValueError(
                    f"duplicate external cost record for {rec.kind}:{rec.evidence_sha256[:16]}"
                )
            seen.add(key)
        return self


def load_external_cost_report(path: Path) -> ExternalCostReport:
    """Strictly read and validate an ExternalCostReport JSON file (refuses symlinks)."""
    if path.is_symlink():
        raise TelemetryFormatError(f"External cost file must not be a symlink: {path}")
    try:
        return ExternalCostReport.model_validate_json(path.read_bytes())
    except (OSError, ValidationError) as exc:
        raise TelemetryFormatError(f"Malformed external cost JSON {path}: {exc}") from exc


def verify_external_cost_report_binding(
    report: ExternalCostReport,
    *,
    campaign_slug: str,
    pinned_spec_sha256: str,
) -> tuple[ExternalInputRecord, ...]:
    """Refuse an external cost report whose campaign slug or pinned spec digest does not match."""
    if report.campaign_slug != campaign_slug or report.spec_sha256 != pinned_spec_sha256:
        raise TelemetryFormatError(
            "External cost report campaign binding mismatch: "
            f"report=({report.campaign_slug!r}, {report.spec_sha256}) "
            f"campaign=({campaign_slug!r}, {pinned_spec_sha256})"
        )
    return tuple(rec.to_external_input_record() for rec in report.records)


def _merge_opt[T](first: T | None, second: T | None, *, label: str) -> T | None:
    if first is None:
        return second
    if second is None or first == second:
        return first
    raise TelemetryFormatError(f"Conflicting measured external costs for {label}")


def _merge_token_breakdowns(
    first: ExternalTokenBreakdown | None,
    second: ExternalTokenBreakdown | None,
    *,
    label: str,
) -> ExternalTokenBreakdown | None:
    if first is None:
        return second
    if second is None or first == second:
        return first
    return ExternalTokenBreakdown(
        input_tokens=_merge_opt(first.input_tokens, second.input_tokens, label=label),
        cached_input_tokens=_merge_opt(
            first.cached_input_tokens, second.cached_input_tokens, label=label
        ),
        output_tokens=_merge_opt(first.output_tokens, second.output_tokens, label=label),
        reasoning_tokens=_merge_opt(first.reasoning_tokens, second.reasoning_tokens, label=label),
    )


def _reconcile_measured_pair(
    current: ExternalInputRecord,
    candidate: ExternalInputRecord,
) -> ExternalInputRecord:
    if current == candidate:
        return current
    if (
        current.supplied_by is not None
        and candidate.supplied_by is not None
        and current.supplied_by != candidate.supplied_by
    ):
        raise TelemetryFormatError(
            f"Conflicting supplied_by for {current.kind}:{current.evidence_sha256[:16]}: "
            f"{current.supplied_by!r} != {candidate.supplied_by!r}"
        )
    if current.cost_status == "measured" and candidate.cost_status == "measured":
        tag = f"{current.kind}:{current.evidence_sha256[:16]}"
        return ExternalInputRecord(
            kind=current.kind,
            supplied_by=current.supplied_by,
            evidence_sha256=current.evidence_sha256,
            cost_status="measured",
            wall_ms=_merge_opt(current.wall_ms, candidate.wall_ms, label=tag),
            llm_calls=_merge_opt(current.llm_calls, candidate.llm_calls, label=tag),
            token_breakdown=_merge_token_breakdowns(
                current.token_breakdown, candidate.token_breakdown, label=tag
            ),
            model=_merge_opt(current.model, candidate.model, label=tag),
        )
    return current if current.cost_status == "measured" else candidate


def merge_external_input_records(
    existing: tuple[ExternalInputRecord, ...],
    incoming: tuple[ExternalInputRecord, ...],
) -> tuple[ExternalInputRecord, ...]:
    """Merge pairs touching at least one measured record; untracked-only pairs append unchanged."""
    result: list[ExternalInputRecord] = []
    for rec in (*existing, *incoming):
        key = (rec.kind, rec.evidence_sha256)
        match_idxs = [
            i for i, item in enumerate(result)
            if (item.kind, item.evidence_sha256) == key
            and (item.cost_status == "measured" or rec.cost_status == "measured")
        ]
        if not match_idxs:
            if rec not in result:
                result.append(rec)
            continue
        merged_rec = rec
        for idx in match_idxs:
            merged_rec = _reconcile_measured_pair(result[idx], merged_rec)
        result[match_idxs[0]] = merged_rec
        for idx in reversed(match_idxs[1:]):
            del result[idx]
    return tuple(result)


def _verify_record_binding(
    rec: ExternalInputRecord,
    *,
    expected_shas: frozenset[str],
    expected_session: str | None,
    missing_detail: str,
    prefix: str = "External cost",
) -> None:
    """Single canonical digest and session comparison shared by launcher and scorecard."""
    if not expected_shas:
        raise TelemetryFormatError(missing_detail)
    if expected_shas != {rec.evidence_sha256}:
        raise TelemetryFormatError(
            f"{prefix} digest mismatch for {rec.kind}: record={rec.evidence_sha256[:16]}"
        )
    if expected_session is not None and rec.supplied_by != expected_session:
        raise TelemetryFormatError(
            f"{prefix} session mismatch for {rec.kind}: "
            f"record={rec.supplied_by!r} expected={expected_session!r}"
        )


def _active_campaign_slots(
    state: CampaignState, spec: CampaignTargetSpec,
) -> tuple[tuple[ExternalInputKind, str, str | None], ...]:
    slots: list[tuple[ExternalInputKind, str, str | None]] = []
    if state.readback_receipt is not None:
        rb = state.readback_receipt
        slots.append(("semantic_readback", rb.readback_sha256, rb.reviewer_id))
    if state.prior_art_verified is not None:
        pa = state.prior_art_verified
        slots.append(("prior_art_resolution", pa.raw_body_sha256, pa.verified_by))
    supplied_files = {spec.proof_file_rel, spec.exact_witness_file_rel} - {None}
    sealed = state.sealed_artifact_sha256
    if sealed is not None and state.sealed_artifact_rel_path in supplied_files:
        slots.append(("proof_artifact", sealed, None))
    if state.final_audit_artifact_sha256 is not None:
        slots.append(("final_audit", state.final_audit_artifact_sha256, None))
    return tuple(slots)


def resolve_campaign_external_inputs(
    state: CampaignState,
    spec: CampaignTargetSpec,
    *,
    persisted: tuple[ExternalInputRecord, ...] = (),
    supplied: tuple[ExternalInputRecord, ...] = (),
) -> tuple[ExternalInputRecord, ...]:
    """Bind active external inputs strictly to active campaign digests and session IDs."""
    clean_persisted = merge_external_input_records(persisted, ())
    active_slots = _active_campaign_slots(state, spec)
    active_by_kind = {k: (frozenset({sha}), sess) for k, sha, sess in active_slots}
    active_keys = {(k, sha) for k, sha, _ in active_slots}

    for rec in clean_persisted:
        if rec.cost_status != "measured" or (rec.kind, rec.evidence_sha256) not in active_keys:
            continue
        shas, sess = active_by_kind[rec.kind]
        _verify_record_binding(
            rec, expected_shas=shas, expected_session=sess,
            missing_detail="", prefix="Persisted measured external cost",
        )
    for rec in supplied:
        shas, sess = active_by_kind.get(rec.kind, (frozenset(), None))
        _verify_record_binding(
            rec, expected_shas=shas, expected_session=sess,
            missing_detail=f"External cost record for {rec.kind} has no active campaign input",
        )

    merged = merge_external_input_records(clean_persisted, supplied)
    measured_by_key = {
        (rec.kind, rec.evidence_sha256): rec for rec in merged if rec.cost_status == "measured"
    }
    return tuple(
        measured_by_key[(k, sha)] if (k, sha) in measured_by_key
        else ExternalInputRecord(
            kind=k,
            supplied_by=sess or next(
                (r.supplied_by for r in merged if r.kind == k and r.evidence_sha256 == sha), None
            ),
            evidence_sha256=sha,
        )
        for k, sha, sess in active_slots
    )


def inactive_external_inputs(
    persisted: tuple[ExternalInputRecord, ...],
    active: tuple[ExternalInputRecord, ...],
) -> tuple[ExternalInputRecord, ...]:
    """Return persisted measured records that are not among the campaign's active inputs."""
    active_keys = {(r.kind, r.evidence_sha256) for r in active}
    return tuple(
        rec for rec in merge_external_input_records(persisted, ())
        if rec.cost_status == "measured" and (rec.kind, rec.evidence_sha256) not in active_keys
    )


def build_cli_external_input_records(
    campaign_dir: Path,
    spec: CampaignTargetSpec,
    *,
    final_audit_sha: str | None,
    final_audit_by: str | None,
    artifact_supplied_by: str | None,
) -> tuple[ExternalInputRecord, ...]:
    """Bind CLI --final-audit-by and --artifact-supplied-by flags to their artifact digests."""
    records: list[ExternalInputRecord] = []
    try:
        if final_audit_by is not None:
            if final_audit_sha is None:
                raise AttributionBindingError("--final-audit-by names no --final-audit-sha")
            records.append(
                ExternalInputRecord(
                    kind="final_audit", supplied_by=final_audit_by, evidence_sha256=final_audit_sha
                )
            )
        if artifact_supplied_by is not None:
            rel = spec.proof_file_rel or spec.exact_witness_file_rel
            if rel is None or not (campaign_dir / rel).is_file():
                raise AttributionBindingError(
                    f"--artifact-supplied-by names no supplied proof or witness file ({rel})"
                )
            records.append(
                ExternalInputRecord(
                    kind="proof_artifact",
                    supplied_by=artifact_supplied_by,
                    evidence_sha256=compute_sha256(campaign_dir / rel),
                )
            )
    except ValidationError as exc:
        raise AttributionBindingError(
            f"attribution does not validate ({exc.error_count()} error(s))"
        ) from exc
    return tuple(records)


def validate_launcher_external_costs(
    campaign_dir: Path,
    spec: CampaignTargetSpec,
    records: tuple[ExternalInputRecord, ...],
    *,
    readback: SemanticReadbackReceipt | None,
    state: CampaignState | None,
    final_audit_sha: str | None,
    final_audit_by: str | None,
    artifact_supplied_by: str | None,
    existing: tuple[ExternalInputRecord, ...],
) -> tuple[ExternalInputRecord, ...]:
    """Validate CLI-supplied external costs and attributions before any campaign mutation."""
    cli_records = build_cli_external_input_records(
        campaign_dir,
        spec,
        final_audit_sha=final_audit_sha,
        final_audit_by=final_audit_by,
        artifact_supplied_by=artifact_supplied_by,
    )
    active_rb = state.readback_receipt if state and state.readback_receipt else readback
    active_pa = state.prior_art_verified if state is not None else None
    rel = spec.proof_file_rel or spec.exact_witness_file_rel
    proof_shas: set[str] = set()
    if rel is not None and (campaign_dir / rel).is_file() and not (campaign_dir / rel).is_symlink():
        proof_shas.add(compute_sha256(campaign_dir / rel))
        if state is not None and state.sealed_artifact_sha256 is not None:
            proof_shas.add(state.sealed_artifact_sha256)
    audit_shas = frozenset(
        s for s in (final_audit_sha, state.final_audit_artifact_sha256 if state else None) if s
    )
    slots: dict[ExternalInputKind, tuple[frozenset[str], str | None, str]] = {
        "semantic_readback": (
            frozenset({active_rb.readback_sha256}) if active_rb else frozenset(),
            active_rb.reviewer_id if active_rb else None,
            "External cost for semantic_readback has no readback receipt",
        ),
        "prior_art_resolution": (
            frozenset({active_pa.raw_body_sha256}) if active_pa else frozenset(),
            active_pa.verified_by if active_pa else None,
            "External cost for prior_art_resolution has no verified prior-art receipt",
        ),
        "proof_artifact": (
            frozenset(proof_shas), artifact_supplied_by,
            f"External cost for proof_artifact names no supplied proof/witness ({rel})",
        ),
        "final_audit": (
            audit_shas, final_audit_by,
            "External cost for final_audit names no --final-audit-sha or audited artifact",
        ),
    }
    for rec in records:
        shas, expected_session, missing_detail = slots[rec.kind]
        _verify_record_binding(
            rec, expected_shas=shas, expected_session=expected_session,
            missing_detail=missing_detail,
        )
    combined = merge_external_input_records(cli_records, records)
    merge_external_input_records(existing, combined)
    return combined
