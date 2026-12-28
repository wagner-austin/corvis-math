"""Durable campaign metadata: pinned spec digest, board task binding, and outside attributions.

`campaign_metadata.json` is written only through `write_campaign_metadata`. Legacy retained
campaigns that predated spec pinning carry a `SpecPinBindingRecord` whose `evidence_sha256`
records the persisted state, lock, and receipts verified when their spec digest was pinned.
"""

from __future__ import annotations

from pathlib import Path

from pydantic import BaseModel, Field, ValidationError

from erdos_verifier.models import StatementLock
from math_engine.brain.state import CampaignState, SemanticReadbackReceipt
from math_engine.campaign_models import CampaignTargetSpec, compute_spec_sha256
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.external_costs import (
    AttributionBindingError,
    load_external_cost_report,
    merge_external_input_records,
    validate_launcher_external_costs,
    verify_external_cost_report_binding,
)
from math_engine.scorecard_models import (
    BOARD_TASK_ID_PATTERN,
    ExternalInputRecord,
    TelemetryFormatError,
)


class CampaignMetadataFormatError(ValueError):
    """Raised when `campaign_metadata.json` is unreadable or fails strict schema validation."""


class SpecPinBindingRecord(BaseModel):
    """Provenance of a spec digest bound after its campaign ran, rather than at initialization."""

    model_config = STRICT_CONFIG

    migrated_by_head_sha: str = Field(pattern=r"^[0-9a-f]{40}$")
    state_revision: int = Field(ge=0)
    journal_entries: int = Field(ge=0)
    evidence_sha256: dict[str, str] = Field(min_length=1)


class CampaignTelemetryMetadata(BaseModel):
    """Persisted binding metadata for one campaign directory."""

    model_config = STRICT_CONFIG

    schema_version: int = Field(default=1, ge=1)
    slug: str = Field(min_length=1)
    board_task_id: str | None = Field(default=None, pattern=BOARD_TASK_ID_PATTERN)
    spec_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    spec_pin_migration: SpecPinBindingRecord | None = None
    external_inputs: tuple[ExternalInputRecord, ...] = Field(
        default=(), exclude_if=lambda v: not v
    )


def metadata_path(campaign_dir: Path) -> Path:
    """Return the canonical path for a campaign's telemetry metadata file."""
    return campaign_dir / "campaign_metadata.json"


def load_campaign_metadata(campaign_dir: Path) -> CampaignTelemetryMetadata | None:
    """Load `campaign_metadata.json` if present; raise `CampaignMetadataFormatError` if corrupt."""
    path = metadata_path(campaign_dir)
    if not path.is_file():
        return None
    try:
        return CampaignTelemetryMetadata.model_validate_json(path.read_bytes())
    except ValidationError as exc:
        raise CampaignMetadataFormatError(
            f"Malformed campaign_metadata.json at {path} ({exc.error_count()} error(s))"
        ) from exc


def write_campaign_metadata(campaign_dir: Path, meta: CampaignTelemetryMetadata) -> None:
    """Write validated `campaign_metadata.json` (single metadata writer)."""
    path = metadata_path(campaign_dir)
    path.write_text(meta.model_dump_json(indent=2) + "\n", encoding="utf-8")


def spec_identity_drift(spec: CampaignTargetSpec, lock: StatementLock) -> str | None:
    """Describe how a live spec's locked identity differs from the persisted lock, if it does."""
    sorted_spec_paths = tuple(sorted(spec.statement_relative_paths))
    if (
        spec.problem_id != lock.problem_id
        or spec.variant != lock.variant
        or spec.canonical_module != lock.canonical_module
        or spec.canonical_prop != lock.canonical_prop
        or len(sorted_spec_paths) != len(set(sorted_spec_paths))
        or sorted_spec_paths != tuple(e.path for e in lock.statement_files)
        or spec.primary_source_url != lock.primary_source_url
        or spec.primary_source_locator != lock.primary_source_locator
    ):
        return (
            "Pinned campaign specification drifted from persisted StatementLock: "
            f"problem_id={spec.problem_id!r} vs {lock.problem_id!r}, "
            f"primary_source_url={spec.primary_source_url!r} vs {lock.primary_source_url!r}"
        )
    return None


def spec_digest_drift(pinned_sha256: str, spec: CampaignTargetSpec) -> str | None:
    """Describe a live spec whose digest differs from the pinned one, if it does."""
    live_sha = compute_spec_sha256(spec)
    if pinned_sha256 != live_sha:
        return (
            "Pinned campaign spec.json digest drift detected: "
            f"expected {pinned_sha256}, observed {live_sha}"
        )
    return None


def resolve_pinned_spec_sha256(
    spec: CampaignTargetSpec, meta: CampaignTelemetryMetadata | None
) -> str:
    """Return the pinned spec_sha256 when metadata pins one, else compute from the live spec."""
    if meta is not None and meta.spec_sha256 is not None:
        return meta.spec_sha256
    return compute_spec_sha256(spec)


def preflight_host_external_costs(
    campaign_dir: Path,
    cost_path: Path,
    *,
    repo_root: Path,
    final_audit_sha: str | None = None,
    final_audit_by: str | None = None,
    artifact_supplied_by: str | None = None,
) -> str | None:
    """Preflight validation of --external-costs before seeding or any model call."""
    try:
        if cost_path.is_symlink() or not cost_path.resolve().is_relative_to(repo_root.resolve()):
            raise TelemetryFormatError(
                f"External cost file must be a regular repo file: {cost_path}"
            )
        report = load_external_cost_report(cost_path)
        try:
            spec = CampaignTargetSpec.model_validate_json((campaign_dir / "spec.json").read_bytes())
            meta = load_campaign_metadata(campaign_dir)
            rb_p, st_p = campaign_dir / "readback_receipt.json", campaign_dir / "state.json"
            readback = (
                SemanticReadbackReceipt.model_validate_json(rb_p.read_bytes())
                if rb_p.is_file() else None
            )
            state = CampaignState.model_validate_json(st_p.read_bytes()) if st_p.is_file() else None
        except (OSError, ValidationError, CampaignMetadataFormatError) as exc:
            raise TelemetryFormatError(
                f"Cannot validate external costs against campaign: {exc}"
            ) from exc
        pinned_sha = resolve_pinned_spec_sha256(spec, meta)
        records = verify_external_cost_report_binding(
            report, campaign_slug=spec.slug, pinned_spec_sha256=pinned_sha
        )
        validate_launcher_external_costs(
            campaign_dir, spec, records, readback=readback, state=state,
            final_audit_sha=final_audit_sha, final_audit_by=final_audit_by,
            artifact_supplied_by=artifact_supplied_by,
            existing=meta.external_inputs if meta is not None else (),
        )
    except (TelemetryFormatError, AttributionBindingError) as exc:
        return " ".join(str(exc).split())
    return None


def record_external_inputs(
    campaign_dir: Path, records: tuple[ExternalInputRecord, ...]
) -> None:
    """Durably attribute outside inputs; upgrades/completes measured costs, keeps base untracked."""
    meta = load_campaign_metadata(campaign_dir)
    if meta is None or meta.spec_sha256 is None:
        raise CampaignMetadataFormatError(
            f"{metadata_path(campaign_dir)} holds no pinned spec, so it takes no attributions"
        )
    try:
        updated = merge_external_input_records(meta.external_inputs, records)
    except TelemetryFormatError as exc:
        raise CampaignMetadataFormatError(str(exc)) from exc
    if updated != meta.external_inputs:
        write_campaign_metadata(
            campaign_dir,
            meta.model_copy(update={"external_inputs": updated}),
        )
