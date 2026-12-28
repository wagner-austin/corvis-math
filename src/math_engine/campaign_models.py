"""Declarative campaign models, helpers, and default capability catalog for math_engine."""

from __future__ import annotations

import hashlib
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, Field, model_validator

from erdos_verifier.lock import compute_sha256, create_statement_lock
from erdos_verifier.models import StatementLock
from math_engine.adapters.lean_constant_audit import (
    CampaignForbiddenConstants,
    split_campaign_forbidden_constants,
)
from math_engine.catalog.models import RouteDecisionSource
from math_engine.exec_core.contracts import (
    STRICT_CONFIG,
)
from math_engine.scorecard_models import BOARD_TASK_ID_PATTERN


class CampaignTargetSpec(BaseModel):
    """Declarative per-problem configuration (adding a problem needs zero core engine edits)."""

    model_config = STRICT_CONFIG

    slug: str = Field(min_length=1)
    problem_id: str = Field(min_length=1)
    variant: str = Field(min_length=1, default="main")
    statement_summary: str = Field(min_length=1)
    infinite_domain: bool = True
    calibration_mode: bool = False
    canonical_writer_host: str = Field(min_length=1)
    canonical_module: str = Field(min_length=1)
    canonical_prop: str = Field(min_length=1)
    statement_relative_paths: tuple[str, ...] = Field(min_length=1)
    primary_source_url: str = Field(min_length=1)
    primary_source_locator: str = Field(min_length=1)
    prior_art_query: str = Field(min_length=1)
    required_mathlib_modules: tuple[str, ...] = ()
    proof_file_rel: str | None = None
    proof_module: str | None = None
    proof_declaration: str | None = None
    exact_witness_file_rel: str | None = None
    exact_witness_verifier_cmd: tuple[str, ...] = ()
    solver_id: str | None = Field(default=None, min_length=1)
    solver_payload_rel: str | None = Field(default=None, min_length=1)
    board_task_id: str | None = Field(default=None, pattern=BOARD_TASK_ID_PATTERN)
    proposer_id: str | None = Field(default=None, min_length=1, exclude_if=lambda v: v is None)
    proposer_max_rounds: int | None = Field(
        default=None, ge=1, le=20, exclude_if=lambda v: v is None
    )
    retrieval_max_premises: int | None = Field(
        default=None, ge=1, le=64, exclude_if=lambda v: v is None
    )
    retrieval_excluded_premises: tuple[str, ...] | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    retrieval_extra_imports: tuple[str, ...] | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    lemma_sketch_file_rel: str | None = Field(
        default=None, min_length=1, exclude_if=lambda v: v is None
    )
    model_provider_id: Literal["claude_cli", "openai_compat", "agy"] | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    model_id: str | None = Field(
        default=None, min_length=1, exclude_if=lambda v: v is None
    )
    model_max_tokens_per_run: int | None = Field(
        default=None, ge=1, le=40_000, exclude_if=lambda v: v is None
    )
    model_per_lemma_timeout_seconds: float | None = Field(
        default=None, gt=0.0, le=300.0, exclude_if=lambda v: v is None
    )
    model_per_lemma_max_iterations: int | None = Field(
        default=None,
        ge=1,
        le=20,
        exclude_if=lambda v: v is None,
    )

    @model_validator(mode="after")
    def _validate_solver_adapter_fields(self) -> CampaignTargetSpec:
        if (self.solver_id is None) != (self.solver_payload_rel is None):
            raise ValueError(
                "solver_id and solver_payload_rel must either both be set or both None"
            )
        if self.solver_payload_rel is not None and self.exact_witness_file_rel is not None:
            raise ValueError(
                "CampaignTargetSpec cannot combine solver_id with exact_witness_file_rel"
            )
        if self.proposer_id is not None:
            spec_forbidden_constants(self, require_non_empty=True)
        return self


def spec_split_forbidden_constants(
    spec: CampaignTargetSpec,
    *,
    require_non_empty: bool = False,
) -> CampaignForbiddenConstants:
    """Derive target declarations and excluded premises separately for `spec`."""
    return split_campaign_forbidden_constants(
        problem_id=spec.problem_id,
        excluded_premises=spec.retrieval_excluded_premises,
        variant=spec.variant,
        primary_source_url=spec.primary_source_url,
        primary_source_locator=spec.primary_source_locator,
        canonical_prop=spec.canonical_prop,
        require_non_empty=require_non_empty,
    )


def spec_forbidden_constants(
    spec: CampaignTargetSpec,
    *,
    require_non_empty: bool = False,
) -> tuple[str, ...]:
    """Derive target + excluded forbidden Lean constants for `spec` through the single owner."""
    return spec_split_forbidden_constants(
        spec, require_non_empty=require_non_empty
    ).all_constants


class CampaignRunSummary(BaseModel):
    """Auditable summary produced by executing one declarative CampaignTargetSpec."""

    model_config = STRICT_CONFIG

    slug: str = Field(min_length=1)
    final_mode: str = Field(min_length=1)
    final_activity: str | None
    final_stop_code: str | None
    statement_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    lock_closure_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    prior_art_hits: int = Field(ge=0)
    prior_art_gaps: int = Field(ge=0)
    mathlib_all_present: bool
    lean_report_passed: bool | None = None
    witness_verified: bool | None = None
    sealed_artifact_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    route_policy_id: str | None = Field(default=None, exclude_if=lambda v: v is None)
    route_policy_sha256: str | None = Field(
        default=None, pattern=r"^[0-9a-f]{64}$", exclude_if=lambda v: v is None
    )
    route_arm_id: str | None = Field(default=None, exclude_if=lambda v: v is None)
    route_source: RouteDecisionSource | None = Field(default=None, exclude_if=lambda v: v is None)
    route_template_id: str | None = Field(default=None, exclude_if=lambda v: v is None)
    upper_bound_template_id: str | None = Field(default=None, exclude_if=lambda v: v is None)
    revision: int = Field(ge=0)




def measure_dir_bytes(path: Path) -> int:
    """Return total on-disk bytes across all regular files under `path`."""
    return sum(p.stat().st_size for p in path.rglob("*") if p.is_file())


def build_initial_lock(
    spec: CampaignTargetSpec,
    campaign_dir: Path,
    lean_base_dir: Path,
) -> StatementLock:
    """Create and persist the canonical StatementLock for a new campaign."""
    toolchain = (lean_base_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    manifest_sha = compute_sha256(lean_base_dir / "lake-manifest.json")
    lock = create_statement_lock(
        root_dir=campaign_dir,
        problem_id=spec.problem_id,
        variant=spec.variant,
        canonical_module=spec.canonical_module,
        canonical_prop=spec.canonical_prop,
        lean_toolchain=toolchain,
        lake_manifest_sha256=manifest_sha,
        relative_paths=spec.statement_relative_paths,
        primary_source_url=spec.primary_source_url,
        primary_source_locator=spec.primary_source_locator,
    )
    (campaign_dir / "lock.json").write_text(lock.model_dump_json(indent=2) + "\n", encoding="utf-8")
    return lock


def compute_spec_sha256(spec: CampaignTargetSpec) -> str:
    """Compute a deterministic SHA-256 over the canonical serialized CampaignTargetSpec."""
    return hashlib.sha256(spec.model_dump_json().encode("utf-8")).hexdigest()
