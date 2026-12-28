"""Strict Pydantic v2 models for multi-catalog open-problem harvesting and solvability ranking."""

from __future__ import annotations

import hashlib
from collections.abc import Sequence
from enum import StrEnum
from typing import Literal

from pydantic import BaseModel, Field, JsonValue, TypeAdapter, model_validator
from pydantic_core import to_json

from math_engine.adapters.venue_registry import (
    CandidatePriorArtHit,
    CoverageGap,
    PriorArtClassification,
    RateLimitPolicy,
    VenueStatus,
)
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.telemetry import RunTraceSummary


class CatalogId(StrEnum):
    """Registered open-problem and negative-prior-art catalog identifiers."""

    ERDOS_PROBLEMS = "erdos_problems"
    FORMAL_CONJECTURES = "formal_conjectures"
    CONJECTURES_IO = "conjectures_io"
    PALOMAR = "palomar"
    OPEN_PROBLEM_GARDEN = "open_problem_garden"
    EQUATIONAL_THEORIES = "equational_theories"
    ARXIV_CONJECTURES = "arxiv_conjectures"


class CatalogRole(StrEnum):
    """Functional role of a catalog plugin in open-problem discovery."""

    OPEN_CATALOG = "open_catalog"
    RESULT_ARCHIVE = "result_archive"
    HYBRID = "hybrid"


class CatalogStatus(StrEnum):
    """Source-reported catalog status (never certifies mathematical openness or novelty)."""

    SOURCE_OPEN = "source_open"
    SOURCE_PARTIAL_CLAIM = "source_partial_claim"
    SOURCE_CLAIMED = "source_claimed"
    SOURCE_RESOLVED = "source_resolved"
    SOURCE_DISPROVED = "source_disproved"
    SOURCE_CLAIM_RETRACTED = "source_claim_retracted"
    SOURCE_FORMALIZATION_DEFECT = "source_formalization_defect"
    SOURCE_UNKNOWN = "source_unknown"


class EligibilityDisposition(StrEnum):
    """Reversible screening disposition separating source claims from verified resolutions."""

    ELIGIBLE_CANDIDATE = "eligible_candidate"
    EXCLUDED_SOURCE_RESOLVED = "excluded_source_resolved"
    EXCLUDED_SOURCE_DISPROVED = "excluded_source_disproved"
    EXCLUDED_CLAIMED_PENDING_CHECK = "excluded_claimed_pending_check"
    EXCLUDED_PARTIAL_CLAIM = "excluded_partial_claim"
    EXCLUDED_FORMALIZATION_DEFECT = "excluded_formalization_defect"
    EXCLUDED_HYGIENE_POLICY = "excluded_hygiene_policy"
    EXCLUDED_SOURCE_UNKNOWN = "excluded_source_unknown"


class SolverFamily(StrEnum):
    """Typed automated solver families scored by the deterministic solvability ranker."""

    FINITE_COUNTEREXAMPLE = "finite_counterexample"
    SAT_DRAT_SYMMETRY = "sat_drat_symmetry"
    EXACT_RATIONAL_LP_CERT = "exact_rational_lp_cert"
    SYMBOLIC_DET_ELIMINATION = "symbolic_det_elimination"
    MATHLIB_LEAN_PROXIMITY = "mathlib_lean_proximity"
    EQUATIONAL_ATP_EPR = "equational_atp_epr"


class CatalogSpec(BaseModel):
    """Declarative metadata and rate-limit policy for one built-in catalog plugin."""

    model_config = STRICT_CONFIG

    catalog_id: CatalogId
    role: CatalogRole
    seed_urls: tuple[str, ...] = Field(min_length=1)
    rate_limit: RateLimitPolicy
    description: str = Field(min_length=1)


class OpenProblemRecord(BaseModel):
    """Normalized source record keeping source claims, aliases, and verification strictly apart."""

    model_config = STRICT_CONFIG

    problem_key: str = Field(min_length=1)
    catalog_id: CatalogId
    source_id: str = Field(min_length=1)
    statement_part_id: str | None = None
    statement_aliases: tuple[str, ...] = ()
    title: str = Field(min_length=1)
    statement_summary: str = Field(min_length=1)
    source_url: str = Field(min_length=1)
    catalog_status: CatalogStatus
    claimed_resolution: bool = False
    independently_checked_resolution: bool = False
    requires_semantic_readback: bool = True
    domain_tags: tuple[str, ...] = ()
    formalization_available: bool = False
    lean_source_url: str | None = None
    lean_declaration: str | None = None
    prize: str | None = None
    oeis_ids: tuple[str, ...] = ()
    arxiv_version: str | None = None
    statement_locator: str | None = None
    hypotheses_excerpt: str | None = None
    latex_span: str | None = None
    env_label: str | None = None
    formalization_fidelity_warning: str | None = None
    raw_body_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    harvested_utc: str = Field(min_length=1)
    status_evidence: str = Field(min_length=1)


class ResultArchiveRef(BaseModel):
    """Registered solution or claim record from a result archive such as Palomar."""

    model_config = STRICT_CONFIG

    source_catalog: CatalogId
    record_id: str = Field(min_length=1)
    title: str = Field(min_length=1)
    source_url: str = Field(min_length=1)
    theorem_names: tuple[str, ...] = ()
    matched_aliases: tuple[str, ...] = ()
    catalog_status: CatalogStatus
    classification: PriorArtClassification
    raw_body_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")


class CatalogHarvestResult(BaseModel):
    """Immutable outcome of harvesting one catalog plugin with explicit coverage gaps."""

    model_config = STRICT_CONFIG

    catalog_id: CatalogId
    status: VenueStatus
    records: tuple[OpenProblemRecord, ...] = ()
    result_archive_refs: tuple[ResultArchiveRef, ...] = ()
    coverage_gaps: tuple[CoverageGap, ...] = ()
    raw_body_hashes: dict[str, str] = Field(default_factory=dict)
    total_parsed: int = Field(ge=0)
    harvested_utc: str = Field(min_length=1)


class MultiCatalogSnapshot(BaseModel):
    """Aggregated raw harvest across registered built-in catalog plugins."""

    model_config = STRICT_CONFIG

    schema_version: int = Field(default=1, ge=1)
    harvested_utc: str = Field(min_length=1)
    catalogs_queried: tuple[CatalogId, ...] = Field(min_length=1)
    results: tuple[CatalogHarvestResult, ...] = Field(min_length=1)
    total_records: int = Field(ge=0)
    coverage_gaps: tuple[CoverageGap, ...] = ()
    raw_body_hashes: dict[str, str] = Field(default_factory=dict)
    trace: RunTraceSummary | None = None


class PriorArtCrossCheck(BaseModel):
    """Supplemental prior-art observation (missing/429/truncated stays UNKNOWN, never novel)."""

    model_config = STRICT_CONFIG

    problem_key: str = Field(min_length=1)
    external_claims: tuple[CandidatePriorArtHit, ...] = ()
    checked_sources: tuple[str, ...] = ()
    observed_status: CatalogStatus | None = None
    prior_art_classification: PriorArtClassification = PriorArtClassification.UNCLASSIFIED
    coverage_status: VenueStatus = VenueStatus.OK
    fidelity_warning: str | None = None
    evidence_notes: tuple[str, ...] = ()
    coverage_gaps: tuple[CoverageGap, ...] = ()
    raw_body_hashes: dict[str, str] = Field(default_factory=dict)


class EligibilityDecision(BaseModel):
    """Reversible screening verdict binding each record to retained evidence and coverage gaps."""

    model_config = STRICT_CONFIG

    problem_key: str = Field(min_length=1)
    external_claims: tuple[CandidatePriorArtHit, ...] = ()
    catalog_id: CatalogId
    catalog_status: CatalogStatus
    claimed_resolution: bool
    independently_checked_resolution: bool
    disposition: EligibilityDisposition
    eligible_for_ranking: bool
    prior_art_classification: PriorArtClassification
    prior_art_coverage_status: VenueStatus
    reason: str = Field(min_length=1)
    evidence_snapshot_hashes: tuple[str, ...] = ()
    cross_check_sources: tuple[str, ...] = ()
    formalization_fidelity_warning: str | None = None


class SignalScore(BaseModel):
    """Auditable per-solver-family tractability score for one candidate problem."""

    model_config = STRICT_CONFIG

    family: SolverFamily
    score: float = Field(ge=0.0, le=1.0)
    weight: float = Field(gt=0.0)
    weighted_score: float = Field(ge=0.0)
    matched_features: tuple[str, ...] = ()
    rationale: str = Field(min_length=1)


class PublicProblemProjection(BaseModel):
    """Allowlisted clean-room public export fields (never mutates upstream attribution)."""

    model_config = STRICT_CONFIG

    problem_key: str = Field(min_length=1)
    catalog_id: CatalogId
    source_id: str = Field(min_length=1)
    statement_part_id: str | None = None
    statement_aliases: tuple[str, ...] = ()
    title: str = Field(min_length=1)
    statement_summary: str = Field(min_length=1)
    source_url: str = Field(min_length=1)
    catalog_status: CatalogStatus
    claimed_resolution: bool
    independently_checked_resolution: bool
    requires_semantic_readback: bool
    domain_tags: tuple[str, ...] = ()
    formalization_available: bool
    lean_source_url: str | None = None
    lean_declaration: str | None = None
    prize: str | None = None
    oeis_ids: tuple[str, ...] = ()
    arxiv_version: str | None = None
    statement_locator: str | None = None
    env_label: str | None = None
    formalization_fidelity_warning: str | None = None
    raw_body_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")


class RankedProblemEntry(BaseModel):
    """Single ranked open-problem candidate with decomposed solver-family scores."""

    model_config = STRICT_CONFIG

    rank: int = Field(ge=1)
    problem: PublicProblemProjection
    eligibility: EligibilityDecision
    total_score: float = Field(ge=0.0)
    recommended_primary_family: SolverFamily
    route_template_id: str | None = None
    fallback_families: tuple[SolverFamily, ...] = ()
    empirical_mode: Literal["counterexample_first", "balanced", "proof_first"] = "balanced"
    signals: tuple[SignalScore, ...] = Field(min_length=1)

    @model_validator(mode="after")
    def _validate_signal_families_unique(self) -> RankedProblemEntry:
        families = [s.family for s in self.signals]
        if len(families) != len(set(families)):
            raise ValueError("Duplicate SolverFamily entries in RankedProblemEntry.signals")
        return self


class RankedCatalogQueue(BaseModel):
    """Verified deterministic clean-room public queue consumed by Phase 3B batch screening."""

    model_config = STRICT_CONFIG

    schema_version: int = Field(default=1, ge=1)
    generated_utc: str = Field(min_length=1)
    catalogs_queried: tuple[CatalogId, ...] = Field(min_length=1)
    total_harvested: int = Field(ge=0)
    total_eligible_candidates: int = Field(ge=0)
    total_excluded: int = Field(ge=0)
    excluded_by_disposition: dict[str, int] = Field(default_factory=dict)
    coverage_gaps: tuple[CoverageGap, ...] = ()
    raw_body_hashes: dict[str, str] = Field(default_factory=dict)
    entries: tuple[RankedProblemEntry, ...] = ()
    queue_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    calibration_profile_id: str | None = None
    calibration_profile_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    route_policy_id: str | None = None
    route_policy_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    route_policy_mode: str | None = None
    trace: RunTraceSummary | None = None


RouteDecisionSource = Literal[
    "learned",
    "unlearned_family_baseline",
    "shadow",
    "explored",
    "training_probe",
]

_JSON_VALUE: TypeAdapter[JsonValue] = TypeAdapter(JsonValue)


def to_public_projection(record: OpenProblemRecord) -> PublicProblemProjection:
    """Project an internal OpenProblemRecord to its allowlisted clean-room public export fields."""
    return PublicProblemProjection(
        problem_key=record.problem_key,
        catalog_id=record.catalog_id,
        source_id=record.source_id,
        statement_part_id=record.statement_part_id,
        statement_aliases=record.statement_aliases,
        title=record.title,
        statement_summary=record.statement_summary,
        source_url=record.source_url,
        catalog_status=record.catalog_status,
        claimed_resolution=record.claimed_resolution,
        independently_checked_resolution=record.independently_checked_resolution,
        requires_semantic_readback=record.requires_semantic_readback,
        domain_tags=record.domain_tags,
        formalization_available=record.formalization_available,
        lean_source_url=record.lean_source_url,
        lean_declaration=record.lean_declaration,
        prize=record.prize,
        oeis_ids=record.oeis_ids,
        arxiv_version=record.arxiv_version,
        statement_locator=record.statement_locator,
        env_label=record.env_label,
        formalization_fidelity_warning=record.formalization_fidelity_warning,
        raw_body_sha256=record.raw_body_sha256,
    )


def compute_persisted_queue_sha256(entries: Sequence[JsonValue]) -> str:
    """Hash ordered entries exactly as persisted: compact JSON per entry, newline-terminated."""
    digest = hashlib.sha256()
    for entry in entries:
        digest.update(to_json(entry) + b"\n")
    return digest.hexdigest()


def compute_queue_sha256(entries: tuple[RankedProblemEntry, ...]) -> str:
    """Compute the queue identity of entries as they will be persisted."""
    return compute_persisted_queue_sha256(
        [_JSON_VALUE.validate_python(entry.model_dump(mode="json")) for entry in entries]
    )
