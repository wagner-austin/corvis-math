from __future__ import annotations

from enum import StrEnum

from pydantic import BaseModel, Field

from math_engine.exec_core.contracts import STRICT_CONFIG


class VenueStatus(StrEnum):
    OK = "OK"
    RATE_LIMITED = "RATE_LIMITED"
    UNAVAILABLE = "UNAVAILABLE"
    SCHEMA_DRIFT = "SCHEMA_DRIFT"
    TRUNCATED = "TRUNCATED"


class PriorArtClassification(StrEnum):
    EXACT_RESOLUTION = "EXACT_RESOLUTION"
    STRONGER_THEOREM_CHECKED = "STRONGER_THEOREM_CHECKED"
    CONDITIONAL_REDUCTION = "CONDITIONAL_REDUCTION"
    WEAKER_OR_PARTIAL = "WEAKER_OR_PARTIAL"
    UNRELATED_COLLISION = "UNRELATED_COLLISION"
    RETRACTED_OR_CORRECTED = "RETRACTED_OR_CORRECTED"
    UNCLASSIFIED = "UNCLASSIFIED"


class RateLimitPolicy(BaseModel):
    model_config = STRICT_CONFIG

    retry_after_header: str = "Retry-After"
    remaining_header: str | None = None
    reset_header: str | None = None
    base_backoff_seconds: float = Field(gt=0.0, default=1.0)
    min_spacing_seconds: float = Field(ge=0.0, default=0.0)
    max_retries: int = Field(ge=0, default=2)
    max_retry_after_seconds: float = Field(ge=0.0, default=0.0)
    notes: str = Field(min_length=1)


class ExternalClaimStatus(StrEnum):
    UNKNOWN = "unknown"
    CLAIMED_PENDING_CHECK = "claimed_pending_check"
    REJECTED_EXTERNALLY = "rejected_externally"


class CandidatePriorArtHit(BaseModel):
    model_config = STRICT_CONFIG

    venue_id: str = Field(min_length=1)
    record_id: str = Field(min_length=1)
    title: str = Field(min_length=1)
    url: str = Field(min_length=1)
    published_date: str | None = None
    metadata_date: str | None = None
    raw_body_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    classification: PriorArtClassification = PriorArtClassification.UNCLASSIFIED
    conditional_or_retracted_note: str | None = None
    implication_checked: bool = False
    external_claim_status: ExternalClaimStatus = ExternalClaimStatus.UNKNOWN
    target_aliases: tuple[str, ...] = ()
    semantic_aliases: tuple[str, ...] = ()
    match_ambiguous: bool = False
    source_theorem: str | None = None
    review_text: str | None = None
    doi: str | None = Field(default=None, exclude_if=lambda v: v is None)
    abstract: str | None = Field(default=None, exclude_if=lambda v: v is None)


class CoverageGap(BaseModel):
    model_config = STRICT_CONFIG

    venue_id: str = Field(min_length=1)
    url: str = Field(min_length=1)
    status: VenueStatus
    http_status: int | None = None
    retry_after: str | None = None
    next_cursor: str | None = None
    raw_body_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    detail: str = Field(min_length=1)


class PriorArtSweepReceipt(BaseModel):
    model_config = STRICT_CONFIG

    target_slug: str = Field(min_length=1)
    query: str = Field(min_length=1)
    swept_utc: str = Field(min_length=1)
    venues_queried: tuple[str, ...]
    hits: tuple[CandidatePriorArtHit, ...]
    coverage_gaps: tuple[CoverageGap, ...]
    truncated_venues: tuple[str, ...]
    raw_body_hashes: dict[str, str]
