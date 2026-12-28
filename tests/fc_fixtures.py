"""Behavioral tests for Phase 4B multi-catalog Problem-to-Solver Auto-Encoders & FC locks."""

from __future__ import annotations

from math_engine.adapters.venue_registry import PriorArtClassification, VenueStatus
from math_engine.catalog.models import (
    CatalogId,
    CatalogStatus,
    EligibilityDecision,
    EligibilityDisposition,
    PublicProblemProjection,
    RankedProblemEntry,
    SignalScore,
    SolverFamily,
)


def _proj(
    key: str,
    *,
    catalog_id: CatalogId = CatalogId.EQUATIONAL_THEORIES,
    source_id: str = "S1",
    summary: str = "Prose conjecture without finite encoding.",
    raw_sha: str | None = None,
    tags: tuple[str, ...] = (),
    lean_url: str | None = None,
    lean_decl: str | None = None,
    locator: str | None = None,
) -> PublicProblemProjection:
    return PublicProblemProjection(
        problem_key=key,
        catalog_id=catalog_id,
        source_id=source_id,
        title=f"Title {key}",
        statement_summary=summary,
        source_url=f"https://example.test/{source_id}",
        catalog_status=CatalogStatus.SOURCE_OPEN,
        claimed_resolution=False,
        independently_checked_resolution=False,
        requires_semantic_readback=True,
        domain_tags=tags,
        formalization_available=lean_decl is not None,
        lean_source_url=lean_url,
        lean_declaration=lean_decl,
        statement_locator=locator,
        raw_body_sha256=raw_sha if raw_sha is not None else "a" * 64,
    )


def _ranked_entry(rank: int, problem: PublicProblemProjection) -> RankedProblemEntry:
    return RankedProblemEntry(
        rank=rank,
        problem=problem,
        eligibility=EligibilityDecision(
            problem_key=problem.problem_key,
            catalog_id=problem.catalog_id,
            catalog_status=problem.catalog_status,
            claimed_resolution=False,
            independently_checked_resolution=False,
            disposition=EligibilityDisposition.ELIGIBLE_CANDIDATE,
            eligible_for_ranking=True,
            prior_art_classification=PriorArtClassification.UNCLASSIFIED,
            prior_art_coverage_status=VenueStatus.OK,
            reason="source_open",
        ),
        total_score=1.0,
        recommended_primary_family=SolverFamily.EQUATIONAL_ATP_EPR,
        signals=(
            SignalScore(
                family=SolverFamily.EQUATIONAL_ATP_EPR,
                score=1.0,
                weight=1.0,
                weighted_score=1.0,
                rationale="test",
            ),
        ),
    )
