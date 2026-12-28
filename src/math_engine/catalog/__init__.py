"""Catalog models and verified ranked queue loading."""

from __future__ import annotations

from math_engine.catalog.models import (
    CatalogHarvestResult,
    CatalogId,
    CatalogRole,
    CatalogSpec,
    CatalogStatus,
    EligibilityDecision,
    EligibilityDisposition,
    MultiCatalogSnapshot,
    OpenProblemRecord,
    PriorArtCrossCheck,
    PublicProblemProjection,
    RankedCatalogQueue,
    RankedProblemEntry,
    ResultArchiveRef,
    RouteDecisionSource,
    SignalScore,
    SolverFamily,
    compute_queue_sha256,
    to_public_projection,
)
from math_engine.catalog.pipeline import (
    RankedQueueRefusalError,
    VerifiedRankedQueue,
    load_ranked_queue,
    write_ranked_queue,
)

__all__ = [
    "CatalogHarvestResult",
    "CatalogId",
    "CatalogRole",
    "CatalogSpec",
    "CatalogStatus",
    "EligibilityDecision",
    "EligibilityDisposition",
    "MultiCatalogSnapshot",
    "OpenProblemRecord",
    "PriorArtCrossCheck",
    "PublicProblemProjection",
    "RankedCatalogQueue",
    "RankedProblemEntry",
    "RankedQueueRefusalError",
    "ResultArchiveRef",
    "RouteDecisionSource",
    "SignalScore",
    "SolverFamily",
    "VerifiedRankedQueue",
    "compute_queue_sha256",
    "load_ranked_queue",
    "to_public_projection",
    "write_ranked_queue",
]
