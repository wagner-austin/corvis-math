"""Pure mathematical campaign brain: persistent GoalDAG, outer integrity reflexes, and Agenda."""

from __future__ import annotations

from math_engine.brain.agenda import (
    ActivityName,
    ActivityRelease,
    ActivitySpec,
    AgendaDecision,
    CampaignAgenda,
    ReleaseReason,
    default_activity_catalog,
)
from math_engine.brain.reflexes import ReflexResult, evaluate_global_reflexes
from math_engine.brain.state import (
    CampaignState,
    CampaignView,
    DualKernelReceipt,
    GoalDAG,
    GoalDagError,
    GoalNode,
    LeanStatusLevel,
    NodeKind,
    NodeStatus,
    ObligationEdge,
    ObligationKind,
    PriorArtResolutionReceipt,
    SecondKernelStatus,
    SemanticReadbackReceipt,
    canonical_statement_sha256,
    lock_closure_sha256,
)

__all__ = [
    "ActivityName",
    "ActivityRelease",
    "ActivitySpec",
    "AgendaDecision",
    "CampaignAgenda",
    "CampaignState",
    "CampaignView",
    "DualKernelReceipt",
    "GoalDAG",
    "GoalDagError",
    "GoalNode",
    "LeanStatusLevel",
    "NodeKind",
    "NodeStatus",
    "ObligationEdge",
    "ObligationKind",
    "PriorArtResolutionReceipt",
    "ReflexResult",
    "ReleaseReason",
    "SecondKernelStatus",
    "SemanticReadbackReceipt",
    "canonical_statement_sha256",
    "default_activity_catalog",
    "evaluate_global_reflexes",
    "lock_closure_sha256",
]
