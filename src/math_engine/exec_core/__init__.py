"""Pure deterministic HFSM execution core (zero network, Docker, or filesystem I/O)."""

from __future__ import annotations

from math_engine.exec_core.contracts import (
    QUARANTINE_STOP_CODES,
    STRICT_CONFIG,
    SUSPENSION_STOP_CODES,
    TERMINAL_STOP_CODES,
    BudgetLedger,
    Capability,
    Catalog,
    CycleConfig,
    Intent,
    Mode,
    Phase,
    Proposal,
    ProposedStep,
    Receipt,
    ReceiptStatus,
    SequenceLimits,
    SideEffectClass,
    StepStop,
    StopCode,
)
from math_engine.exec_core.coordinator import Coordinator, CoordinatorError
from math_engine.exec_core.cycles import MacroStateCycle, RepeatedCycle
from math_engine.exec_core.recovery import AnsweredGuard, RecoveryDecision, evaluate_recovery

__all__ = [
    "QUARANTINE_STOP_CODES",
    "STRICT_CONFIG",
    "SUSPENSION_STOP_CODES",
    "TERMINAL_STOP_CODES",
    "AnsweredGuard",
    "BudgetLedger",
    "Capability",
    "Catalog",
    "Coordinator",
    "CoordinatorError",
    "CycleConfig",
    "Intent",
    "MacroStateCycle",
    "Mode",
    "Phase",
    "Proposal",
    "ProposedStep",
    "Receipt",
    "ReceiptStatus",
    "RecoveryDecision",
    "RepeatedCycle",
    "SequenceLimits",
    "SideEffectClass",
    "StepStop",
    "StopCode",
    "evaluate_recovery",
]
