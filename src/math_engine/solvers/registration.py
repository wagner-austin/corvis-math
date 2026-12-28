"""One solver registration: an untrusted producer declared together with its trusted replay.

A `SolverRegistration` is the only way into a `SolverRegistry`, so dispatch, the public solver
catalog and consumer receipt replay all read the same entry. The replay is separate code from
the producer: a producer never verifies its own output. Bounded replay subprocesses resolve a
check by mode name through the canonical declaration, so only declared checks ever run there.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import ClassVar, Literal, Protocol

from pydantic import BaseModel

from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverInput,
    SolverResult,
    SolverSpec,
)

ReplayStatus = Literal["verified", "rejected", "timeout", "resource_limit", "error"]


@dataclass(frozen=True)
class ReceiptReplayOutcome:
    """Typed outcome of consumer receipt replay, carrying failure telemetry cleanly."""

    status: ReplayStatus
    detail: str
    failure_metadata: Mapping[str, str] = field(default_factory=dict)

    @classmethod
    def verified_ok(cls, detail: str) -> ReceiptReplayOutcome:
        """Construct a verified replay outcome."""
        return cls(status="verified", detail=detail)

    @classmethod
    def rejected(
        cls, detail: str, *, failure_metadata: Mapping[str, str] | None = None
    ) -> ReceiptReplayOutcome:
        """Construct a mathematical or integrity rejection outcome."""
        return cls(
            status="rejected",
            detail=detail,
            failure_metadata=dict(failure_metadata) if failure_metadata else {},
        )

    @classmethod
    def timeout(
        cls, detail: str, *, failure_metadata: Mapping[str, str] | None = None
    ) -> ReceiptReplayOutcome:
        """Construct a wall-time budget timeout outcome."""
        return cls(
            status="timeout",
            detail=detail,
            failure_metadata=dict(failure_metadata) if failure_metadata else {},
        )

    @classmethod
    def resource_limit(
        cls, detail: str, *, failure_metadata: Mapping[str, str] | None = None
    ) -> ReceiptReplayOutcome:
        """Construct a resource-limit outcome (SIGKILL, RSS cap, OOM, or output cap)."""
        return cls(
            status="resource_limit",
            detail=detail,
            failure_metadata=dict(failure_metadata) if failure_metadata else {},
        )

    @classmethod
    def error(
        cls, detail: str, *, failure_metadata: Mapping[str, str] | None = None
    ) -> ReceiptReplayOutcome:
        """Construct a tool-crash or infrastructure error outcome (not a proof rejection)."""
        return cls(
            status="error",
            detail=detail,
            failure_metadata=dict(failure_metadata) if failure_metadata else {},
        )

    @property
    def verified(self) -> bool:
        """True iff replay verified the receipt."""
        return self.status == "verified"

    @property
    def timed_out(self) -> bool:
        """True iff replay stopped due to wall-time exhaustion."""
        return self.status == "timeout"


ReceiptVerify = Callable[[Path, SolverInput, ClaimScope, MonotonicBudget], ReceiptReplayOutcome]
"""Consumer replay of one sealed receipt returning a typed `ReceiptReplayOutcome`."""

ReplayCheck = Callable[[str, str], tuple[bool, str]]
"""Deterministic check run in a bounded subprocess on (artifact path, sealed payload path)."""


class SolverPlugin(Protocol):
    """Untrusted producer implemented by every solver family."""

    payload_model: ClassVar[type[BaseModel]]

    @property
    def spec(self) -> SolverSpec: ...

    def solve(self, req: SolverInput, *, budget: MonotonicBudget | None = None) -> SolverResult: ...


@dataclass(frozen=True)
class ReplayMode:
    """One named check that a receipt replay runs in a bounded subprocess."""

    name: str
    check: ReplayCheck


@dataclass(frozen=True)
class ReceiptReplay:
    """Trusted consumer replay for one solver: its receipt check and its subprocess modes."""

    verify: ReceiptVerify
    modes: tuple[ReplayMode, ...] = ()


@dataclass(frozen=True)
class SolverRegistration:
    """One canonical declaration entry: a producer and the replay that verifies its receipts."""

    plugin: SolverPlugin
    replay: ReceiptReplay


class UnknownSolverError(KeyError):
    """A solver_id that no registration declares."""

    def __init__(self, solver_id: str) -> None:
        super().__init__(f"Unknown solver plugin: {solver_id!r}")
        self.solver_id = solver_id


class UnknownReplayModeError(KeyError):
    """A replay mode that no registration declares."""

    def __init__(self, mode: str) -> None:
        super().__init__(f"Unknown replay mode: {mode!r}")
        self.mode = mode


class SolverRegistry:
    """Registry of solver registrations keyed by solver_id, with replay modes keyed by name."""

    def __init__(self, registrations: tuple[SolverRegistration, ...] = ()) -> None:
        self._by_id: dict[str, SolverRegistration] = {}
        self._modes: dict[str, ReplayCheck] = {}
        for registration in registrations:
            self.register(registration)

    def register(self, registration: SolverRegistration) -> None:
        """Add one registration, refusing a duplicate solver_id or replay mode name."""
        sid = registration.plugin.spec.solver_id
        if sid in self._by_id:
            raise ValueError(f"Duplicate solver plugin registration: {sid!r}")
        names = [mode.name for mode in registration.replay.modes]
        for name in names:
            if name in self._modes or names.count(name) > 1:
                raise ValueError(f"Duplicate replay mode registration: {name!r} ({sid!r})")
        self._by_id[sid] = registration
        for mode in registration.replay.modes:
            self._modes[mode.name] = mode.check

    def registration(self, solver_id: str) -> SolverRegistration:
        """Return the registration for `solver_id` or raise UnknownSolverError."""
        if solver_id not in self._by_id:
            raise UnknownSolverError(solver_id)
        return self._by_id[solver_id]

    def get(self, solver_id: str) -> SolverPlugin:
        """Return the registered producer for `solver_id` or raise UnknownSolverError."""
        return self.registration(solver_id).plugin

    def replay_check(self, mode: str) -> ReplayCheck:
        """Return the declared subprocess check for `mode` or raise UnknownReplayModeError."""
        if mode not in self._modes:
            raise UnknownReplayModeError(mode)
        return self._modes[mode]

    def replay_check_for(self, solver_id: str, mode: str) -> ReplayCheck:
        """Return the declared check `mode` owned by `solver_id` or raise."""
        reg = self.registration(solver_id)
        for item in reg.replay.modes:
            if item.name == mode:
                return item.check
        raise UnknownReplayModeError(mode)

    def registrations(self) -> tuple[SolverRegistration, ...]:
        """Return every registration in declaration order."""
        return tuple(self._by_id.values())

    def list_plugins(self) -> tuple[SolverPlugin, ...]:
        """Return every registered producer in declaration order."""
        return tuple(r.plugin for r in self._by_id.values())

    def specs(self) -> tuple[SolverSpec, ...]:
        """Return the SolverSpec of every registered producer."""
        return tuple(r.plugin.spec for r in self._by_id.values())
