"""Deterministic clock for budget tests: cross a MonotonicBudget deadline at a chosen point."""

from __future__ import annotations

import time


class JumpClock:
    """`time` stand-in following the real clock until `jump` moves it past any deadline.

    Patch it over `math_engine.solvers.contracts.time`, so every MonotonicBudget reads it,
    and call `jump` at the exact boundary a test means the deadline to cross.
    """

    def __init__(self) -> None:
        self.offset = 0.0

    def monotonic(self) -> float:
        return time.monotonic() + self.offset

    def sleep(self, seconds: float) -> None:
        time.sleep(seconds)

    def jump(self) -> None:
        self.offset = 1e9
