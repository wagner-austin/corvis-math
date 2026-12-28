"""Semantic progress and cycle detectors adapted from osrs-lab MacroStateCycle & RepeatedCycle."""

from __future__ import annotations

from math_engine.exec_core.contracts import CycleConfig, StepStop, StopCode


class MacroStateCycle:
    """Detects semantic stalls when earned progress stops advancing across checkpoints.

    Earned progress must advance only on verified mathematical milestones (proved/falsified
    GoalNode, new venue receipt, lock/recon completion, or strictly improved verified bound).
    """

    def __init__(self, stall_horizon: int) -> None:
        if stall_horizon < 2:
            raise ValueError(f"stall_horizon must be >= 2, got {stall_horizon}")
        self._stall_horizon = stall_horizon
        self._high_water_progress: int = -1
        self._steps_since_progress: int = 0
        self._seen_checkpoints: set[str] = set()

    @property
    def high_water_progress(self) -> int:
        """Return the highest verified earned progress recorded so far."""
        return self._high_water_progress

    def reset(self) -> None:
        """Reset cycle history when switching to a fresh branch or activity."""
        self._high_water_progress = -1
        self._steps_since_progress = 0
        self._seen_checkpoints.clear()

    def observe(self, *, earned_progress: int, checkpoint_key: str) -> StepStop | None:
        """Record an observation and return MACRO_STATE_CYCLE on recurrence or stall horizon."""
        if earned_progress > self._high_water_progress:
            self._high_water_progress = earned_progress
            self._steps_since_progress = 0
            self._seen_checkpoints = {checkpoint_key}
            return None

        self._steps_since_progress += 1
        if checkpoint_key in self._seen_checkpoints:
            return StepStop(
                code=StopCode.MACRO_STATE_CYCLE,
                detail=(
                    f"Semantic checkpoint {checkpoint_key!r} recurred without advancing "
                    f"earned progress beyond {self._high_water_progress}"
                ),
            )
        self._seen_checkpoints.add(checkpoint_key)

        if self._steps_since_progress >= self._stall_horizon:
            return StepStop(
                code=StopCode.MACRO_STATE_CYCLE,
                detail=(
                    f"Stalled for {self._steps_since_progress} steps without advancing "
                    f"earned progress beyond {self._high_water_progress}"
                ),
            )
        return None


class RepeatedCycle:
    """Detects short repeating tactic/encoding loops at unchanged earned progress.

    Uses caller-supplied CycleConfig(max_period, max_repeats) rather than game-specific constants.
    """

    def __init__(self, config: CycleConfig) -> None:
        self._max_period = config.max_period
        self._max_repeats = config.max_repeats
        self._last_progress: int | None = None
        self._history: list[str] = []

    def reset(self) -> None:
        """Clear step-signature history on branch pivot."""
        self._last_progress = None
        self._history.clear()

    def observe(self, *, earned_progress: int, step_signature: str) -> StepStop | None:
        """Record a semantic step signature and emit REPEATED_CYCLE on bounded periodic loops."""
        if self._last_progress is None or earned_progress > self._last_progress:
            self._last_progress = earned_progress
            self._history = [step_signature]
            return None

        self._history.append(step_signature)
        max_window = self._max_period * self._max_repeats
        if len(self._history) > max_window:
            self._history = self._history[-max_window:]

        hist_len = len(self._history)
        for period in range(1, self._max_period + 1):
            needed = period * self._max_repeats
            if hist_len < needed:
                continue
            tail = self._history[-needed:]
            unit = tail[:period]
            if all(
                tail[idx * period : (idx + 1) * period] == unit
                for idx in range(1, self._max_repeats)
            ):
                return StepStop(
                    code=StopCode.REPEATED_CYCLE,
                    detail=(
                        f"Repeated step-signature cycle of period {period} "
                        f"({self._max_repeats}x) at progress {self._last_progress}"
                    ),
                )
        return None
