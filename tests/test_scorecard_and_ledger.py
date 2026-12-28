from __future__ import annotations

import pytest

from math_engine.exec_core.contracts import Mode, StopCode
from math_engine.scorecard_models import (
    OutcomeClass,
    PhaseCostRecord,
    ScorecardPhase,
    SolveScorecard,
    TokenBreakdown,
)

HEX64_A = "a" * 64


def test_scorecard_model_truthfulness_validators() -> None:
    with pytest.raises(ValueError, match="unmeasured phase"):
        PhaseCostRecord(
            phase=ScorecardPhase.NATIVE_SEARCH,
            measurement_status="unmeasured",
            wall_ms=1.0,
            notes="invalid",
        )
    with pytest.raises(ValueError, match="measured phase requires"):
        PhaseCostRecord(
            phase=ScorecardPhase.SCREENING,
            measurement_status="measured",
            wall_ms=None,
            notes="invalid",
        )
    with pytest.raises(ValueError, match="engine_only_partial phase requires"):
        PhaseCostRecord(
            phase=ScorecardPhase.SCREENING,
            measurement_status="engine_only_partial",
            wall_ms=None,
            notes="invalid",
        )
    with pytest.raises(ValueError, match="token_breakdown must be None"):
        PhaseCostRecord(
            phase=ScorecardPhase.SCREENING,
            measurement_status="unmeasured",
            llm_calls=None,
            token_breakdown=TokenBreakdown(input_tokens=10, output_tokens=5),
            notes="invalid",
        )
    dup_phase = PhaseCostRecord(
        phase=ScorecardPhase.SCREENING,
        measurement_status="unmeasured",
        notes="unmeasured",
    )
    with pytest.raises(ValueError, match="duplicate ScorecardPhase"):
        SolveScorecard(
            slug="s",
            problem_id="p",
            source_url="https://example.test",
            final_mode=Mode.COMPLETE,
            final_stop_code=StopCode.GOAL_VERIFIED,
            outcome_class=OutcomeClass.COMPLETE_THEOREM,
            verified=True,
            statement_sha256=HEX64_A,
            prior_art_hits=0,
            prior_art_gaps=0,
            total_actions=0,
            total_retries=0,
            total_measured_engine_wall_ms=0.0,
            measured_phase_count=0,
            phases=(dup_phase, dup_phase),
            outcome_variance_line="OUTCOME_VARIANCE scope=campaign",
            scorecard_sha256=HEX64_A,
        )
