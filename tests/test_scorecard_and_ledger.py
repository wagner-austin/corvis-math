"""Behavioral and boundary tests for drag scorecards and outcome ledgers."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from math_engine.catalog.models import SolverFamily
from math_engine.exec_core.contracts import Mode, StopCode
from math_engine.outcome_ledger import (
    aggregate_outcome_ledger,
    load_outcome_ledger,
    write_outcome_ledger,
)
from math_engine.outcome_ledger_models import OutcomeLedgerEntry, compute_ledger_sha256
from math_engine.scorecard_models import (
    LedgerConflictError,
    LedgerIntegrityError,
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


def test_outcome_ledger_dedup_conflict_and_integrity(tmp_path: Path) -> None:
    dup_e = OutcomeLedgerEntry(
        entry_id="dup",
        problem_key="p:same",
        source_catalog="eq",
        executed_family=SolverFamily.EQUATIONAL_ATP_EPR,
        engine_version="v1",
        outcome_class=OutcomeClass.BOUNDED_SEARCH_FAILURE,
        verified=False,
        measured_wall_ms=10.0,
        source_receipt_path="r",
        recorded_utc="2026-12-14T11:30:00Z",
    )
    deduped = aggregate_outcome_ledger(
        (dup_e, dup_e), ledger_id="idempotent", generated_utc="2026-12-14T11:30:00Z"
    )
    assert deduped.entry_count == 1
    with pytest.raises(LedgerConflictError, match="Conflicting duplicate"):
        aggregate_outcome_ledger(
            (dup_e, dup_e.model_copy(update={"measured_wall_ms": 20.0})),
            ledger_id="conflict",
            generated_utc="2026-12-14T11:30:00Z",
        )
    repeated_same_problem = tuple(
        dup_e.model_copy(
            update={
                "entry_id": f"rep-{i}",
                "executed_family": (
                    SolverFamily.EQUATIONAL_ATP_EPR
                    if i % 2 == 0
                    else SolverFamily.MATHLIB_LEAN_PROXIMITY
                ),
            }
        )
        for i in range(25)
    )
    l_rep = aggregate_outcome_ledger(
        repeated_same_problem, ledger_id="rep", generated_utc="2026-12-14T11:30:00Z"
    )
    assert l_rep.unique_eligible_problem_count == 1
    assert l_rep.eligible_for_shadow_policy_eval is False

    # Ledger seal & entry_count integrity verification
    empty_entry = OutcomeLedgerEntry(
        entry_id="e1",
        problem_key="p:none",
        source_catalog="opg",
        engine_version="v1",
        outcome_class=OutcomeClass.UNSUPPORTED_SCHEMA,
        verified=False,
        measured_wall_ms=None,
        source_receipt_path="none",
        recorded_utc="2026-12-14T11:30:00Z",
    )
    l_min = aggregate_outcome_ledger(
        (empty_entry,), ledger_id="min", generated_utc="2026-12-14T11:30:00Z"
    )
    assert l_min.family_stats[0].median_measured_wall_ms is None
    assert l_min.action_required_code is None
    assert "ACTION_REQUIRED" not in l_min.outcome_variance_line
    l_min_p = tmp_path / "l_min.json"
    write_outcome_ledger(l_min, l_min_p)
    assert load_outcome_ledger(l_min_p).ledger_sha256 == l_min.ledger_sha256

    bad_seal_p = tmp_path / "l_bad_seal.json"
    bad_seal_obj = json.loads(l_min_p.read_text("utf-8"))
    bad_seal_obj["ledger_id"] = "tampered"
    bad_seal_p.write_text(json.dumps(bad_seal_obj), encoding="utf-8")
    with pytest.raises(LedgerIntegrityError, match="OutcomeLedger SHA-256 mismatch"):
        load_outcome_ledger(bad_seal_p)

    bad_cnt = l_min.model_copy(update={"entry_count": 99})
    bad_cnt = bad_cnt.model_copy(update={"ledger_sha256": compute_ledger_sha256(bad_cnt)})
    bad_cnt_p = tmp_path / "l_bad_cnt.json"
    write_outcome_ledger(bad_cnt, bad_cnt_p)
    with pytest.raises(LedgerIntegrityError, match="entry_count mismatch"):
        load_outcome_ledger(bad_cnt_p)

    # Forged aggregate totals with empty entries and valid self-consistent SHA-256 MUST fail
    empty_led = aggregate_outcome_ledger(
        (), ledger_id="forged", generated_utc="2026-12-14T11:30:00Z"
    )
    forged_totals = empty_led.model_copy(update={"outcome_counts": {"complete_theorem": 1}})
    forged_totals = forged_totals.model_copy(
        update={"ledger_sha256": compute_ledger_sha256(forged_totals)}
    )
    forged_p = tmp_path / "l_forged_totals.json"
    write_outcome_ledger(forged_totals, forged_p)
    with pytest.raises(LedgerIntegrityError, match="aggregate mismatch"):
        load_outcome_ledger(forged_p)
