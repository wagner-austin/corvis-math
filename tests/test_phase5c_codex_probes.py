"""Retained adversarial probes of the two independent Phase 5C audits."""

from __future__ import annotations

import time
from pathlib import Path

import pytest

from math_engine.cli import main as cli_main
from math_engine.solvers import (
    ClaimScope,
    ExactRational,
    ExactRationalSdpSolverPlugin,
    ExactSdpFlagProblem,
    MonotonicBudget,
    SdpGramBlockSpec,
    SdpLinearConstraintSpec,
    SdpModelKind,
    SolverInput,
    SolverOutcomeStatus,
)
from tests.mantel_fixture import load_mantel_flag_algebra_problem


def _q(n: int) -> ExactRational:
    return ExactRational(num=n, den=1)


PROBE_REQUEST_TIMEOUT_SECONDS = 20.0


def _request(payload: str, work: Path) -> SolverInput:
    return SolverInput(
        run_id="codex-phase5c-probe",
        head_sha="a" * 40,
        problem_key="codex-phase5c-probe",
        statement_summary="Retained Codex 8eac Phase 5C boundary probe",
        payload_json=payload,
        work_dir=str(work),
        timeout_seconds=PROBE_REQUEST_TIMEOUT_SECONDS,
        max_memory_mb=1024,
    )


@pytest.mark.parametrize("term", ["projection", "constraint"])
def test_codex_probe_false_sdp_upper_bound_refused_at_canonical_cli(
    tmp_path: Path, term: str
) -> None:
    """Probes 1-2: one-point objective 1 upper bound 0 via negative projection or constraint."""
    problem = ExactSdpFlagProblem(
        model_kind=SdpModelKind.FINITE_SOS_QUADRATIC_BOUND,
        problem_title="One feasible point of objective one",
        basis_labels=("point",),
        basis_points=((_q(1),),),
        objective_values=(_q(1),),
        target_upper_bound=_q(0),
        gram_blocks=(
            SdpGramBlockSpec(
                block_id="scalar",
                gram_matrix=((_q(1),),),
                basis_projections=(((_q(-1 if term == "projection" else 1),),),),
            ),
        ),
        linear_constraints=(
            ()
            if term == "projection"
            else (
                SdpLinearConstraintSpec(
                    constraint_id="unsupported",
                    multiplier=_q(1),
                    nonnegative_multiplier=True,
                    coeffs=(_q(1),),
                    rhs=_q(0),
                    evaluations=(_q(-1),),
                ),
            )
        ),
        reduction_note="Adversarial false bound 1 <= 0",
        requested_claim_scope=ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
    )
    payload = tmp_path / "problem.json"
    payload.write_text(problem.model_dump_json(), encoding="utf-8")
    rc = cli_main(
        [
            "solve",
            "--solver",
            "exact_rational_sdp_cert",
            "--problem-key",
            "false-bound",
            "--payload",
            str(payload),
            "--work-dir",
            str(tmp_path / "work"),
            "--out",
            str(tmp_path / "result.json"),
        ]
    )
    assert rc != 0


def test_codex_probe_sdp_exhausted_shared_budget_refuses_verification(tmp_path: Path) -> None:
    """Probe 3: already-expired shared MonotonicBudget returns TIMEOUT (never VERIFIED)."""
    req = _request(load_mantel_flag_algebra_problem().model_dump_json(), tmp_path)
    expired = MonotonicBudget(started_monotonic=time.monotonic() - 10.0, budget_seconds=1.0)
    result = ExactRationalSdpSolverPlugin().solve(req, budget=expired)
    assert result.outcome is SolverOutcomeStatus.TIMEOUT
    assert result.trace is not None and result.trace.budget_exhausted is True


def test_codex_probe_refused_solve_preserves_existing_payload(tmp_path: Path) -> None:
    """Probe 4: refused COMPLETE_THEOREM solve preserves prior sealed payload sentinel."""
    payload_text = (
        load_mantel_flag_algebra_problem()
        .model_copy(update={"requested_claim_scope": ClaimScope.COMPLETE_THEOREM})
        .model_dump_json()
    )
    payload = tmp_path / "input.json"
    payload.write_text(payload_text, encoding="utf-8")
    work = tmp_path / "work"
    work.mkdir()
    sealed = work / "solver_input_payload.json"
    sentinel = b"previous sealed payload\n"
    sealed.write_bytes(sentinel)
    rc = cli_main(
        [
            "solve",
            "--solver",
            "exact_rational_sdp_cert",
            "--problem-key",
            "refused",
            "--payload",
            str(payload),
            "--work-dir",
            str(work),
            "--out",
            str(tmp_path / "result.json"),
        ]
    )
    assert rc != 0
    assert sealed.read_bytes() == sentinel


def test_codex_probe_negative_constraint_refused_with_zero_arithmetic_slack(
    tmp_path: Path,
) -> None:
    """Probe 8: zero-slack unsupported negative constraint refused semantically."""
    problem = ExactSdpFlagProblem(
        model_kind=SdpModelKind.FINITE_SOS_QUADRATIC_BOUND,
        problem_title="One feasible point, unsupported negative constraint",
        basis_labels=("point",),
        basis_points=((_q(0),),),
        objective_values=(_q(1),),
        target_upper_bound=_q(0),
        gram_blocks=(
            SdpGramBlockSpec(
                block_id="scalar",
                gram_matrix=((_q(1),),),
                basis_projections=(((_q(0),),),),
            ),
        ),
        linear_constraints=(
            SdpLinearConstraintSpec(
                constraint_id="invalid-negative-constant",
                multiplier=_q(1),
                nonnegative_multiplier=True,
                coeffs=(_q(0),),
                rhs=_q(-1),
                evaluations=(_q(-1),),
            ),
        ),
        reduction_note="Arithmetic residual is 0-1-0-(-1)=0, but the constraint is invalid",
        requested_claim_scope=ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
    )
    payload = tmp_path / "request.json"
    payload.write_text(problem.model_dump_json(), encoding="utf-8")
    rc = cli_main(
        [
            "solve",
            "--solver",
            "exact_rational_sdp_cert",
            "--problem-key",
            "negative-constraint-zero-slack",
            "--payload",
            str(payload),
            "--work-dir",
            str(tmp_path / "work"),
            "--out",
            str(tmp_path / "result.json"),
        ]
    )
    assert rc != 0
