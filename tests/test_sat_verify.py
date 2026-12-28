"""Behavioral tests for DIMACS parsing, SAT witness checking, and DRAT UNSAT verification."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from erdos_verifier.sat_verify import (
    CommandResult,
    SatVerificationError,
    check_cnf_assignment,
    parse_cadical_model,
    parse_dimacs_cnf,
    verify_sat_witness,
    verify_unsat_drat,
)


def test_parse_dimacs_and_check_assignment() -> None:
    cnf = parse_dimacs_cnf("c test formula\np cnf 2 2\n1 2 0\n-1 2 0\n")
    assert cnf.num_vars == 2
    assert cnf.clauses == ((1, 2), (-1, 2))
    check_cnf_assignment(cnf, {1: False, 2: True})

    with pytest.raises(SatVerificationError, match="unsatisfied"):
        check_cnf_assignment(cnf, {1: True, 2: False})
    with pytest.raises(SatVerificationError, match="unsatisfied"):
        check_cnf_assignment(cnf, {1: True})


def test_parse_dimacs_errors() -> None:
    with pytest.raises(SatVerificationError, match="Malformed DIMACS header"):
        parse_dimacs_cnf("p sat 2 1\n1 0\n")
    with pytest.raises(SatVerificationError, match="Missing DIMACS"):
        parse_dimacs_cnf("1 0\n")
    with pytest.raises(SatVerificationError, match="Unterminated clause"):
        parse_dimacs_cnf("p cnf 1 1\n1\n")
    with pytest.raises(SatVerificationError, match="clause count mismatch"):
        parse_dimacs_cnf("p cnf 1 2\n1 0\n")


def test_parse_cadical_model_and_missing_v_lines() -> None:
    model = parse_cadical_model("s SATISFIABLE\nv 1 -2 3 0\n")
    assert model == {1: True, 2: False, 3: True}
    with pytest.raises(SatVerificationError, match="No 'v ' model lines"):
        parse_cadical_model("s SATISFIABLE\n")


def test_verify_sat_witness_passes_and_handles_non_sat(tmp_path: Path) -> None:
    cnf_path = tmp_path / "sat.cnf"
    cnf_path.write_text("p cnf 2 1\n1 2 0\n", encoding="utf-8")

    def fake_sat(_cmd: Sequence[str]) -> CommandResult:
        return CommandResult(exit_code=10, stdout="s SATISFIABLE\nv 1 -2 0\n", stderr="")

    report = verify_sat_witness(
        problem_id="calib-sat",
        cnf_path=cnf_path,
        run_cmd=fake_sat,
        domain_checker=lambda m: f"x1={m[1]}",
    )
    assert report.passed is True
    assert report.witness_verified is True
    assert report.independent_check_detail == "x1=True"

    def fake_unsat(_cmd: Sequence[str]) -> CommandResult:
        return CommandResult(exit_code=20, stdout="s UNSATISFIABLE\n", stderr="")

    fail_report = verify_sat_witness(
        problem_id="calib-sat",
        cnf_path=cnf_path,
        run_cmd=fake_unsat,
        domain_checker=lambda _m: "unused",
    )
    assert fail_report.passed is False
    assert fail_report.solver_exit_code == 20


def test_verify_unsat_drat_passes_and_handles_failures(tmp_path: Path) -> None:
    cnf_path = tmp_path / "unsat.cnf"
    cnf_path.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="utf-8")
    proof_path = tmp_path / "unsat.drat"

    def fake_ok(cmd: Sequence[str]) -> CommandResult:
        if cmd[0] == "cadical":
            proof_path.write_text("0\n", encoding="utf-8")
            return CommandResult(exit_code=20, stdout="s UNSATISFIABLE\n", stderr="")
        return CommandResult(exit_code=0, stdout="s VERIFIED\n", stderr="")

    ok_report = verify_unsat_drat(
        problem_id="calib-unsat",
        cnf_path=cnf_path,
        proof_path=proof_path,
        run_cmd=fake_ok,
    )
    assert ok_report.passed is True
    assert ok_report.proof_sha256 is not None
    assert ok_report.proof_checker_exit_code == 0

    def fake_not_unsat(_cmd: Sequence[str]) -> CommandResult:
        return CommandResult(exit_code=10, stdout="s SATISFIABLE\n", stderr="")

    bad_solver = verify_unsat_drat(
        problem_id="calib-unsat",
        cnf_path=cnf_path,
        proof_path=proof_path,
        run_cmd=fake_not_unsat,
    )
    assert bad_solver.passed is False

    def fake_bad_proof(cmd: Sequence[str]) -> CommandResult:
        if cmd[0] == "cadical":
            proof_path.write_text("bad\n", encoding="utf-8")
            return CommandResult(exit_code=20, stdout="s UNSATISFIABLE\n", stderr="")
        return CommandResult(exit_code=1, stdout="s NOT VERIFIED\n", stderr="")

    bad_check = verify_unsat_drat(
        problem_id="calib-unsat",
        cnf_path=cnf_path,
        proof_path=proof_path,
        run_cmd=fake_bad_proof,
    )
    assert bad_check.passed is False
    assert bad_check.witness_verified is False
