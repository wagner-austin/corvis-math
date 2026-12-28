"""DIMACS SAT witness verification and DRAT/LRAT UNSAT certificate verification."""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path

from erdos_verifier.lock import compute_sha256
from erdos_verifier.models import SatVerificationReport


class SatVerificationError(ValueError):
    """Raised when CNF inputs, SAT models, or UNSAT certificates fail verification."""


@dataclass(frozen=True)
class CommandResult:
    """Captured result of an external solver or proof-checker subprocess."""

    exit_code: int
    stdout: str
    stderr: str
    output_capped: bool = False


CommandRunner = Callable[[Sequence[str]], CommandResult]


@dataclass(frozen=True)
class DimacsCnf:
    """Parsed DIMACS CNF formula."""

    num_vars: int
    clauses: tuple[tuple[int, ...], ...]


def parse_dimacs_cnf(cnf_text: str) -> DimacsCnf:
    """Parse a standard DIMACS CNF string strictly."""
    num_vars: int | None = None
    expected_clauses: int | None = None
    clauses: list[tuple[int, ...]] = []
    current_clause: list[int] = []

    for raw_line in cnf_text.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("p "):
            parts = line.split()
            if len(parts) != 4 or parts[1] != "cnf":
                raise SatVerificationError(f"Malformed DIMACS header: {line!r}")
            num_vars = int(parts[2])
            expected_clauses = int(parts[3])
            continue
        for token in line.split():
            lit = int(token)
            if lit == 0:
                clauses.append(tuple(current_clause))
                current_clause = []
            else:
                current_clause.append(lit)

    if num_vars is None or expected_clauses is None:
        raise SatVerificationError("Missing DIMACS 'p cnf' header")
    if current_clause:
        raise SatVerificationError("Unterminated clause missing trailing 0")
    if len(clauses) != expected_clauses:
        raise SatVerificationError(
            f"DIMACS clause count mismatch: header says {expected_clauses}, parsed {len(clauses)}"
        )
    return DimacsCnf(num_vars=num_vars, clauses=tuple(clauses))


def parse_cadical_model(stdout: str) -> dict[int, bool]:
    """Parse variable assignments from CaDiCaL `v ... 0` output lines."""
    assignment: dict[int, bool] = {}
    saw_v_line = False
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if not line.startswith("v "):
            continue
        saw_v_line = True
        for token in line[2:].split():
            lit = int(token)
            if lit == 0:
                continue
            var = abs(lit)
            assignment[var] = lit > 0
    if not saw_v_line:
        raise SatVerificationError("No 'v ' model lines found in SAT solver output")
    return assignment


def check_cnf_assignment(cnf: DimacsCnf, assignment: dict[int, bool]) -> None:
    """Independently verify that every CNF clause is satisfied by `assignment`."""
    for idx, clause in enumerate(cnf.clauses, start=1):
        satisfied = False
        for lit in clause:
            var = abs(lit)
            if var not in assignment:
                continue
            val = assignment[var]
            if (lit > 0 and val) or (lit < 0 and not val):
                satisfied = True
                break
        if not satisfied:
            raise SatVerificationError(f"Clause {idx} is unsatisfied by candidate model: {clause}")


def verify_sat_witness(
    *,
    problem_id: str,
    cnf_path: Path,
    run_cmd: CommandRunner,
    domain_checker: Callable[[dict[int, bool]], str],
    cadical_bin: str = "cadical",
) -> SatVerificationReport:
    """Run CaDiCaL, verify the model against CNF bytes AND an independent domain predicate."""
    cnf_sha = compute_sha256(cnf_path)
    cnf = parse_dimacs_cnf(cnf_path.read_text(encoding="utf-8"))
    result = run_cmd([cadical_bin, str(cnf_path)])
    if result.exit_code != 10:
        return SatVerificationReport(
            problem_id=problem_id,
            mode="sat_witness",
            cnf_sha256=cnf_sha,
            solver_exit_code=result.exit_code,
            witness_verified=False,
            independent_check_detail=(
                f"Expected SAT (exit 10), got exit code {result.exit_code}"
            ),
            passed=False,
        )

    assignment = parse_cadical_model(result.stdout)
    check_cnf_assignment(cnf, assignment)
    detail = domain_checker(assignment)
    return SatVerificationReport(
        problem_id=problem_id,
        mode="sat_witness",
        cnf_sha256=cnf_sha,
        solver_exit_code=result.exit_code,
        witness_verified=True,
        independent_check_detail=detail,
        passed=True,
    )


def verify_unsat_drat(
    *,
    problem_id: str,
    cnf_path: Path,
    proof_path: Path,
    run_cmd: CommandRunner,
    cadical_bin: str = "cadical",
    drat_trim_bin: str = "drat-trim",
) -> SatVerificationReport:
    """Run CaDiCaL to emit a DRAT UNSAT proof and independently verify it with drat-trim."""
    cnf_sha = compute_sha256(cnf_path)
    solver_res = run_cmd([cadical_bin, "--no-binary", str(cnf_path), str(proof_path)])
    if solver_res.exit_code != 20:
        return SatVerificationReport(
            problem_id=problem_id,
            mode="unsat_drat",
            cnf_sha256=cnf_sha,
            solver_exit_code=solver_res.exit_code,
            witness_verified=False,
            independent_check_detail=(
                f"Expected UNSAT (exit 20), got exit code {solver_res.exit_code}"
            ),
            passed=False,
        )

    proof_sha = compute_sha256(proof_path)
    trim_res = run_cmd([drat_trim_bin, str(cnf_path), str(proof_path)])
    verified = trim_res.exit_code == 0 and "s VERIFIED" in trim_res.stdout
    return SatVerificationReport(
        problem_id=problem_id,
        mode="unsat_drat",
        cnf_sha256=cnf_sha,
        solver_exit_code=solver_res.exit_code,
        witness_verified=verified,
        proof_sha256=proof_sha,
        proof_checker_exit_code=trim_res.exit_code,
        proof_checker_stdout=trim_res.stdout,
        independent_check_detail=(
            "drat-trim emitted 's VERIFIED'" if verified else "drat-trim failed to verify proof"
        ),
        passed=verified,
    )
