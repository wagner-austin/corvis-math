"""Exact FLINT Bareiss polynomial determinant elimination solver."""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path
from typing import ClassVar

import flint
from pydantic import BaseModel, Field, model_validator

from erdos_verifier.lock import compute_sha256
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.catalog.models import SolverFamily
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverCapability,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    SolverSpec,
    compute_payload_sha256,
    resolve_budget,
    run_process_group_bounded,
)
from math_engine.telemetry import TraceCollector


def is_prime_modulus(n: int) -> bool:
    """Return True iff `n` is a prime fitting FLINT nmod_poly's 64-bit unsigned word backend."""
    if n < 2 or n >= (1 << 64):
        return False
    return bool(flint.fmpz(n).is_prime())


class UnivariatePolySpec(BaseModel):
    """Univariate polynomial sum_i coeffs[i] * x^i over Z (modulus=0) or prime F_p."""

    model_config = STRICT_CONFIG

    coeffs: tuple[int, ...] = ()


class SymbolicElimProblem(BaseModel):
    """Exact polynomial matrix determinant & root-bound contradiction over Z[x] or prime F_p[x]."""

    model_config = STRICT_CONFIG

    modulus: int = Field(ge=0, default=2)
    matrix_rows: tuple[tuple[UnivariatePolySpec, ...], ...] = Field(min_length=1)
    required_distinct_roots: int = Field(ge=1)
    expected_x_divisibility: int = Field(ge=0, default=0)
    nonvanishing_coeff_note: str = Field(min_length=1)
    exceptional_denominators_note: str = Field(min_length=1)
    root_count_bridge_note: str = Field(min_length=1)

    @model_validator(mode="after")
    def _validate_integral_domain_modulus(self) -> SymbolicElimProblem:
        if self.modulus != 0 and not is_prime_modulus(self.modulus):
            raise ValueError(
                f"SymbolicElimProblem modulus={self.modulus} is not prime; degree root bound "
                "requires an integral domain (modulus=0 for Z or prime p for F_p)."
            )
        return self


class SymbolicElimCertificateArtifact(BaseModel):
    """Self-contained replayable symbolic determinant artifact sealed by SHA-256."""

    model_config = STRICT_CONFIG

    problem_key: str = Field(min_length=1)
    problem: SymbolicElimProblem


def _bareiss_det_fmpz_poly(rows: tuple[tuple[UnivariatePolySpec, ...], ...]) -> tuple[int, ...]:
    n = len(rows)
    mat: list[list[flint.fmpz_poly]] = [
        [flint.fmpz_poly(list(cell.coeffs)) for cell in row] for row in rows
    ]
    prev_pivot = flint.fmpz_poly([1])
    sign = 1
    for k in range(n):
        if mat[k][k].length() == 0:
            swap_row = next((r for r in range(k + 1, n) if mat[r][k].length() > 0), None)
            if swap_row is None:
                return ()
            mat[k], mat[swap_row] = mat[swap_row], mat[k]
            sign = -sign
        pivot = mat[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = pivot * mat[i][j] - mat[i][k] * mat[k][j]
                mat[i][j] = num // prev_pivot
        prev_pivot = pivot
    det = mat[n - 1][n - 1]
    if sign < 0:
        det = -det
    return tuple(int(det[i]) for i in range(det.length()))


def _bareiss_det_nmod_poly(
    rows: tuple[tuple[UnivariatePolySpec, ...], ...], modulus: int
) -> tuple[int, ...]:
    n = len(rows)
    mat: list[list[flint.nmod_poly]] = [
        [flint.nmod_poly(list(cell.coeffs), modulus) for cell in row] for row in rows
    ]
    prev_pivot = flint.nmod_poly([1], modulus)
    sign = 1
    for k in range(n):
        if mat[k][k].length() == 0:
            swap_row = next((r for r in range(k + 1, n) if mat[r][k].length() > 0), None)
            if swap_row is None:
                return ()
            mat[k], mat[swap_row] = mat[swap_row], mat[k]
            sign = -sign
        pivot = mat[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = pivot * mat[i][j] - mat[i][k] * mat[k][j]
                mat[i][j] = num // prev_pivot
        prev_pivot = pivot
    det = mat[n - 1][n - 1]
    if sign < 0:
        det = -det
    return tuple(int(det[i]) for i in range(det.length()))


def compute_exact_poly_determinant(
    rows: tuple[tuple[UnivariatePolySpec, ...], ...],
    *,
    modulus: int,
) -> tuple[int, ...]:
    """Compute O(n^3) exact fraction-free Bareiss determinant via native C/FLINT polynomials."""
    n = len(rows)
    if any(len(r) != n for r in rows):
        raise ValueError("Symbolic determinant matrix must be square")
    if modulus != 0 and not is_prime_modulus(modulus):
        raise ValueError(f"modulus={modulus} must be 0 or prime")
    if modulus == 0:
        return _bareiss_det_fmpz_poly(rows)
    return _bareiss_det_nmod_poly(rows, modulus)


def verify_root_bound_elimination(problem: SymbolicElimProblem) -> tuple[bool, dict[str, int], str]:
    """Independently compute FLINT Bareiss determinant and verify exact root-count obstruction."""
    det = compute_exact_poly_determinant(problem.matrix_rows, modulus=problem.modulus)
    if not det or all(c == 0 for c in det):
        return False, {"monomials": 0}, "Determinant polynomial vanishes identically (0)"

    min_deg = next(i for i, c in enumerate(det) if c != 0)
    max_deg = max(i for i, c in enumerate(det) if c != 0)
    if min_deg < problem.expected_x_divisibility:
        return (
            False,
            {"min_deg": min_deg, "max_deg": max_deg},
            f"Determinant min x-degree {min_deg} < expected divisibility "
            f"{problem.expected_x_divisibility}",
        )

    max_distinct_roots = (max_deg - min_deg) + (1 if min_deg > 0 else 0)
    metrics = {
        "monomials": sum(1 for c in det if c != 0),
        "min_deg": min_deg,
        "max_deg": max_deg,
        "max_distinct_roots": max_distinct_roots,
        "required_distinct_roots": problem.required_distinct_roots,
    }
    if problem.required_distinct_roots <= max_distinct_roots:
        return (
            False,
            metrics,
            f"No root-count contradiction: required {problem.required_distinct_roots} "
            f"<= max_roots {max_distinct_roots}",
        )
    return (
        True,
        metrics,
        (
            f"Exact FLINT Bareiss determinant nonzero over "
            f"{'Z[x]' if problem.modulus == 0 else f'F_{problem.modulus}[x]'} "
            f"(deg {min_deg}..{max_deg}): max_roots={max_distinct_roots} "
            f"< required={problem.required_distinct_roots}"
        ),
    )


_SYM_JOB_SUBPROCESS = """
import json, sys
from pathlib import Path
from erdos_verifier.lock import compute_sha256
from math_engine.adapters.verifiers import preserve_exact_witness_receipt
from math_engine.solvers.symbolic_elim import (
    SymbolicElimCertificateArtifact,
    SymbolicElimProblem,
    verify_root_bound_elimination,
)
raw_path, witness_path, receipt_path, run_id, head_sha, problem_key = sys.argv[1:7]
try:
    problem = SymbolicElimProblem.model_validate_json(Path(raw_path).read_text("utf-8"))
except Exception as exc:
    print(json.dumps({"verified": False, "detail": f"Invalid symbolic problem: {exc}"}))
    raise SystemExit(0)
art = SymbolicElimCertificateArtifact(problem_key=problem_key, problem=problem)
wp = Path(witness_path)
wp.write_text(art.model_dump_json(indent=2) + "\\n", encoding="utf-8")
def _from_disk(path: Path) -> tuple[bool, str]:
    loaded = SymbolicElimCertificateArtifact.model_validate_json(path.read_text("utf-8"))
    ok, metrics, msg = verify_root_bound_elimination(loaded.problem)
    return ok, f"{msg}; metrics={metrics}"
preserved = preserve_exact_witness_receipt(
    run_id=run_id,
    head_sha=head_sha,
    problem_id=problem_key,
    artifact_path=wp,
    independent_verifier=_from_disk,
    out_receipt_path=Path(receipt_path),
)
print(json.dumps({
    "verified": preserved.verified,
    "detail": preserved.detail,
    "witness_sha256": compute_sha256(wp),
}))
"""


class SymbolicElimSolverPlugin:
    """Exact FLINT O(n^3) Bareiss determinant & root-bound verifier under one outer capped job."""

    payload_model: ClassVar[type[BaseModel]] = SymbolicElimProblem

    @property
    def spec(self) -> SolverSpec:
        return SolverSpec(
            solver_id="symbolic_det_elimination",
            family=SolverFamily.SYMBOLIC_DET_ELIMINATION,
            capability=SolverCapability.CERTIFIER,
            native_tools=("python-flint", "z3"),
            description=(
                "Parses, validates prime moduli via C/FLINT, computes O(n^3) Bareiss determinants, "
                "and seals full replay artifacts inside one outer resource-capped child process."
            ),
        )

    def solve(
        self,
        req: SolverInput,
        *,
        budget: MonotonicBudget | None = None,
    ) -> SolverResult:
        active_budget = resolve_budget(req, budget)
        tracer = TraceCollector(
            f"solve:{self.spec.solver_id}", budget_seconds=active_budget.budget_seconds
        )
        work = Path(req.work_dir)
        work.mkdir(parents=True, exist_ok=True)
        payload_sha = compute_payload_sha256(req.payload_json)
        raw_path = work / "solver_input_payload.json"
        raw_path.write_text(req.payload_json, encoding="utf-8")
        witness_path = work / "symbolic_elim_witness.json"
        receipt_path = work / "symbolic_verified_receipt.json"

        env = dict(os.environ)
        src_dir = str(Path(__file__).resolve().parents[2])
        env["PYTHONPATH"] = f"{src_dir}:{env.get('PYTHONPATH', '')}".rstrip(":")
        with tracer.span("flint_bareiss_capped_job"):
            rc, out_b, err_b = run_process_group_bounded(
                [
                    sys.executable,
                    "-c",
                    _SYM_JOB_SUBPROCESS,
                    str(raw_path),
                    str(witness_path),
                    str(receipt_path),
                    req.run_id,
                    req.head_sha,
                    req.problem_key,
                ],
                timeout_seconds=active_budget.remaining(),
                max_memory_mb=req.max_memory_mb,
                env=env,
            )

        if rc == 124 or active_budget.exhausted():
            return SolverResult(
                solver_id=self.spec.solver_id,
                family=self.spec.family,
                capability=self.spec.capability,
                problem_key=req.problem_key,
                run_id=req.run_id,
                head_sha=req.head_sha,
                payload_sha256=payload_sha,
                outcome=SolverOutcomeStatus.TIMEOUT,
                claim_scope=ClaimScope.DISCOVERY,
                producer_claimed_hit=False,
                independently_verified=False,
                detail=f"FLINT symbolic verifier timed out after {active_budget.budget_seconds}s",
                trace=tracer.summarize(budget_exhausted=True),
            )
        if rc != 0:
            return SolverResult(
                solver_id=self.spec.solver_id,
                family=self.spec.family,
                capability=self.spec.capability,
                problem_key=req.problem_key,
                run_id=req.run_id,
                head_sha=req.head_sha,
                payload_sha256=payload_sha,
                outcome=SolverOutcomeStatus.REJECTED,
                claim_scope=ClaimScope.DISCOVERY,
                producer_claimed_hit=False,
                independently_verified=False,
                detail=(
                    f"FLINT symbolic verifier error (exit={rc}): "
                    f"{err_b.decode('utf-8', errors='replace').strip()[:160]}"
                ),
                trace=tracer.summarize(),
            )

        res = json.loads(out_b.decode("utf-8"))
        hashes: dict[str, str] = {"payload_sha256": payload_sha}
        if "witness_sha256" in res:
            hashes["witness_spec_sha256"] = str(res["witness_sha256"])
        if not bool(res["verified"]) or not receipt_path.is_file():
            return SolverResult(
                solver_id=self.spec.solver_id,
                family=self.spec.family,
                capability=self.spec.capability,
                problem_key=req.problem_key,
                run_id=req.run_id,
                head_sha=req.head_sha,
                payload_sha256=payload_sha,
                outcome=SolverOutcomeStatus.REJECTED,
                claim_scope=ClaimScope.DISCOVERY,
                producer_claimed_hit=False,
                independently_verified=False,
                artifact_hashes=hashes,
                detail=f"Symbolic elimination rejected: {res['detail']}",
                trace=tracer.summarize(),
            )

        PreservedReceipt.model_validate_json(receipt_path.read_text(encoding="utf-8"))
        return SolverResult(
            solver_id=self.spec.solver_id,
            family=self.spec.family,
            capability=self.spec.capability,
            problem_key=req.problem_key,
            run_id=req.run_id,
            head_sha=req.head_sha,
            payload_sha256=payload_sha,
            outcome=SolverOutcomeStatus.VERIFIED,
            claim_scope=ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
            producer_claimed_hit=True,
            independently_verified=True,
            verified_receipt_path=str(receipt_path),
            receipt_sha256=compute_sha256(receipt_path),
            artifact_hashes=hashes,
            detail=str(res["detail"]),
            trace=tracer.summarize(),
        )
