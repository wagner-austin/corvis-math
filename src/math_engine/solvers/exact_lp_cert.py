"""C++ HiGHS LP candidate generator + independent exact FLINT/GMP rational certificate verifier."""

from __future__ import annotations

import json
import os
import sys
from fractions import Fraction
from pathlib import Path
from typing import ClassVar

import flint
from pydantic import BaseModel, Field

from erdos_verifier.lock import compute_sha256
from math_engine.adapters.verifiers import preserve_exact_witness_receipt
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


class ExactRational(BaseModel):
    """Exact rational p/q (q > 0) serialized cleanly at boundaries without float drift."""

    model_config = STRICT_CONFIG

    num: int
    den: int = Field(gt=0, default=1)

    def to_fmpq(self) -> flint.fmpq:
        """Convert to an exact GMP/FLINT rational."""
        return flint.fmpq(self.num, self.den)


class ExactLpCertificateProblem(BaseModel):
    """Maximize c^T x s.t. A x <= b, x >= 0, certified via exact dual y >= 0, A^T y >= c."""

    model_config = STRICT_CONFIG

    matrix_a: tuple[tuple[ExactRational, ...], ...] = Field(min_length=1)
    rhs_b: tuple[ExactRational, ...] = Field(min_length=1)
    obj_c: tuple[ExactRational, ...] = Field(min_length=1)
    target_upper_bound: ExactRational
    transfer_margin: ExactRational = ExactRational(num=0, den=1)
    transfer_theorem_note: str = Field(min_length=1)
    candidate_dual_y: tuple[ExactRational, ...] | None = None
    symmetric_pd_matrix: tuple[tuple[int, ...], ...] | None = None
    use_highs_producer: bool = True
    rationalize_max_den: int = Field(ge=1, default=1_000_000)


class ExactLpCertificateArtifact(BaseModel):
    """Self-contained replayable LP certificate sealing original A, b, c, target, and dual_y."""

    model_config = STRICT_CONFIG

    problem_key: str = Field(min_length=1)
    matrix_a: tuple[tuple[ExactRational, ...], ...] = Field(min_length=1)
    rhs_b: tuple[ExactRational, ...] = Field(min_length=1)
    obj_c: tuple[ExactRational, ...] = Field(min_length=1)
    target_upper_bound: ExactRational
    transfer_margin: ExactRational
    transfer_theorem_note: str = Field(min_length=1)
    dual_y: tuple[ExactRational, ...] = Field(min_length=1)
    symmetric_pd_matrix: tuple[tuple[int, ...], ...] | None = None
    producer_note: str = Field(min_length=1)


class HighsRawOutput(BaseModel):
    """Strictly parsed untrusted numerical output from isolated HiGHS subprocess."""

    model_config = STRICT_CONFIG

    status: str = Field(min_length=1)
    dual_values: tuple[float, ...] = ()
    objective: float | None = None


_HIGHS_SUBPROCESS_SCRIPT = """
import json, sys, highspy
data = json.loads(sys.stdin.read())
h = highspy.Highs()
h.setOptionValue("output_flag", False)
m = len(data["rhs_b"])
n = len(data["obj_c"])
inf = highspy.kHighsInf
for j in range(n):
    h.addVar(0.0, inf)
    h.changeColCost(j, float(data["obj_c"][j]))
h.changeObjectiveSense(highspy.ObjSense.kMaximize)
for i in range(m):
    row = data["matrix_a"][i]
    idxs = [j for j, v in enumerate(row) if v != 0.0]
    vals = [float(row[j]) for j in idxs]
    h.addRow(-inf, float(data["rhs_b"][i]), len(idxs), idxs, vals)
h.run()
st = str(h.getModelStatus())
sol = h.getSolution()
info = h.getInfo()
duals = [abs(float(v)) for v in sol.row_dual]
obj = float(info.objective_function_value)
print(json.dumps({"status": st, "dual_values": duals, "objective": obj}))
"""

_LP_VERIFY_SUBPROCESS = """
import json, sys
from pathlib import Path
from math_engine.solvers.exact_lp_cert import (
    ExactLpCertificateArtifact,
    verify_lp_certificate_artifact,
)
art = ExactLpCertificateArtifact.model_validate_json(Path(sys.argv[1]).read_text("utf-8"))
ok, msg = verify_lp_certificate_artifact(art)
print(json.dumps({"ok": ok, "msg": msg}))
"""


def verify_fraction_free_pd(matrix: tuple[tuple[int, ...], ...]) -> tuple[bool, str]:
    """Verify exact symmetry and positive definiteness via fraction-free Bareiss pivots (FLINT)."""
    n = len(matrix)
    if n == 0 or any(len(row) != n for row in matrix):
        return False, "Matrix must be non-empty and square"
    for i in range(n):
        for j in range(i + 1, n):
            if matrix[i][j] != matrix[j][i]:
                return False, f"Matrix not symmetric at ({i},{j})"

    work: list[list[flint.fmpz]] = [[flint.fmpz(v) for v in row] for row in matrix]
    prev_pivot = flint.fmpz(1)
    for k in range(n):
        pivot = work[k][k]
        if pivot <= 0:
            return False, f"Non-positive Bareiss pivot at index {k}: {pivot}"
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = pivot * work[i][j] - work[i][k] * work[k][j]
                work[i][j] = num // prev_pivot
        prev_pivot = pivot
    return True, f"Verified {n}x{n} exact symmetric positive-definite matrix (0 float tolerance)"


def verify_exact_lp_dual(
    problem: ExactLpCertificateProblem,
    dual_y: tuple[ExactRational, ...],
) -> tuple[bool, bool, str]:
    """Independently verify exact dual feasibility & objective over original FLINT fmpq A,b,c."""
    m = len(problem.rhs_b)
    n = len(problem.obj_c)
    if len(problem.matrix_a) != m or any(len(row) != n for row in problem.matrix_a):
        return False, False, "LP matrix dimensions disagree with rhs_b / obj_c"
    if len(dual_y) != m:
        return False, False, f"Dual vector length {len(dual_y)} != {m}"

    y_exact = [y.to_fmpq() for y in dual_y]
    for i, yi in enumerate(y_exact):
        if yi < 0:
            return False, False, f"Dual variable y[{i}] = {yi} violates y >= 0"

    for j in range(n):
        lhs = flint.fmpq(0)
        for i in range(m):
            lhs += problem.matrix_a[i][j].to_fmpq() * y_exact[i]
        cj = problem.obj_c[j].to_fmpq()
        if lhs < cj:
            return False, False, f"Dual constraint j={j} failed: (A^T y)[{j}]={lhs} < c[{j}]={cj}"

    dual_obj = flint.fmpq(0)
    for i in range(m):
        dual_obj += problem.rhs_b[i].to_fmpq() * y_exact[i]
    target = problem.target_upper_bound.to_fmpq()
    if dual_obj > target:
        return False, False, f"Exact dual objective {dual_obj} exceeds target {target}"

    margin = problem.transfer_margin.to_fmpq()
    margin_ok = (dual_obj + margin) <= target
    return (
        True,
        margin_ok,
        (
            f"Exact FLINT dual verified: b^T y = {dual_obj} <= {target}; "
            f"finite_margin_check = {dual_obj + margin} <= {target} ({margin_ok})"
        ),
    )


def verify_lp_certificate_artifact(art: ExactLpCertificateArtifact) -> tuple[bool, str]:
    """Replay and verify a self-contained ExactLpCertificateArtifact strictly from disk data."""
    rebuilt = ExactLpCertificateProblem(
        matrix_a=art.matrix_a,
        rhs_b=art.rhs_b,
        obj_c=art.obj_c,
        target_upper_bound=art.target_upper_bound,
        transfer_margin=art.transfer_margin,
        transfer_theorem_note=art.transfer_theorem_note,
        candidate_dual_y=art.dual_y,
        symmetric_pd_matrix=art.symmetric_pd_matrix,
        use_highs_producer=False,
    )
    lp_ok, _margin_ok, lp_msg = verify_exact_lp_dual(rebuilt, art.dual_y)
    if not lp_ok:
        return False, lp_msg
    if art.symmetric_pd_matrix is not None:
        pd_ok, pd_msg = verify_fraction_free_pd(art.symmetric_pd_matrix)
        if not pd_ok:
            return False, f"{lp_msg}; {pd_msg}"
        return True, f"{lp_msg}; {pd_msg}"
    return True, lp_msg


def run_highs_lp_producer(
    problem: ExactLpCertificateProblem,
    *,
    timeout_seconds: float,
    max_memory_mb: int = 2048,
) -> HighsRawOutput:
    """Invoke C++ HiGHS in a process-group-bounded subprocess as an UNTRUSTED producer."""
    payload = {
        "matrix_a": [[r.num / r.den for r in row] for row in problem.matrix_a],
        "rhs_b": [r.num / r.den for r in problem.rhs_b],
        "obj_c": [r.num / r.den for r in problem.obj_c],
    }
    rc, out_b, err_b = run_process_group_bounded(
        [sys.executable, "-c", _HIGHS_SUBPROCESS_SCRIPT],
        timeout_seconds=timeout_seconds,
        max_memory_mb=max_memory_mb,
        stdin_bytes=json.dumps(payload).encode("utf-8"),
    )
    if rc == 124:
        raise TimeoutError(f"HiGHS LP producer timed out after {timeout_seconds}s")
    if rc != 0:
        raise RuntimeError(
            f"HiGHS producer exited {rc}: {err_b.decode('utf-8', errors='replace').strip()[:200]}"
        )
    return HighsRawOutput.model_validate_json(out_b.decode("utf-8"))


def _rationalize_dual(values: tuple[float, ...], max_den: int) -> tuple[ExactRational, ...]:
    out: list[ExactRational] = []
    for val in values:
        frac = Fraction(max(0.0, val)).limit_denominator(max_den)
        out.append(ExactRational(num=frac.numerator, den=frac.denominator))
    return tuple(out)


class ExactRationalLpSolverPlugin:
    """HiGHS candidate producer + independent FLINT exact rational verifier sealing full A,b,c."""

    payload_model: ClassVar[type[BaseModel]] = ExactLpCertificateProblem

    @property
    def spec(self) -> SolverSpec:
        return SolverSpec(
            solver_id="exact_rational_lp_cert",
            family=SolverFamily.EXACT_RATIONAL_LP_CERT,
            capability=SolverCapability.CERTIFIER,
            native_tools=("highspy", "python-flint"),
            description=(
                "Generates LP dual candidates via C++ HiGHS under RLIMIT_AS and verifies exact "
                "feasibility, objective bound, and Bareiss PD matrices from sealed disk artifacts."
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
        (work / "solver_input_payload.json").write_text(req.payload_json, encoding="utf-8")
        with tracer.span("parse_lp_spec"):
            problem = ExactLpCertificateProblem.model_validate_json(req.payload_json)

        candidate_dual = problem.candidate_dual_y
        producer_note = "supplied exact dual"
        if candidate_dual is None:
            if not problem.use_highs_producer:
                return SolverResult(
                    solver_id=self.spec.solver_id,
                    family=self.spec.family,
                    capability=self.spec.capability,
                    problem_key=req.problem_key,
                    run_id=req.run_id,
                    head_sha=req.head_sha,
                    payload_sha256=payload_sha,
                    outcome=SolverOutcomeStatus.UNSUPPORTED,
                    claim_scope=ClaimScope.DISCOVERY,
                    producer_claimed_hit=False,
                    independently_verified=False,
                    artifact_hashes={"payload_sha256": payload_sha},
                    detail="No candidate_dual_y provided and use_highs_producer=False",
                    trace=tracer.summarize(),
                )
            with tracer.span("highs_lp_producer"):
                try:
                    raw = run_highs_lp_producer(
                        problem,
                        timeout_seconds=active_budget.remaining(),
                        max_memory_mb=req.max_memory_mb,
                    )
                except TimeoutError:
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
                        artifact_hashes={"payload_sha256": payload_sha},
                        detail=f"HiGHS LP producer timed out after {active_budget.budget_seconds}s",
                        trace=tracer.summarize(budget_exhausted=True),
                    )
                except (RuntimeError, ValueError) as exc:
                    return SolverResult(
                        solver_id=self.spec.solver_id,
                        family=self.spec.family,
                        capability=self.spec.capability,
                        problem_key=req.problem_key,
                        run_id=req.run_id,
                        head_sha=req.head_sha,
                        payload_sha256=payload_sha,
                        outcome=SolverOutcomeStatus.ERROR,
                        claim_scope=ClaimScope.DISCOVERY,
                        producer_claimed_hit=False,
                        independently_verified=False,
                        artifact_hashes={"payload_sha256": payload_sha},
                        detail=str(exc),
                        trace=tracer.summarize(),
                    )
            candidate_dual = _rationalize_dual(raw.dual_values, problem.rationalize_max_den)
            producer_note = f"HiGHS status={raw.status}"

        artifact = ExactLpCertificateArtifact(
            problem_key=req.problem_key,
            matrix_a=problem.matrix_a,
            rhs_b=problem.rhs_b,
            obj_c=problem.obj_c,
            target_upper_bound=problem.target_upper_bound,
            transfer_margin=problem.transfer_margin,
            transfer_theorem_note=problem.transfer_theorem_note,
            dual_y=candidate_dual,
            symmetric_pd_matrix=problem.symmetric_pd_matrix,
            producer_note=producer_note,
        )
        cert_path = work / "exact_lp_certificate.json"
        cert_path.write_text(artifact.model_dump_json(indent=2) + "\n", encoding="utf-8")
        hashes = {
            "payload_sha256": payload_sha,
            "certificate_sha256": compute_sha256(cert_path),
        }
        receipt_path = work / "lp_verified_receipt.json"
        timed_out_flag = [False]

        def _verify_cert_from_disk(path: Path) -> tuple[bool, str]:
            env = dict(os.environ)
            src_dir = str(Path(__file__).resolve().parents[2])
            env["PYTHONPATH"] = f"{src_dir}:{env.get('PYTHONPATH', '')}".rstrip(":")
            rc, out_b, err_b = run_process_group_bounded(
                [sys.executable, "-c", _LP_VERIFY_SUBPROCESS, str(path)],
                timeout_seconds=active_budget.remaining(),
                max_memory_mb=req.max_memory_mb,
                env=env,
            )
            if rc == 124:
                timed_out_flag[0] = True
                return (
                    False,
                    f"LP exact verifier timed out within {active_budget.budget_seconds}s",
                )
            if rc != 0:
                err_txt = err_b.decode("utf-8", errors="replace").strip()[:160]
                return False, f"LP exact verifier error: {err_txt}"
            res = json.loads(out_b.decode("utf-8"))
            return bool(res["ok"]), str(res["msg"])

        with tracer.span("flint_exact_verify"):
            preserved = preserve_exact_witness_receipt(
                run_id=req.run_id,
                head_sha=req.head_sha,
                problem_id=req.problem_key,
                artifact_path=cert_path,
                independent_verifier=_verify_cert_from_disk,
                out_receipt_path=receipt_path,
            )

        if timed_out_flag[0] or active_budget.exhausted():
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
                artifact_hashes=hashes,
                detail=preserved.detail,
                trace=tracer.summarize(budget_exhausted=True),
            )
        if not preserved.verified:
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
                producer_claimed_hit=True,
                independently_verified=False,
                artifact_hashes=hashes,
                detail=(
                    f"Exact FLINT verification rejected candidate ({producer_note}): "
                    f"{preserved.detail}"
                ),
                trace=tracer.summarize(),
            )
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
            detail=f"{preserved.detail} ({producer_note})",
            trace=tracer.summarize(),
        )
