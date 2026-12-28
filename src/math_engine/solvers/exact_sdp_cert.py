"""Budgeted atomic exact FLINT/GMP rational PSD + Flag-Algebra/SOS solver plugin."""

from __future__ import annotations

import json
import os
import sys
import tempfile
from pathlib import Path
from typing import ClassVar

from pydantic import BaseModel

from erdos_verifier.lock import compute_sha256
from math_engine.adapters.verifiers import preserve_exact_witness_receipt
from math_engine.catalog.models import SolverFamily
from math_engine.solvers.atomic_publish import ReplaceFn, atomic_publish_bundle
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
from math_engine.solvers.exact_lp_cert import ExactRational
from math_engine.solvers.exact_sdp_verify import (
    ALLOWED_SDP_CLAIM_SCOPES,
    ExactPsdVerdict,
    ExactSdpFlagCertificateArtifact,
    ExactSdpFlagProblem,
    SdpGramBlockSpec,
    SdpLinearConstraintSpec,
    SdpModelKind,
    compute_sdp_problem_sha256,
    evaluate_exact_sdp_problem,
    verify_exact_rational_psd,
    verify_exact_sdp_certificate,
    verify_sdp_receipt_on_disk,
)
from math_engine.solvers.lean_toolchain_gate import write_text_atomic
from math_engine.solvers.receipt_verify_workers import run_bounded_replay
from math_engine.telemetry import TraceCollector

_BOUNDED_EVAL_CMD = (
    "import json, sys; from pathlib import Path; "
    "from math_engine.solvers.exact_sdp_verify import ExactSdpFlagProblem, "
    "evaluate_exact_sdp_problem; "
    "p = ExactSdpFlagProblem.model_validate_json(Path(sys.argv[1]).read_text(encoding='utf-8')); "
    "ok, ranks, slacks, detail = evaluate_exact_sdp_problem(p); "
    "print(json.dumps({'ok': ok, 'ranks': list(ranks), "
    "'slacks': [{'num': s.num, 'den': s.den} for s in slacks], 'detail': detail}))"
)


def _evaluate_problem_bounded(
    problem_path: Path,
    budget: MonotonicBudget,
    max_memory_mb: int,
) -> tuple[bool, bool, tuple[int, ...], tuple[ExactRational, ...], str]:
    rem = budget.remaining()
    if rem <= 0.0:
        return False, True, (), (), "Combined wall-time budget exhausted before exact SDP check"
    env = dict(os.environ)
    src_dir = str(Path(__file__).resolve().parents[2])
    env["PYTHONPATH"] = f"{src_dir}:{env.get('PYTHONPATH', '')}".rstrip(":")
    rc, out_b, err_b = run_process_group_bounded(
        [sys.executable, "-c", _BOUNDED_EVAL_CMD, str(problem_path)],
        timeout_seconds=rem,
        max_memory_mb=max_memory_mb,
        env=env,
    )
    if rc == 124 or budget.exhausted():
        return False, True, (), (), "Exact FLINT SDP verification exceeded combined wall budget"
    if rc != 0:
        err_txt = err_b.decode("utf-8", errors="replace").strip()[:160]
        return False, False, (), (), f"Exact FLINT SDP verification failed (exit={rc}): {err_txt}"
    parsed = json.loads(out_b.decode("utf-8"))
    ranks = tuple(int(r) for r in parsed["ranks"])
    slacks = tuple(ExactRational(num=int(s["num"]), den=int(s["den"])) for s in parsed["slacks"])
    return bool(parsed["ok"]), False, ranks, slacks, str(parsed["detail"])


class ExactRationalSdpSolverPlugin:
    """Budgeted atomic exact FLINT/GMP rational PSD + Flag-Algebra/SOS certifier plugin."""

    payload_model: ClassVar[type[BaseModel]] = ExactSdpFlagProblem

    def __init__(self, *, replace_fn: ReplaceFn | None = None) -> None:
        self._replace_fn = replace_fn

    @property
    def spec(self) -> SolverSpec:
        return SolverSpec(
            solver_id="exact_rational_sdp_cert",
            family=SolverFamily.EXACT_RATIONAL_LP_CERT,
            capability=SolverCapability.CERTIFIER,
            native_tools=("python-flint",),
            description=(
                "Grounded exact FLINT/GMP rational diagonal-pivoted LDL^T PSD + Flag-Algebra/SOS "
                "certificate verifier under one monotonic budget with atomic staged publication."
            ),
        )

    def solve(
        self,
        req: SolverInput,
        *,
        budget: MonotonicBudget | None = None,
    ) -> SolverResult:
        active_budget = resolve_budget(req, budget)
        payload_sha = compute_payload_sha256(req.payload_json)
        tracer = TraceCollector(f"sdp:{req.problem_key}")
        hashes: dict[str, str] = {"payload_sha256": payload_sha}
        problem = ExactSdpFlagProblem.model_validate_json(req.payload_json)

        if active_budget.exhausted():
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
                detail="Combined wall-time budget exhausted before exact SDP verification",
                trace=tracer.summarize(budget_exhausted=True),
            )

        with tempfile.TemporaryDirectory(prefix="corvis-sdp-stage-") as stage_raw:
            stage_dir = Path(stage_raw)
            staged_payload = stage_dir / "solver_input_payload.json"
            write_text_atomic(staged_payload, req.payload_json)

            with tracer.span("exact_flint_sdp_verify"):
                ok, timed_out, ranks, slacks, detail = _evaluate_problem_bounded(
                    staged_payload, active_budget, req.max_memory_mb
                )

            if timed_out:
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
                    detail=detail,
                    trace=tracer.summarize(budget_exhausted=True),
                )

            if not ok:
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
                    detail=detail,
                    trace=tracer.summarize(),
                )

            art = ExactSdpFlagCertificateArtifact(
                problem_key=req.problem_key,
                problem=problem,
                block_ranks=ranks,
                slacks=slacks,
                certificate_sha256=compute_sdp_problem_sha256(problem),
                claim_scope=problem.requested_claim_scope,
            )
            staged_cert = stage_dir / "exact_sdp_certificate.json"
            write_text_atomic(staged_cert, art.model_dump_json(indent=2) + "\n")
            hashes["certificate_sha256"] = compute_sha256(staged_cert)
            staged_rec = stage_dir / "receipt.json"
            replay_to = [False]

            def _verify_staged(path: Path) -> tuple[bool, str]:
                rep = run_bounded_replay(
                    "exact_sdp", path, staged_payload, active_budget, req.max_memory_mb
                )
                if rep.timed_out:
                    replay_to[0] = True
                return rep.verified, rep.detail

            with tracer.span("exact_sdp_independent_replay"):
                preserved = preserve_exact_witness_receipt(
                    run_id=req.run_id,
                    head_sha=req.head_sha,
                    problem_id=req.problem_key,
                    artifact_path=staged_cert,
                    independent_verifier=_verify_staged,
                    out_receipt_path=staged_rec,
                )

            if replay_to[0] or active_budget.exhausted():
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
            assert preserved.verified, preserved.detail

            work_dir = Path(req.work_dir)
            bundle = ("solver_input_payload.json", "exact_sdp_certificate.json", "receipt.json")
            if self._replace_fn is not None:
                atomic_publish_bundle(stage_dir, work_dir, bundle, replace_fn=self._replace_fn)
            else:
                atomic_publish_bundle(stage_dir, work_dir, bundle)

        rec_file = work_dir / "receipt.json"
        return SolverResult(
            solver_id=self.spec.solver_id,
            family=self.spec.family,
            capability=self.spec.capability,
            problem_key=req.problem_key,
            run_id=req.run_id,
            head_sha=req.head_sha,
            payload_sha256=payload_sha,
            outcome=SolverOutcomeStatus.VERIFIED,
            claim_scope=problem.requested_claim_scope,
            producer_claimed_hit=True,
            independently_verified=True,
            verified_receipt_path=str(rec_file),
            receipt_sha256=compute_sha256(rec_file),
            artifact_hashes=hashes,
            detail=detail,
            trace=tracer.summarize(),
        )


__all__ = [
    "ALLOWED_SDP_CLAIM_SCOPES",
    "ExactPsdVerdict",
    "ExactRationalSdpSolverPlugin",
    "ExactSdpFlagCertificateArtifact",
    "ExactSdpFlagProblem",
    "SdpGramBlockSpec",
    "SdpLinearConstraintSpec",
    "SdpModelKind",
    "compute_sdp_problem_sha256",
    "evaluate_exact_sdp_problem",
    "verify_exact_rational_psd",
    "verify_exact_sdp_certificate",
    "verify_sdp_receipt_on_disk",
]
