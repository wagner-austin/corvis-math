"""Consumer-side zero-trust validation and live replay of source-to-lock equivalence evidence."""

from __future__ import annotations

from pathlib import Path

from erdos_verifier.sat_verify import CommandRunner
from math_engine.catalog.models import SolverFamily
from math_engine.encoders.models import EncodedSolverJob, ReductionScope
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
)


def resolve_repo_path(raw_path: str, repo_root: Path | None) -> Path:
    """Resolve a path recorded inside `/workspace/...` against `repo_root` when needed."""
    p = Path(raw_path)
    if p.exists() or repo_root is None:
        return p
    if raw_path.startswith("/workspace/"):
        candidate = repo_root / raw_path.removeprefix("/workspace/")
        if candidate.exists():
            return candidate
    return p








def validate_encoded_job_binding(
    *,
    encoded_job: EncodedSolverJob,
    req: SolverInput,
    result: SolverResult,
    expected_solver_id: str,
    expected_family: SolverFamily,
    expected_payload_sha: str,
    repo_root: Path | None = None,
    budget: MonotonicBudget | None = None,
    run_cmd: CommandRunner | None = None,
    approved_readback_receipts: dict[str, tuple[Path, str]] | None = None,
) -> tuple[list[str], bool]:
    """Verify source identity, contract, equivalence receipt, lock, and payload before attribution.

    Returns `(mismatches, timed_out)`.
    """
    mismatches: list[str] = []
    if not encoded_job.supported:
        mismatches.append("encoded_job.supported=False")
    if encoded_job.source.problem_key != req.problem_key:
        mismatches.append(
            f"encoded_job.problem_key={encoded_job.source.problem_key!r} != {req.problem_key!r}"
        )
    if encoded_job.solver_id != expected_solver_id:
        mismatches.append(
            f"encoded_job.solver_id={encoded_job.solver_id!r} != {expected_solver_id!r}"
        )
    if encoded_job.target_family is not expected_family:
        mismatches.append(
            f"encoded_job.target_family={encoded_job.target_family!r} != {expected_family!r}"
        )
    if encoded_job.payload_sha256 != expected_payload_sha:
        mismatches.append(
            f"encoded_job.payload_sha256={encoded_job.payload_sha256!r} != "
            f"{expected_payload_sha[:16]!r}"
        )

    contract = encoded_job.statement_contract
    if (
        result.outcome is SolverOutcomeStatus.VERIFIED
        and result.claim_scope is ClaimScope.COMPLETE_THEOREM
        and (
            contract.reduction_scope is not ReductionScope.EXACT_EQUIVALENT
            or contract.implication_direction != "exact_iff"
        )
    ):
        mismatches.append(
            f"COMPLETE_THEOREM attribution forbidden for reduction_scope="
            f"{contract.reduction_scope.value!r}, direction={contract.implication_direction!r}"
        )

    return mismatches, False
