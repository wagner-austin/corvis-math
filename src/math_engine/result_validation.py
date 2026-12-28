"""Zero-trust binding of a dispatched SolverResult to its request, then its registered replay."""

from __future__ import annotations

import os
import socket
import time
from datetime import UTC, datetime
from pathlib import Path
from typing import Literal

from math_engine.catalog.models import SolverFamily
from math_engine.encoders.binding_verify import validate_encoded_job_binding
from math_engine.encoders.models import EncodedSolverJob
from math_engine.solvers import SolverRegistry
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    compute_payload_sha256,
    resolve_budget,
)
from math_engine.solvers.receipt_verify import verify_receipt_for_request_budgeted
from math_engine.telemetry import TraceSpan, append_span_to_trace, current_peak_rss_mb


def validate_dispatched_result(
    result: SolverResult,
    *,
    req: SolverInput,
    expected_solver_id: str,
    expected_family: SolverFamily,
    expected_host: str,
    require_host_match: bool,
    encoded_job: EncodedSolverJob | None = None,
    repo_root: Path | None = None,
    budget: MonotonicBudget | None = None,
    approved_readback_receipts: dict[str, tuple[Path, str]] | None = None,
    registry: SolverRegistry | None = None,
) -> SolverResult:
    """Enforce zero-trust request/result/contract binding and budget-shared semantic replay.

    The replay is the one `registry` declares for `expected_solver_id` (the default registry
    when omitted), so a caller that dispatched through an injected registry replays through it.
    Preserves producer trace spans verbatim and appends consumer verification replay timing in a
    separate `consumer_verify_replay` span without resetting the caller's `MonotonicBudget`.
    """
    active_budget = resolve_budget(req, budget)
    expected_payload_sha = compute_payload_sha256(req.payload_json)
    mismatches: list[str] = []
    timed_out = False
    resource_limited = False
    replay_errored = False
    merged_hashes: dict[str, str] = dict(result.artifact_hashes)
    if encoded_job is not None:
        bind_mismatches, bind_timed_out = validate_encoded_job_binding(
            encoded_job=encoded_job,
            req=req,
            result=result,
            expected_solver_id=expected_solver_id,
            expected_family=expected_family,
            expected_payload_sha=expected_payload_sha,
            repo_root=repo_root,
            budget=active_budget,
            approved_readback_receipts=approved_readback_receipts,
        )
        if bind_timed_out:
            timed_out = True
        mismatches.extend(bind_mismatches)
    if result.problem_key != req.problem_key:
        mismatches.append(f"problem_key={result.problem_key!r} != {req.problem_key!r}")
    if result.solver_id != expected_solver_id:
        mismatches.append(f"solver_id={result.solver_id!r} != {expected_solver_id!r}")
    if result.family is not expected_family:
        mismatches.append(f"family={result.family.value!r} != {expected_family.value!r}")
    if result.run_id != req.run_id:
        mismatches.append(f"run_id={result.run_id!r} != {req.run_id!r}")
    if result.head_sha != req.head_sha:
        mismatches.append(f"head_sha={result.head_sha!r} != {req.head_sha!r}")
    if result.payload_sha256 != expected_payload_sha:
        mismatches.append(
            f"payload_sha256={result.payload_sha256!r} != {expected_payload_sha[:16]!r}"
        )
    if (
        require_host_match
        and expected_host != "local"
        and result.outcome not in {SolverOutcomeStatus.TIMEOUT, SolverOutcomeStatus.ERROR}
    ):
        actual_host = result.trace.host if result.trace is not None else None
        if actual_host != expected_host:
            mismatches.append(f"execution_host={actual_host!r} != {expected_host!r}")

    updated_trace = result.trace
    if not mismatches and result.outcome is SolverOutcomeStatus.VERIFIED:
        started_utc = datetime.now(UTC).isoformat()
        t_rep = time.perf_counter_ns()
        replay = verify_receipt_for_request_budgeted(
            result,
            req=req,
            expected_solver_id=expected_solver_id,
            expected_family=expected_family,
            repo_root=repo_root,
            budget=active_budget,
            registry=registry,
        )
        replay_ms = round((time.perf_counter_ns() - t_rep) / 1_000_000.0, 3)
        for meta_key, meta_val in replay.failure_metadata.items():
            merged_hashes[f"replay_{meta_key}"] = meta_val
        replay_span = TraceSpan(
            stage="consumer_verify_replay",
            started_utc=started_utc,
            wall_ms=replay_ms,
            peak_rss_mb=current_peak_rss_mb(),
            host=os.environ.get("ERDOS_HOST_NAME") or socket.gethostname(),
            image_digest=os.environ.get("ERDOS_IMAGE_DIGEST"),
            llm_invoked=False,
            token_usage=None,
            detail=replay.detail[:200],
        )
        if replay.status == "verified":
            if active_budget.exhausted():
                timed_out = True
                mismatches.append("Combined wall budget exhausted after replay")
        elif replay.status == "timeout":
            timed_out = True
            mismatches.append(replay.detail)
        elif replay.status == "resource_limit":
            resource_limited = True
            merged_hashes["replay_resource_exceeded"] = "true"
            mismatches.append(replay.detail)
        elif replay.status == "error":
            replay_errored = True
            mismatches.append(replay.detail)
        else:
            rejected_status: Literal["rejected"] = replay.status
            _ = rejected_status
            mismatches.append(replay.detail)
        updated_trace = append_span_to_trace(
            result.trace,
            replay_span,
            run_name=f"replay:{expected_solver_id}",
            budget_seconds=active_budget.budget_seconds,
            budget_exhausted=timed_out or resource_limited or active_budget.exhausted(),
        )
    elif (
        not mismatches
        and result.outcome is not SolverOutcomeStatus.TIMEOUT
        and active_budget.exhausted()
    ):
        timed_out = True
        mismatches.append(
            f"Combined wall budget {active_budget.budget_seconds}s exhausted before "
            f"finalizing {result.outcome.value} result"
        )
        if updated_trace is not None:
            updated_trace = updated_trace.model_copy(
                update={
                    "budget_seconds": active_budget.budget_seconds,
                    "budget_exhausted": True,
                }
            )

    if not mismatches:
        if updated_trace is result.trace:
            return result
        return result.model_copy(update={"trace": updated_trace})

    if timed_out:
        fail_outcome = SolverOutcomeStatus.TIMEOUT
        prefix = "Combined wall-time budget exhausted during verification replay: "
    elif resource_limited:
        fail_outcome = SolverOutcomeStatus.ERROR
        prefix = "Verification replay hit resource limit: "
    elif replay_errored:
        fail_outcome = SolverOutcomeStatus.ERROR
        prefix = "Verification replay encountered tool error: "
    else:
        fail_outcome = SolverOutcomeStatus.REJECTED
        prefix = "Batch result binding rejected: "
    return SolverResult(
        solver_id=expected_solver_id,
        family=expected_family,
        capability=result.capability,
        problem_key=req.problem_key,
        run_id=req.run_id,
        head_sha=req.head_sha,
        payload_sha256=expected_payload_sha,
        outcome=fail_outcome,
        claim_scope=ClaimScope.DISCOVERY,
        producer_claimed_hit=result.producer_claimed_hit,
        independently_verified=False,
        verified_receipt_path=None,
        receipt_sha256=None,
        artifact_hashes=merged_hashes,
        detail=prefix + "; ".join(mismatches),
        trace=updated_trace,
    )
