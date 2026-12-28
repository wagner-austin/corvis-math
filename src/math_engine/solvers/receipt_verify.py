"""Canonical semantic receipt-to-request binding & budget-shared replay across all solvers.

The generic consumer binds a VERIFIED SolverResult to its request (provenance, solver identity,
sealed receipt and payload) and then runs the replay its solver registered with. Nothing here
names a solver: the canonical declaration in `registry.py` is the only roster.
"""

from __future__ import annotations

from pathlib import Path

from math_engine.catalog.models import SolverFamily
from math_engine.solvers.contracts import (
    MonotonicBudget,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    compute_payload_sha256,
    resolve_budget,
)
from math_engine.solvers.receipt_verify_workers import check_regular_sha
from math_engine.solvers.registration import (
    ReceiptReplayOutcome,
    SolverRegistry,
    UnknownReplayModeError,
    UnknownSolverError,
)
from math_engine.solvers.registry import build_default_solver_registry
from math_engine.solvers.sat_lrat_models import (
    classify_replay_memory_error,
    classify_replay_os_error,
)


def _resolve_disk_path(raw_path: str, repo_root: Path | None) -> Path:
    candidate = Path(raw_path)
    if candidate.exists():
        return candidate
    if repo_root is not None and raw_path.startswith("/workspace/"):
        return repo_root / raw_path.removeprefix("/workspace/")
    return candidate


def dispatch_replay_mode(mode: str, art_path: str, payload_path: str) -> tuple[bool, str]:
    """Run one declared replay check by mode name (the bounded replay subprocess entry).

    The check is looked up in the canonical declaration, so only a registered solver's
    replay code can run here; an undeclared mode is refused, never guessed.
    """
    try:
        check = build_default_solver_registry().replay_check(mode)
    except UnknownReplayModeError as exc:
        return False, str(exc.args[0])
    return check(art_path, payload_path)


def verify_receipt_for_request_budgeted(
    result: SolverResult,
    *,
    req: SolverInput,
    expected_solver_id: str,
    expected_family: SolverFamily,
    repo_root: Path | None = None,
    budget: MonotonicBudget | None = None,
    registry: SolverRegistry | None = None,
) -> ReceiptReplayOutcome:
    """Semantically verify a VERIFIED SolverResult against req under one combined wall budget."""
    active_budget = resolve_budget(req, budget)
    active_registry = registry if registry is not None else build_default_solver_registry()
    if result.outcome is not SolverOutcomeStatus.VERIFIED or not result.independently_verified:
        return ReceiptReplayOutcome.rejected(
            "SolverResult is not marked VERIFIED + independently_verified=True"
        )
    if (
        result.run_id != req.run_id
        or result.problem_key != req.problem_key
        or result.head_sha != req.head_sha
        or result.payload_sha256 != compute_payload_sha256(req.payload_json)
    ):
        return ReceiptReplayOutcome.rejected(
            "SolverResult provenance (run_id/problem_key/head_sha/payload_sha256) does not match"
        )
    if result.solver_id != expected_solver_id or result.family is not expected_family:
        return ReceiptReplayOutcome.rejected(
            "SolverResult solver_id/family does not match expected request solver"
        )
    try:
        registration = active_registry.registration(expected_solver_id)
    except UnknownSolverError:
        return ReceiptReplayOutcome.rejected(
            f"Unsupported solver_id for semantic receipt verification: {expected_solver_id!r}"
        )
    if registration.plugin.spec.family is not expected_family:
        return ReceiptReplayOutcome.rejected(
            "Registered solver family does not match the expected request family"
        )
    if active_budget.exhausted():
        return ReceiptReplayOutcome.timeout(
            "Combined end-to-end wall-time budget exhausted before receipt replay"
        )
    assert result.verified_receipt_path is not None and result.receipt_sha256 is not None

    receipt_file = _resolve_disk_path(result.verified_receipt_path, repo_root)
    try:
        ok_rec, rec_msg = check_regular_sha(receipt_file, result.receipt_sha256, "Verified receipt")
        if not ok_rec:
            return ReceiptReplayOutcome.rejected(rec_msg)

        ok_pay, pay_msg = check_regular_sha(
            receipt_file.parent / "solver_input_payload.json",
            compute_payload_sha256(req.payload_json),
            "Sealed request payload",
        )
        if not ok_pay:
            return ReceiptReplayOutcome.rejected(pay_msg)

        return registration.replay.verify(receipt_file, req, result.claim_scope, active_budget)
    except MemoryError as exc:
        return classify_replay_memory_error(str(exc), tool="receipt_replay")
    except OSError as exc:
        return classify_replay_os_error(exc.errno, str(exc), tool="receipt_replay")
    except ValueError as exc:
        return ReceiptReplayOutcome.rejected(f"Receipt semantic replay error: {exc}")
