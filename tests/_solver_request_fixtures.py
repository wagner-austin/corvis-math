"""Shared SolverInput factory for solver-family and Lean repair test modules."""

from __future__ import annotations

from pathlib import Path

from math_engine.solvers.contracts import SolverInput


def make_solver_request(
    work_dir: Path,
    problem_key: str,
    payload_json: str,
    *,
    head_sha: str,
    timeout: float = 20.0,
    max_memory_mb: int = 2048,
) -> SolverInput:
    """Build a strict SolverInput fixture with a caller-pinned head SHA."""
    return SolverInput(
        run_id="test-run",
        head_sha=head_sha,
        problem_key=problem_key,
        statement_summary=f"Test {problem_key}",
        work_dir=str(work_dir),
        timeout_seconds=timeout,
        max_memory_mb=max_memory_mb,
        payload_json=payload_json,
    )
