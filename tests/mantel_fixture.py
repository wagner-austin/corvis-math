"""Shared Mantel 3-vertex flag-algebra SDP problem fixture loader for tests."""

from __future__ import annotations

from pathlib import Path

from math_engine.solvers import ExactSdpFlagProblem

REPO_ROOT = Path(__file__).resolve().parent.parent
MANTEL_PROBLEM_PATH = REPO_ROOT / "receipts" / "phase5c" / "mantel_problem.json"


def load_mantel_flag_algebra_problem() -> ExactSdpFlagProblem:
    """Load the sealed Mantel 3-vertex flag-algebra SDP problem fixture."""
    return ExactSdpFlagProblem.model_validate_json(
        MANTEL_PROBLEM_PATH.read_text(encoding="utf-8")
    )
