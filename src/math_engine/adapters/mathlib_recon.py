"""Pre-formalization Mathlib module presence and TODO-gap reconnaissance."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

from pydantic import BaseModel, Field

from math_engine.exec_core.contracts import STRICT_CONFIG


class MathlibTargetCheck(BaseModel):
    """Availability and TODO-gap inspection for one required Mathlib module."""

    model_config = STRICT_CONFIG

    module_rel_path: str = Field(min_length=1)
    exists: bool
    has_todo_markers: bool
    todo_lines: tuple[str, ...] = ()


class MathlibReconReport(BaseModel):
    """Pre-formalization Mathlib dependency reconnaissance report."""

    model_config = STRICT_CONFIG

    mathlib_root: str = Field(min_length=1)
    checks: tuple[MathlibTargetCheck, ...]
    all_present: bool
    any_todo_gaps: bool


def recon_mathlib_modules(
    *,
    mathlib_root: Path,
    required_rel_paths: Sequence[str],
) -> MathlibReconReport:
    """Inspect installed Mathlib source files for presence and explicit TODO gaps."""
    checks: list[MathlibTargetCheck] = []
    for rel in required_rel_paths:
        target = mathlib_root / rel
        if not target.is_file():
            checks.append(
                MathlibTargetCheck(
                    module_rel_path=rel,
                    exists=False,
                    has_todo_markers=False,
                    todo_lines=(),
                )
            )
            continue
        lines = target.read_text(encoding="utf-8", errors="replace").splitlines()
        todos = tuple(line.strip() for line in lines if "TODO" in line)
        checks.append(
            MathlibTargetCheck(
                module_rel_path=rel,
                exists=True,
                has_todo_markers=bool(todos),
                todo_lines=todos[:5],
            )
        )
    return MathlibReconReport(
        mathlib_root=str(mathlib_root),
        checks=tuple(checks),
        all_present=all(c.exists for c in checks),
        any_todo_gaps=any(c.has_todo_markers for c in checks),
    )
