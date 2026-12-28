"""Stdlib-only command construction for the native frontend and host staging."""

from __future__ import annotations

import sys
from pathlib import Path
from typing import Literal

LeanSourceRole = Literal["statement", "proof"]


def native_compile_command(
    source: Path, *, module: str, role: LeanSourceRole, lean_path: str | None,
    output: Path | None = None, core: bool = False, allow_hammer: bool = False,
    local_imports: frozenset[str] = frozenset(), use_smt: bool = False,
    term: bool = False, python_executable: str = sys.executable,
) -> list[str]:
    """Build the canonical CLI; None leaves LEAN_PATH to an explicit caller environment."""
    return [
        *(["env", f"LEAN_PATH={lean_path}"] if lean_path is not None else []),
        python_executable, "-m", "erdos_verifier.lean_frontend",
        "--source", str(source), "--module", module, "--role", role,
        *(["--output", str(output)] if output is not None else ["--advice"]),
        *(["--core"] if core else []), *(["--term"] if term else []),
        *(["--hammer"] if allow_hammer else []),
        *(["--smt"] if use_smt else []),
        *(arg for name in sorted(local_imports) for arg in ("--local-import", name)),
    ]


def native_signature_equiv_command(
    spec_path: Path, *, module: str, lean_path: str | None,
    local_imports: frozenset[str] = frozenset(), python_executable: str = sys.executable,
) -> list[str]:
    """Build the canonical CLI for fresh-process structured signature equivalence."""
    return [
        *(["env", f"LEAN_PATH={lean_path}"] if lean_path is not None else []),
        python_executable, "-m", "erdos_verifier.lean_frontend",
        "--signature-equiv", str(spec_path), "--module", module,
        *(arg for name in sorted(local_imports) for arg in ("--local-import", name)),
    ]


def native_source_survey_command(
    source: Path, *, module: str, lean_path: str | None,
    survey_options: tuple[str, ...] = (),
    local_imports: frozenset[str] = frozenset(), python_executable: str = sys.executable,
) -> list[str]:
    """Build the canonical CLI for a fresh-process read-only public source survey."""
    return [
        *(["env", f"LEAN_PATH={lean_path}"] if lean_path is not None else []),
        python_executable, "-m", "erdos_verifier.lean_frontend",
        "--source", str(source), "--module", module, "--source-survey",
        *(arg for opt in survey_options for arg in ("--survey-option", opt)),
        *(arg for name in sorted(local_imports) for arg in ("--local-import", name)),
    ]
