"""Shared Lean 4 library path discovery and subprocess command execution primitives."""

from __future__ import annotations

import subprocess
from collections.abc import Sequence
from pathlib import Path

from erdos_verifier.sat_verify import CommandResult


def discover_lean_library_paths(lean_base_dir: Path) -> tuple[Path, ...]:
    """Discover prebuilt Mathlib/dependency `.olean` library directories under `lean_base_dir`."""
    paths: list[Path] = []
    packages_dir = lean_base_dir / ".lake" / "packages"
    if packages_dir.is_dir():
        for pkg_dir in sorted(packages_dir.iterdir()):
            lib_dir = pkg_dir / ".lake" / "build" / "lib" / "lean"
            if lib_dir.is_dir():
                paths.append(lib_dir)
    base_lib = lean_base_dir / ".lake" / "build" / "lib" / "lean"
    if base_lib.is_dir():
        paths.append(base_lib)
    return tuple(paths)


def default_command_runner(cmd: Sequence[str], cwd: Path | None = None) -> CommandResult:
    """Execute a subprocess without a shell and capture stdout, stderr, and exit code."""
    proc = subprocess.run(
        list(cmd),
        cwd=str(cwd) if cwd is not None else None,
        capture_output=True,
        text=True,
        check=False,
    )
    return CommandResult(
        exit_code=proc.returncode,
        stdout=proc.stdout,
        stderr=proc.stderr,
    )
