"""Behavioral tests for shared erdos_verifier runner primitives."""

from __future__ import annotations

import sys
from pathlib import Path

from erdos_verifier.runner import (
    default_command_runner,
    discover_lean_library_paths,
)


def test_default_command_runner_and_library_discovery(tmp_path: Path) -> None:
    res = default_command_runner([sys.executable, "-c", "print('ok')"], cwd=tmp_path)
    assert res.exit_code == 0
    assert res.stdout.strip() == "ok"

    res_no_cwd = default_command_runner([sys.executable, "-c", "print('plain')"])
    assert res_no_cwd.exit_code == 0
    assert res_no_cwd.stdout.strip() == "plain"

    base = tmp_path / "base"
    pkg_with_lib = base / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean"
    pkg_with_lib.mkdir(parents=True)
    (base / ".lake" / "packages" / "empty_pkg").mkdir(parents=True)
    base_lib = base / ".lake" / "build" / "lib" / "lean"
    base_lib.mkdir(parents=True)
    discovered = discover_lean_library_paths(base)
    assert discovered == (pkg_with_lib, base_lib)
    assert discover_lean_library_paths(tmp_path / "absent") == ()
