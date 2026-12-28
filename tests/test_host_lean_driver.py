"""Host statement exports stage the exact native policy sources bound into their cache."""

from __future__ import annotations

import hashlib
import os
import shlex
import subprocess
import sys
from pathlib import Path

import pytest

from erdos_verifier.lean_source_preflight import (
    LeanPreflightFinding,
    LeanSourcePreflight,
    preflight_lean_source,
)
from scripts.host_lean_driver import (
    REQUIRED_DRIVER_FILES,
    snapshot_driver,
    statement_compile_command,
    statement_export_command,
    statement_input,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


def _driver(tmp_path: Path) -> Path:
    source = tmp_path / "src" / "erdos_verifier"
    source.mkdir(parents=True)
    for name in sorted(REQUIRED_DRIVER_FILES):
        (source / name).write_text(name)
    return source


def test_snapshot_binds_frozen_bytes_and_every_driver_source(tmp_path: Path) -> None:
    source = _driver(tmp_path)
    (source / "ignored.olean").write_bytes(b"compiled")
    before = snapshot_driver(tmp_path)
    (source / "lean_frontend.py").write_text("changed")
    after = snapshot_driver(tmp_path)
    assert before.sha256 != after.sha256
    assert dict(before.files)["_driver/erdos_verifier/lean_frontend.py"] == b"lean_frontend.py"
    assert all(not name.endswith(".olean") for name, _ in before.files)
    statement = tmp_path / "Statement.lean"
    statement.write_text("def canonicalProp : Prop := True\n")
    digest = hashlib.sha256(
        f"Statement.lean:{hashlib.sha256(statement.read_bytes()).hexdigest()}\n".encode()
    ).hexdigest()
    files = statement_input([("Statement.lean", statement)], before, digest)
    assert dict(files)["Statement.lean"] == statement.read_bytes()
    assert dict(files)["_driver/erdos_verifier/lean_frontend.py"] == b"lean_frontend.py"
    statement.write_text("axiom escaped : False")
    with pytest.raises(ValueError, match="Statement changed"):
        statement_input([("Statement.lean", statement)], before, digest)


def test_snapshot_refuses_missing_or_symlinked_sources(tmp_path: Path) -> None:
    source = _driver(tmp_path)
    (source / "lean_parser_policy.py").unlink()
    with pytest.raises(ValueError, match=r"incomplete.*lean_parser_policy\.py"):
        snapshot_driver(tmp_path)
    (source / "lean_parser_policy.py").write_text("lean_parser_policy.py")
    (source / "lean_term_kinds.json").unlink()
    with pytest.raises(ValueError, match=r"incomplete.*lean_term_kinds\.json"):
        snapshot_driver(tmp_path)
    (source / "lean_term_kinds.json").write_text("lean_term_kinds.json")
    (source / "lean_frontend.py").unlink()
    with pytest.raises(ValueError, match="incomplete"):
        snapshot_driver(tmp_path)
    (source / "lean_frontend.py").symlink_to(source / "__init__.py")
    with pytest.raises(ValueError, match="not a regular file"):
        snapshot_driver(tmp_path)


@pytest.mark.parametrize("relative", ["../Statement.lean", "/Statement.lean", "_driver/x.py"])
def test_statement_cannot_replace_the_driver(tmp_path: Path, relative: str) -> None:
    _driver(tmp_path)
    bundle = snapshot_driver(tmp_path)
    with pytest.raises(ValueError, match="Unsafe statement path"):
        statement_input([(relative, tmp_path / "unused")], bundle, "0" * 64)


def test_missing_statement_is_refused(tmp_path: Path) -> None:
    _driver(tmp_path)
    with pytest.raises(ValueError, match="not a regular file"):
        statement_input([("Statement.lean", tmp_path / "missing")],
                        snapshot_driver(tmp_path), "0" * 64)


def test_container_and_local_paths_use_the_canonical_native_command() -> None:
    local_imports = frozenset({"Helper", "Nested.Statement"})
    command = statement_compile_command(
        Path("/tmp/s"), "Nested/Statement.lean", local_imports=local_imports
    )
    assert command == [
        "python3", "-m", "erdos_verifier.lean_frontend",
        "--source", "/tmp/s/Nested/Statement.lean",
        "--module", "Nested.Statement", "--role", "statement",
        "--output", "/tmp/s/Nested/Statement.olean", "--core",
        "--local-import", "Helper", "--local-import", "Nested.Statement",
    ]
    local_cmd = statement_compile_command(
        Path("/tmp/s"),
        "Nested/Statement.lean",
        local_imports=local_imports,
        python_executable=sys.executable,
    )
    assert local_cmd[0] == sys.executable
    shell = statement_export_command(
        ["Helper.lean", "Nested/Statement.lean"], "Nested.Statement", "canonicalProp"
    )
    assert shlex.join(command) + " >&2" in shell
    assert "--local-import Helper --local-import Nested.Statement" in shell
    assert 'PYTHONPATH="/tmp/s/_driver"' in shell
    assert shell.endswith("lean4export Nested.Statement -- canonicalProp")


_HOST_STDLIB_PROBE = """
import importlib
import importlib.util
import sys
from pathlib import Path


class _HidePydanticFinder:
    def __init__(self, inner):
        self._inner = inner

    def find_spec(self, fullname, path, target=None):
        if fullname == "pydantic" or fullname.startswith("pydantic."):
            return None
        return self._inner.find_spec(fullname, path, target)

    def __getattr__(self, name):
        return getattr(self._inner, name)


for name in list(sys.modules):
    if name == "pydantic" or name.startswith("pydantic."):
        del sys.modules[name]
sys.meta_path[:] = [_HidePydanticFinder(f) for f in sys.meta_path]
assert importlib.util.find_spec("pydantic") is None
try:
    importlib.import_module("pydantic")
except ModuleNotFoundError:
    pass
else:
    raise AssertionError("pydantic import was not blocked")

repo_root = Path(sys.argv[1])

host_modules = (
    "scripts.host_catalog_fetch",
    "scripts.host_launcher",
    "scripts.host_lean_driver",
    "scripts.host_nanoda_runner",
    "scripts.host_nanoda_verify",
    "scripts.host_prepare",
    "scripts.host_stmt_exec",
    "scripts.host_stmt_ref",
    "scripts.host_verify_campaign",
    "scripts.host_witness_verify",
)
for mod_name in host_modules:
    importlib.import_module(mod_name)

late_modules = (
    "erdos_verifier.lean_constant_audit",
    "erdos_verifier.lean_source_preflight",
    "erdos_verifier.process_tree",
    "math_engine.lean_source_safety",
)
for mod_name in late_modules:
    importlib.import_module(mod_name)

assert not any(m == "pydantic" or m.startswith("pydantic.") for m in sys.modules)
print("HOST_STDLIB_IMPORTS_OK")
"""


def test_host_verification_scripts_never_load_pydantic() -> None:
    env = os.environ.copy()
    env["PYTHONPATH"] = f"{REPO_ROOT}{os.pathsep}{REPO_ROOT / 'src'}"
    proc = subprocess.run(
        [sys.executable, "-c", _HOST_STDLIB_PROBE, str(REPO_ROOT)],
        cwd=REPO_ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
    assert "HOST_STDLIB_IMPORTS_OK" in proc.stdout


def test_lean_source_preflight_stdlib_behavior() -> None:
    """Cover clean, inline invisible char, and whitespace-control fallback without Pydantic."""
    clean = preflight_lean_source("Clean.lean", "theorem ok : True := trivial\n")
    assert clean == LeanSourcePreflight(status="undecided", findings=())

    inline = preflight_lean_source("Inline.lean", "def x := 1\ndef y := I\u200bO\n")
    assert inline.status == "refused"
    assert inline.findings == (
        LeanPreflightFinding(
            file_path="Inline.lean",
            line=2,
            rule="FORBIDDEN_INVISIBLE_CHAR",
            token="U+200B",
            excerpt="def y := I\u200bO",
        ),
    )

    ws_ctrl = preflight_lean_source("Ctrl.lean", "  \x0b  \n")
    assert ws_ctrl.status == "refused"
    assert ws_ctrl.findings == (
        LeanPreflightFinding(
            file_path="Ctrl.lean",
            line=1,
            rule="FORBIDDEN_INVISIBLE_CHAR",
            token="U+000B",
            excerpt="U+000B",
        ),
    )
