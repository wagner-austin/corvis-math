"""Immutable native-frontend source staging for host-owned statement exports."""

from __future__ import annotations

import hashlib
import json
import shlex
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Final

REQUIRED_DRIVER_FILES: Final[frozenset[str]] = frozenset(
    {
        "__init__.py",
        "lean_config_allowlist.py",
        "lean_frontend.lean",
        "lean_frontend.py",
        "lean_frontend_command.py",
        "lean_frontend_models.py",
        "lean_frontend_session.py",
        "lean_gate_cache.py",
        "lean_mixfix_symbols.json",
        "lean_parser_models.py",
        "lean_parser_policy.py",
        "lean_survey_profile.py",
        "lean_syntax_ast.lean",
        "lean_syntax_emit.lean",
        "lean_syntax_filter.py",
        "lean_syntax_mixfix.lean",
        "lean_syntax_payload.py",
        "lean_tactic_allowlist.py",
        "lean_term_allowlist.py",
        "lean_term_kinds.json",
    }
)


def ensure_src_on_path(repo_root: Path) -> None:
    src_str = str(repo_root / "src")
    if src_str not in sys.path:
        sys.path.insert(0, src_str)


def read_spec_dict(campaign_dir: Path) -> dict[str, object] | None:
    spec_path = campaign_dir / "spec.json"
    if not spec_path.is_file():
        return None
    try:
        raw: object = json.loads(spec_path.read_text(encoding="utf-8"))
    except ValueError:
        return None
    return raw if isinstance(raw, dict) else None


def resolve_statement_rel_paths(spec_dict: dict[str, object]) -> list[str]:
    raw = spec_dict.get("statement_relative_paths", ["Statement.lean"])
    if isinstance(raw, list) and raw:
        return [str(x) for x in raw]
    return ["Statement.lean"]


@dataclass(frozen=True)
class DriverBundle:
    """Exact verifier sources whose digest participates in the export cache identity."""

    files: tuple[tuple[str, bytes], ...]
    sha256: str


def snapshot_driver(repo_root: Path) -> DriverBundle:
    """Read regular source files once; transport and cache use these identical bytes."""
    source = repo_root / "src" / "erdos_verifier"
    files: list[tuple[str, bytes]] = []
    digest = hashlib.sha256()
    for path in sorted(source.iterdir()):
        if path.suffix not in {".py", ".lean", ".json"}:
            continue
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Native driver source is not a regular file: {path}")
        name = f"_driver/erdos_verifier/{path.name}"
        data = path.read_bytes()
        files.append((name, data))
        digest.update(f"{name}:{hashlib.sha256(data).hexdigest()}\n".encode())
    names = {name for name, _ in files}
    missing = sorted(
        name for name in REQUIRED_DRIVER_FILES if f"_driver/erdos_verifier/{name}" not in names
    )
    if missing:
        raise ValueError(f"Native driver source bundle is incomplete: missing {', '.join(missing)}")
    return DriverBundle(tuple(files), digest.hexdigest())


def statement_input(
    pairs: Sequence[tuple[str, Path]], bundle: DriverBundle, expected_sha256: str,
) -> tuple[tuple[str, bytes], ...]:
    """Freeze statement bytes and reject any change since the cache key was computed."""
    files: list[tuple[str, bytes]] = []
    digest = hashlib.sha256()
    for name, path in sorted(pairs):
        relative = Path(name)
        if relative.is_absolute() or ".." in relative.parts or relative.parts[0] == "_driver":
            raise ValueError(f"Unsafe statement path: {name}")
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Statement is not a regular file: {path}")
        data = path.read_bytes()
        digest.update(f"{name}:{hashlib.sha256(data).hexdigest()}\n".encode())
        files.append((name, data))
    if digest.hexdigest() != expected_sha256:
        raise ValueError("Statement changed after export cache identity was computed")
    return (*files, *bundle.files)


def statement_module_names(relatives: Sequence[str]) -> frozenset[str]:
    """Derive the closed set of local statement module names from sealed relative paths."""
    return frozenset(".".join(Path(rel).with_suffix("").parts) for rel in relatives)


def statement_compile_command(
    root: Path,
    relative: str,
    *,
    local_imports: frozenset[str] = frozenset(),
    python_executable: str = "python3",
) -> list[str]:
    """Compile through the same owner as counted proofs, under the statement policy."""
    ensure_src_on_path(Path(__file__).resolve().parents[1])
    from erdos_verifier.lean_frontend_command import native_compile_command

    path = Path(relative)
    return native_compile_command(
        root / path,
        module=".".join(path.with_suffix("").parts),
        role="statement",
        lean_path=None,
        output=root / path.with_suffix(".olean"),
        core=True,
        local_imports=local_imports,
        python_executable=python_executable,
    )


def statement_export_command(
    relatives: Sequence[str], canonical_module: str, canonical_prop: str,
) -> str:
    """Construct the container shell command from quoted argv, preserving export stdout."""
    root = Path("/tmp/s")
    local_imports = statement_module_names(relatives)
    commands = [
        shlex.join(["mkdir", "-p", str((root / rel).parent)])
        + " && "
        + shlex.join(
            statement_compile_command(
                root, rel, local_imports=local_imports, python_executable="python3"
            )
        )
        + " >&2"
        for rel in relatives
    ]
    return (
        "set -euo pipefail; mkdir -p /tmp/s; cp -r /stmt_in/. /tmp/s/; "
        'LP="/tmp/s:/opt/erdos-lean/.lake/build/lib/lean"; '
        "for p in /opt/erdos-lean/.lake/packages/*/.lake/build/lib/lean; do "
        '[ -d "$p" ] && LP="$LP:$p"; done; '
        'export LEAN_PATH="$LP" PYTHONPATH="/tmp/s/_driver"; '
        + " && ".join(commands)
        + " && " + shlex.join(["lean4export", canonical_module, "--", canonical_prop])
    )
