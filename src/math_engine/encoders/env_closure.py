"""Pinned upstream Lean environment discovery, revision resolution, and `.olean` hashing."""

from __future__ import annotations

import hashlib
import re
from pathlib import Path

from erdos_verifier.lean_audit import strip_lean_comments_and_strings
from erdos_verifier.lock import compute_sha256
from erdos_verifier.runner import discover_lean_library_paths

DEFAULT_UPSTREAM_FC_ENV_DIR = Path("/opt/formal-conjectures")
_FC_VERSION_JSON = Path("/opt/formal-conjectures-version.json")
_IMPORT_MOD_RE = re.compile(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)$")


def discover_upstream_lean_library_paths(
    lean_base_dir: Path,
    upstream_env_dir: Path,
) -> tuple[Path, ...]:
    """Return deterministic LEAN_PATH directories including pinned upstream `.olean` libraries."""
    dirs: list[Path] = []
    if upstream_env_dir.resolve() != lean_base_dir.resolve():
        up_lib = upstream_env_dir / ".lake" / "build" / "lib" / "lean"
        if up_lib.is_dir():
            dirs.append(up_lib)
    dirs.extend(discover_lean_library_paths(lean_base_dir))
    return tuple(dirs)


def resolve_upstream_env_revision(
    lean_base_dir: Path,
    upstream_env_dir: Path,
) -> str:
    """Return exact pinned revision string for `upstream_env_dir` (git HEAD or tc@manifest)."""
    git_head = upstream_env_dir / ".git" / "HEAD"
    if git_head.is_file():
        head_txt = git_head.read_text(encoding="utf-8").strip()
        if head_txt:
            return head_txt
    toolchain_f = lean_base_dir / "lean-toolchain"
    manifest_f = lean_base_dir / "lake-manifest.json"
    tc = toolchain_f.read_text(encoding="utf-8").strip() if toolchain_f.is_file() else "unknown"
    msha = compute_sha256(manifest_f)[:12] if manifest_f.is_file() else "none"
    return f"{tc}@{msha}"


def _resolve_imported_olean(module_name: str, lib_dirs: tuple[Path, ...]) -> Path | None:
    rel = Path(*module_name.split(".")).with_suffix(".olean")
    for lib_dir in lib_dirs:
        cand = lib_dir / rel
        if cand.is_file():
            return cand
    return None


def compute_upstream_env_closure_sha256(
    lean_base_dir: Path,
    upstream_env_dir: Path,
    *,
    upstream_imports: tuple[str, ...] = (),
) -> str:
    """Hash pinned toolchain, manifests, upstream git revision, and compiled `.olean` artifacts."""
    digest = hashlib.sha256()
    digest.update(
        f"upstream_env_revision:{resolve_upstream_env_revision(lean_base_dir, upstream_env_dir)}\n"
        .encode()
    )
    roots: list[tuple[str, Path]] = [("lean_base", lean_base_dir)]
    distinct_up = upstream_env_dir.resolve() != lean_base_dir.resolve()
    if distinct_up:
        roots.append(("upstream_env", upstream_env_dir))
    for label, root in roots:
        for rel in ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean"):
            f = root / rel
            if f.is_file():
                digest.update(f"{label}:{rel}:{compute_sha256(f)}\n".encode())
    if upstream_env_dir.resolve() == DEFAULT_UPSTREAM_FC_ENV_DIR.resolve() and (
        _FC_VERSION_JSON.is_file()
    ):
        digest.update(f"fc_version_json:{compute_sha256(_FC_VERSION_JSON)}\n".encode())
    up_lib = upstream_env_dir / ".lake" / "build" / "lib" / "lean"
    if up_lib.is_dir():
        for olean in sorted(p for p in up_lib.rglob("*.olean") if p.is_file()):
            rel_key = olean.relative_to(up_lib).as_posix()
            digest.update(f"upstream_olean:{rel_key}:{compute_sha256(olean)}\n".encode())

    if upstream_imports:
        lib_dirs = discover_upstream_lean_library_paths(lean_base_dir, upstream_env_dir)
        for imp_line in upstream_imports:
            m = _IMPORT_MOD_RE.match(strip_lean_comments_and_strings(imp_line).strip())
            if m is None:
                continue
            mod_name = m.group(1)
            olean_path = _resolve_imported_olean(mod_name, lib_dirs)
            if olean_path is not None:
                digest.update(f"imported_olean:{mod_name}:{compute_sha256(olean_path)}\n".encode())
    return digest.hexdigest()
