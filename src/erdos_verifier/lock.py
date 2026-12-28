"""Immutable SHA-256 locking and verification for canonical problem statements."""

from __future__ import annotations

import hashlib
from collections.abc import Sequence
from pathlib import Path

from erdos_verifier.lean_parser_models import LockedLeanSource
from erdos_verifier.models import FileHashEntry, StatementLock


class StatementLockError(ValueError):
    """Raised when a canonical statement lock is missing, malformed, or tampered with."""


def compute_bytes_sha256(data: bytes) -> str:
    """Hash exact bytes without text normalization."""
    return hashlib.sha256(data).hexdigest()


def compute_sha256(file_path: Path) -> str:
    """Return lowercase hexadecimal SHA-256 digest of a file's exact bytes."""
    if not file_path.is_file():
        raise StatementLockError(f"Locked file does not exist: {file_path}")
    digest = hashlib.sha256()
    with file_path.open("rb") as handle:
        while True:
            chunk = handle.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def _resolve_under_root(root_dir: Path, rel_path: str) -> Path:
    """Resolve a relative path safely under root_dir, forbidding directory traversal."""
    rel = Path(rel_path)
    if rel.is_absolute():
        raise StatementLockError(f"Statement lock path must be relative, got: {rel_path}")
    resolved_root = root_dir.resolve()
    candidate = (resolved_root / rel).resolve()
    try:
        candidate.relative_to(resolved_root)
    except ValueError as exc:
        raise StatementLockError(f"Statement lock path escapes root: {rel_path}") from exc
    return candidate


def create_statement_lock(
    *,
    root_dir: Path,
    problem_id: str,
    variant: str,
    canonical_module: str,
    canonical_prop: str,
    lean_toolchain: str,
    lake_manifest_sha256: str,
    relative_paths: Sequence[str],
    primary_source_url: str,
    primary_source_locator: str,
) -> StatementLock:
    """Create a deterministic SHA-256 lock covering canonical statement and dependency files."""
    if not relative_paths:
        raise StatementLockError("At least one canonical statement file is required")
    seen: set[str] = set()
    entries: list[FileHashEntry] = []
    for rel_path in sorted(relative_paths):
        if rel_path in seen:
            raise StatementLockError(f"Duplicate path in statement lock: {rel_path}")
        seen.add(rel_path)
        full_path = _resolve_under_root(root_dir, rel_path)
        entries.append(FileHashEntry(path=rel_path, sha256=compute_sha256(full_path)))
    return StatementLock(
        problem_id=problem_id,
        variant=variant,
        canonical_module=canonical_module,
        canonical_prop=canonical_prop,
        lean_toolchain=lean_toolchain,
        lake_manifest_sha256=lake_manifest_sha256,
        statement_files=tuple(entries),
        primary_source_url=primary_source_url,
        primary_source_locator=primary_source_locator,
    )


def verify_statement_lock(
    *,
    lock: StatementLock,
    root_dir: Path,
    actual_lean_toolchain: str,
    actual_lake_manifest_sha256: str,
) -> None:
    """Verify every locked file digest, toolchain pin, and lake manifest digest."""
    if actual_lean_toolchain.strip() != lock.lean_toolchain.strip():
        raise StatementLockError(
            "Lean toolchain mismatch: "
            f"expected {lock.lean_toolchain!r}, got {actual_lean_toolchain!r}"
        )
    if actual_lake_manifest_sha256 != lock.lake_manifest_sha256:
        raise StatementLockError(
            "lake-manifest.json SHA-256 mismatch: "
            f"expected {lock.lake_manifest_sha256}, got {actual_lake_manifest_sha256}"
        )
    for entry in lock.statement_files:
        full_path = _resolve_under_root(root_dir, entry.path)
        actual_sha = compute_sha256(full_path)
        if actual_sha != entry.sha256:
            raise StatementLockError(
                f"STATEMENT_HASH_MISMATCH for {entry.path}: "
                f"expected {entry.sha256}, got {actual_sha}"
            )


def read_locked_lean_sources(
    *, lock: StatementLock, root_dir: Path,
) -> tuple[LockedLeanSource, ...]:
    """Read the exact hash-checked module text used by an isolated syntax request."""
    sources: list[LockedLeanSource] = []
    for entry in lock.statement_files:
        path = _resolve_under_root(root_dir, entry.path)
        if not path.is_file():
            raise StatementLockError(f"Locked file does not exist: {path}")
        try:
            sources.append(LockedLeanSource(
                module=".".join(Path(entry.path).with_suffix("").parts),
                source=path.read_bytes().decode("utf-8"),
                sha256=entry.sha256,
            ))
        except ValueError as exc:
            raise StatementLockError(f"STATEMENT_HASH_MISMATCH for {entry.path}: {exc}") from exc
    return tuple(sources)
