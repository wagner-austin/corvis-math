"""Campaign path validation and export-only rehydration commit guard.

Ensures `make rehydrate` against `campaigns/<slug>` can leave behind ONLY the single
`second_kernel_artifacts/_TargetExport.ndjson` file matching the SHA-256 already pinned
in `campaigns/<slug>/state.json`'s `dual_kernel_receipt`, refusing any other file change.
"""

from __future__ import annotations

import contextlib
import contextvars
import fcntl
import hashlib
import io
import json
import os
import re
import secrets
import shutil
import tarfile
import tempfile
from collections.abc import Iterator
from pathlib import Path
from typing import Final

from scripts.container_transport import extract_scoped_tar_bytes

SEGMENT_RE: Final[re.Pattern[str]] = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_.-]*$")
_HEX64_RE: Final[re.Pattern[str]] = re.compile(r"^[0-9a-f]{64}$")
HOST_LOCK_SUFFIX: Final[str] = ".host.lock"
_ACTIVE_LAUNCHER_LOCKS: contextvars.ContextVar[frozenset[Path]] = contextvars.ContextVar(
    "_ACTIVE_LAUNCHER_LOCKS", default=frozenset()
)


class ScratchIsolationError(RuntimeError):
    """Raised fail-closed when scratch staging, host verification, or copy-back fails."""


def host_lock_path(live_campaign_dir: Path) -> Path:
    """Return the sibling `.host.lock` file path for `live_campaign_dir`."""
    return live_campaign_dir.parent / f".{live_campaign_dir.name}{HOST_LOCK_SUFFIX}"


@contextlib.contextmanager
def acquire_campaign_host_lock(live_campaign_dir: Path) -> Iterator[None]:
    """Acquire an exclusive non-blocking host flock for `live_campaign_dir`."""
    lock_file = host_lock_path(live_campaign_dir)
    lock_file.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(str(lock_file), os.O_CREAT | os.O_RDWR, 0o600)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise ScratchIsolationError(
                f"Another host pass is already running for campaign "
                f"{live_campaign_dir.name!r} (lock held: {lock_file})"
            ) from exc
        yield
    finally:
        with contextlib.suppress(OSError):
            fcntl.flock(fd, fcntl.LOCK_UN)
        os.close(fd)


@contextlib.contextmanager
def campaign_host_lock_scope(live_campaign_dir: Path) -> Iterator[None]:
    """Hold the exclusive per-campaign host flock and mark it active for nested helpers."""
    key = live_campaign_dir.resolve()
    with acquire_campaign_host_lock(live_campaign_dir):
        token = _ACTIVE_LAUNCHER_LOCKS.set(_ACTIVE_LAUNCHER_LOCKS.get() | {key})
        try:
            yield
        finally:
            _ACTIVE_LAUNCHER_LOCKS.reset(token)


def is_host_lock_held_by_launcher(live_campaign_dir: Path) -> bool:
    """Return True iff the current call stack holds `live_campaign_dir`'s host flock."""
    return live_campaign_dir.resolve() in _ACTIVE_LAUNCHER_LOCKS.get()


def validate_writable_subdir(
    writable_subdir: str, repo_root: Path, *, rehydrate_export: bool = False
) -> str:
    """Restrict writable mounts to `receipts`, explore/solve/prepare subdirs, or rehydrate."""
    rel = Path(writable_subdir)
    if rel.is_absolute() or not rel.parts or any(p in {".", ".."} for p in rel.parts):
        raise ValueError(f"writable_subdir must be a canonical relative path: {writable_subdir!r}")
    if any(not SEGMENT_RE.fullmatch(part) for part in rel.parts):
        raise ValueError(f"writable_subdir contains unsafe path segment: {writable_subdir!r}")

    top = rel.parts[0]
    allowed_campaign_sub = top == "campaigns" and (
        (len(rel.parts) >= 4 and rel.parts[2] in {"explore", "solve"})
        or (len(rel.parts) >= 3 and rel.parts[1] == "source-preparation")
        or (rehydrate_export and len(rel.parts) == 2)
    )
    if not (top == "receipts" or allowed_campaign_sub):
        raise ValueError(
            f"writable_subdir {writable_subdir!r} denied: campaigns/<slug> requires "
            "--rehydrate-export (allowed here: 'receipts', "
            "'campaigns/<slug>/{explore,solve}/<id>', 'campaigns/source-preparation/<id>', "
            "or --rehydrate-export)"
        )

    resolved_repo = repo_root.resolve()
    allowed_root = (resolved_repo / top).resolve()
    if not allowed_root.is_relative_to(resolved_repo):
        raise ValueError(f"Allowed root escapes repository: {top!r}")

    cur = resolved_repo
    for part in rel.parts:
        cur = cur / part
        if cur.is_symlink():
            raise ValueError(f"writable_subdir may not traverse symlink: {cur}")

    resolved_target = (resolved_repo / rel).resolve()
    if not resolved_target.is_relative_to(allowed_root):
        raise ValueError(f"writable_subdir escapes allowed root: {writable_subdir!r}")
    return rel.as_posix()


def collect_ro_statement_files(target_dir: Path) -> tuple[str, ...]:
    """Return `spec.json` plus all declared statement closure files to mount RO (fail-closed)."""
    rel_paths: list[str] = []
    spec_path = target_dir / "spec.json"
    if spec_path.is_symlink():
        raise ValueError(f"spec.json may not be a symlink: {spec_path}")
    if spec_path.is_file():
        spec_data = json.loads(spec_path.read_text(encoding="utf-8"))
        if not isinstance(spec_data, dict):
            raise ValueError(f"spec.json must be a JSON object: {spec_path}")
        raw_paths = spec_data.get("statement_relative_paths")
        if not isinstance(raw_paths, list) or not raw_paths:
            raise ValueError(f"spec.json missing non-empty statement_relative_paths: {spec_path}")
        rel_paths.append("spec.json")
        for entry in raw_paths:
            if not isinstance(entry, str) or not entry:
                raise ValueError(
                    f"Invalid statement_relative_paths entry in {spec_path}: {entry!r}"
                )
            if entry not in rel_paths:
                rel_paths.append(entry)
    stmt_default = target_dir / "Statement.lean"
    if (stmt_default.is_symlink() or stmt_default.is_file()) and "Statement.lean" not in rel_paths:
        rel_paths.append("Statement.lean")

    resolved_target = target_dir.resolve()
    verified: list[str] = []
    for raw in rel_paths:
        rel = Path(raw)
        if rel.is_absolute() or not rel.parts or any(p in {".", ".."} for p in rel.parts):
            raise ValueError(f"Unsafe statement closure path in {target_dir}: {raw!r}")
        if any(not SEGMENT_RE.fullmatch(p) for p in rel.parts):
            raise ValueError(f"Unsafe statement closure segment in {target_dir}: {raw!r}")
        cur = resolved_target
        for part in rel.parts:
            cur = cur / part
            if cur.is_symlink():
                raise ValueError(f"Statement closure file may not be a symlink: {cur}")
        if not cur.is_file():
            raise ValueError(f"Declared statement closure file missing: {cur}")
        if not cur.resolve().is_relative_to(resolved_target):
            raise ValueError(f"Statement closure file escapes campaign dir: {raw!r}")
        verified.append(rel.as_posix())
    return tuple(verified)


def validate_campaign_rel_path(campaign_rel: str, repo_root: Path) -> str:
    """Validate a canonical `campaigns/<slug>` path without symlinks or repo escapes."""
    rel = Path(campaign_rel)
    if rel.is_absolute() or len(rel.parts) != 2 or rel.parts[0] != "campaigns":
        raise ValueError(f"Expected canonical campaigns/<slug>, got {campaign_rel!r}")
    if any(p in {".", ".."} or not SEGMENT_RE.fullmatch(p) for p in rel.parts):
        raise ValueError(f"Campaign path contains unsafe segment: {campaign_rel!r}")
    resolved_repo = repo_root.resolve()
    allowed_root = (resolved_repo / "campaigns").resolve()
    if not allowed_root.is_relative_to(resolved_repo):
        raise ValueError("campaigns root escapes repository")
    cur = resolved_repo
    for part in rel.parts:
        cur = cur / part
        if cur.is_symlink():
            raise ValueError(f"Campaign path may not traverse symlink: {cur}")
    resolved_target = (resolved_repo / rel).resolve()
    if not resolved_target.is_relative_to(allowed_root):
        raise ValueError(f"Campaign path escapes campaigns root: {campaign_rel!r}")
    return rel.as_posix()


def read_expected_rehydrate_target(live_campaign_dir: Path) -> tuple[str, str]:
    """Read `(export_rel_path, expected_sha256)` pinned in `state.json.dual_kernel_receipt`."""
    state_path = live_campaign_dir / "state.json"
    if state_path.is_symlink() or not state_path.is_file():
        raise ValueError(f"Rehydrate requires regular state.json in {live_campaign_dir}")
    raw: object = json.loads(state_path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise ValueError(f"Malformed state.json in {live_campaign_dir}")
    receipt = raw.get("dual_kernel_receipt")
    if not isinstance(receipt, dict):
        raise ValueError(f"Campaign {live_campaign_dir} has no dual_kernel_receipt to rehydrate")
    retained_dir = receipt.get("retained_artifact_dir")
    expected_sha = receipt.get("export_ndjson_sha256")
    if (
        not isinstance(retained_dir, str)
        or not retained_dir.strip()
        or not isinstance(expected_sha, str)
        or _HEX64_RE.fullmatch(expected_sha) is None
    ):
        raise ValueError(
            f"Campaign {live_campaign_dir} dual_kernel_receipt missing retained dir or export hash"
        )
    ret_path = Path(retained_dir)
    if (
        ret_path.is_absolute()
        or not ret_path.parts
        or any(p in {".", ".."} or not SEGMENT_RE.fullmatch(p) for p in ret_path.parts)
    ):
        raise ValueError(f"Unsafe retained_artifact_dir in state.json: {retained_dir!r}")
    return (ret_path / "_TargetExport.ndjson").as_posix(), expected_sha


def snapshot_regular_file_hashes(root_dir: Path) -> dict[str, str]:
    """Walk `root_dir` strictly (refusing symlinks/special files) and return `{rel: sha256}`."""
    resolved_root = root_dir.resolve()
    hashes: dict[str, str] = {}
    for dirpath, dirnames, filenames in os.walk(root_dir, followlinks=False):
        cur = Path(dirpath)
        for dname in dirnames:
            if (cur / dname).is_symlink():
                raise ValueError(f"Symlink directory refused during rehydrate: {cur / dname}")
        for fname in filenames:
            fp = cur / fname
            if fp.is_symlink() or not fp.is_file():
                raise ValueError(f"Non-regular or symlink file refused during rehydrate: {fp}")
            if not fp.resolve().is_relative_to(resolved_root):
                raise ValueError(f"Escaping file refused during rehydrate: {fp}")
            rel = fp.relative_to(root_dir).as_posix()
            hashes[rel] = hashlib.sha256(fp.read_bytes()).hexdigest()
    return hashes


def commit_rehydrated_export_only(
    *,
    staged_dir: Path,
    live_campaign_dir: Path,
    baseline_hashes: dict[str, str],
    export_rel: str,
    expected_sha256: str,
) -> Path:
    """Verify ONLY `export_rel` with `expected_sha256` was written and atomically install it."""
    after_hashes = snapshot_regular_file_hashes(staged_dir)
    if export_rel not in after_hashes:
        raise ValueError(f"Rehydrate did not produce expected export file: {export_rel}")
    actual_sha = after_hashes[export_rel]
    if actual_sha != expected_sha256:
        raise ValueError(
            f"Rehydrated {export_rel} SHA-256 mismatch: {actual_sha} != {expected_sha256}"
        )

    for rel, before_sha in baseline_hashes.items():
        if rel == export_rel:
            continue
        if after_hashes.get(rel) != before_sha:
            raise ValueError(
                f"Rehydrate modified or removed non-export campaign file: {rel}"
            )
    extra = sorted(
        rel for rel in after_hashes if rel != export_rel and rel not in baseline_hashes
    )
    if extra:
        raise ValueError(f"Rehydrate created disallowed extra file(s): {extra}")

    resolved_live = live_campaign_dir.resolve()
    dest = (resolved_live / export_rel).resolve()
    if not dest.is_relative_to(resolved_live):
        raise ValueError(f"Rehydrate destination escapes campaign dir: {export_rel}")
    dest.parent.mkdir(parents=True, exist_ok=True)
    tmp = dest.with_name(f".{dest.name}.{secrets.token_hex(4)}.tmp")
    shutil.copy2(staged_dir / export_rel, tmp)
    fd = os.open(str(tmp), os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
    os.replace(tmp, dest)
    dir_fd = os.open(str(dest.parent), os.O_RDONLY)
    try:
        os.fsync(dir_fd)
    finally:
        os.close(dir_fd)
    return dest


def extract_rehydrate_tar_and_commit(
    tar_bytes: bytes,
    *,
    live_campaign_dir: Path,
    owned_subdir: str,
    baseline_hashes: dict[str, str],
    export_rel: str,
    expected_sha256: str,
    ro_protected_files: frozenset[str] = frozenset(),
) -> Path:
    """Extract remote rehydrate tar into a temp dir and commit ONLY the verified export file."""
    with tempfile.TemporaryDirectory(prefix="corvis-rehydrate-") as tmp_root:
        tmp_repo = Path(tmp_root)
        staged = tmp_repo / owned_subdir
        shutil.copytree(live_campaign_dir, staged, symlinks=False)
        # Validate tar members and extract into the isolated temporary repo tree.
        with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:*") as tf:
            _ = tf.getmembers()
        extract_scoped_tar_bytes(
            tar_bytes,
            repo_root=tmp_repo,
            owned_subdir=owned_subdir,
            ro_protected_files=ro_protected_files,
        )
        return commit_rehydrated_export_only(
            staged_dir=staged,
            live_campaign_dir=live_campaign_dir,
            baseline_hashes=baseline_hashes,
            export_rel=export_rel,
            expected_sha256=expected_sha256,
        )
