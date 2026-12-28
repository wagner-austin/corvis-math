"""Atomic staged multi-file publication with exception-safe rollback.

Ensures that a failed solver run, rejected verification, or mid-publication
write/rename exception leaves every pre-existing sentinel file in `target_dir`
byte-for-byte unchanged, and preserves backups while raising
`AtomicPublishRollbackError` if any rollback step itself fails.
"""

from __future__ import annotations

import os
import secrets
import shutil
import tempfile
from collections.abc import Callable
from pathlib import Path

ReplaceFn = Callable[[Path, Path], None]


class AtomicPublishRollbackError(RuntimeError):
    """Raised when publication fails and at least one rollback step also fails.

    Inherits from `RuntimeError` (not `OSError`) so callers catching `OSError` to report
    a clean rollback never misreport an incomplete rollback as clean. Keeps `backup_dir`
    on disk for manual recovery.
    """

    def __init__(
        self,
        *,
        cause: BaseException,
        rollback_errors: tuple[str, ...],
        backup_dir: Path,
    ) -> None:
        self.cause = cause
        self.rollback_errors = rollback_errors
        self.backup_dir = backup_dir
        super().__init__(
            f"Atomic publish failed ({cause}) and rollback was incomplete "
            f"({len(rollback_errors)} step(s) failed: {'; '.join(rollback_errors)}); "
            f"backup preserved at {backup_dir}"
        )


def _default_replace(src: Path, dst: Path) -> None:
    os.replace(src, dst)


def _validate_flat_filename(name: str) -> None:
    if not name or "/" in name or "\\" in name or name in {".", ".."}:
        raise ValueError(f"Atomic publish requires flat regular filename, got {name!r}")


def write_text_atomic(
    target_path: Path,
    content: str,
    *,
    validator: Callable[[str], None] | None = None,
) -> Path:
    if validator is not None:
        validator(content)
    target_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = target_path.parent / f".{target_path.name}.tmp.{os.getpid()}.{secrets.token_hex(6)}"
    try:
        with tmp_path.open("w", encoding="utf-8") as fh:
            fh.write(content)
            fh.flush()
            os.fsync(fh.fileno())
        if validator is not None:
            validator(tmp_path.read_text(encoding="utf-8"))
        os.replace(tmp_path, target_path)
    except Exception:
        if tmp_path.exists():
            tmp_path.unlink()
        raise
    return target_path


def atomic_publish_bundle(
    staging_dir: Path,
    target_dir: Path,
    filenames: tuple[str, ...],
    *,
    subdirs: tuple[tuple[str, tuple[str, ...]], ...] = (),
    replace_fn: ReplaceFn = _default_replace,
    rollback_replace_fn: ReplaceFn = _default_replace,
) -> None:
    """Publish flat `filenames` and nested `subdirs` from `staging_dir` into `target_dir`.

    All source files (both flat and inside `subdirs`) are validated before touching
    `target_dir`. Every pre-existing destination file is snapshotted into one backup tree;
    if any copy or `replace_fn` raises any `BaseException`, every rollback step is attempted
    in order. If all rollback steps succeed, the backup tree is removed and the original
    exception is re-raised; if any rollback step fails, the backup tree is preserved on disk
    and `AtomicPublishRollbackError` is raised naming it.
    """
    if not filenames:
        raise ValueError("atomic_publish_bundle requires at least one filename")
    seen_top: set[str] = set()
    staged_sources: list[tuple[Path, Path]] = []

    seen_subdirs: set[str] = set()
    for subdir_name, sub_files in subdirs:
        _validate_flat_filename(subdir_name)
        if subdir_name in seen_subdirs:
            raise ValueError(f"Duplicate subdir in atomic_publish_bundle: {subdir_name!r}")
        if not sub_files:
            raise ValueError(
                f"Subdir {subdir_name!r} in atomic_publish_bundle requires at least one filename"
            )
        seen_subdirs.add(subdir_name)
        src_sub = staging_dir / subdir_name
        if src_sub.is_symlink() or not src_sub.is_dir():
            raise ValueError(f"Staged subdir missing or symlink: {src_sub}")
        seen_sub_files: set[str] = set()
        for fname in sub_files:
            _validate_flat_filename(fname)
            if fname in seen_sub_files:
                raise ValueError(
                    f"Duplicate filename {fname!r} in atomic_publish_bundle subdir {subdir_name!r}"
                )
            seen_sub_files.add(fname)
            src = src_sub / fname
            if src.is_symlink() or not src.is_file():
                raise ValueError(f"Staged file missing or symlink: {src}")
            staged_sources.append((Path(subdir_name) / fname, src))

    for name in filenames:
        _validate_flat_filename(name)
        if name in seen_top or name in seen_subdirs:
            raise ValueError(f"Duplicate filename in atomic_publish_bundle: {name!r}")
        seen_top.add(name)
        src = staging_dir / name
        if src.is_symlink() or not src.is_file():
            raise ValueError(f"Staged file missing or symlink: {src}")
        staged_sources.append((Path(name), src))

    target_dir.mkdir(parents=True, exist_ok=True)
    backup_dir = Path(tempfile.mkdtemp(prefix=".publish-backup-", dir=str(target_dir)))
    backups: dict[Path, Path] = {}
    created_subdirs: list[Path] = []
    created_new: list[Path] = []
    replaced_existing: list[Path] = []
    temp_files: list[Path] = []
    keep_backup = False

    try:
        for subdir_name, _sub_files in subdirs:
            dest_sub = target_dir / subdir_name
            if dest_sub.is_symlink() or (dest_sub.exists() and not dest_sub.is_dir()):
                raise ValueError(
                    f"Refused to publish into symlink or non-directory subdir: {dest_sub}"
                )
            if not dest_sub.exists():
                dest_sub.mkdir()
                created_subdirs.append(dest_sub)

        for rel_path, _src in staged_sources:
            dest = target_dir / rel_path
            if dest.is_symlink():
                raise ValueError(f"Refused to overwrite symlink destination: {dest}")
            if dest.is_file():
                bak = backup_dir / rel_path
                bak.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(dest, bak)
                backups[dest] = bak

        for rel_path, src in staged_sources:
            dest = target_dir / rel_path
            tmp = dest.parent / f".{dest.name}.{secrets.token_hex(4)}.tmp"
            temp_files.append(tmp)
            shutil.copy2(src, tmp)
            existed = dest in backups
            replace_fn(tmp, dest)
            temp_files.remove(tmp)
            if existed:
                replaced_existing.append(dest)
            else:
                created_new.append(dest)
    except BaseException as exc:
        rollback_errors: list[str] = []
        for tmp in temp_files:
            try:
                tmp.unlink(missing_ok=True)
            except OSError as rb_exc:
                rollback_errors.append(f"unlink temp {tmp.name}: {rb_exc}")
        for dest in reversed(created_new):
            try:
                dest.unlink(missing_ok=True)
            except OSError as rb_exc:
                rollback_errors.append(f"unlink new {dest.name}: {rb_exc}")
        for dest in reversed(replaced_existing):
            try:
                rollback_replace_fn(backups[dest], dest)
            except OSError as rb_exc:
                rollback_errors.append(f"restore {dest.name}: {rb_exc}")
        for dest_sub in reversed(created_subdirs):
            try:
                dest_sub.rmdir()
            except OSError as rb_exc:
                rollback_errors.append(f"rmdir {dest_sub.name}: {rb_exc}")
        if rollback_errors:
            keep_backup = True
            raise AtomicPublishRollbackError(
                cause=exc,
                rollback_errors=tuple(rollback_errors),
                backup_dir=backup_dir,
            ) from exc
        raise
    finally:
        if not keep_backup:
            shutil.rmtree(backup_dir, ignore_errors=True)
