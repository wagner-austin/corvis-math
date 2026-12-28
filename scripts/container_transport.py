"""What a remote container run receives and returns: tree sync, receipts closure, pull-back.

The tree is synced without `audit/`, caches, bulk NDJSON exports and `receipts/`. A run that
reads tracked receipts names them, and only that closure is synced, verified by a SHA-256
manifest on the remote host before the container starts. Pull-back accepts regular files
strictly inside the run's owned writable subdirectory.
"""

from __future__ import annotations

import hashlib
import io
import os
import secrets
import shlex
import shutil
import subprocess
import tarfile
import tempfile
from pathlib import Path

MAX_RECEIPT_CLOSURE_BYTES = 16 * 1024 * 1024


def build_remote_tar_cmd(repo_root: Path, *, include_receipts: bool) -> list[str]:
    """Build SSH sync tar command excluding audit/, caches, bulk NDJSON exports, and receipts/."""
    receipts = [] if include_receipts else ["--exclude=./receipts", "--exclude=receipts"]
    return [
        "tar", "-C", str(repo_root), "--exclude=./audit", "--exclude=audit", "--exclude=./.git",
        "--exclude=.pytest_cache", "--exclude=.mypy_cache", "--exclude=.ruff_cache",
        "--exclude=__pycache__", "--exclude=./campaigns/*/second_kernel_artifacts/*.ndjson",
        "--exclude=campaigns/*/second_kernel_artifacts/*.ndjson", *receipts, "-cf", "-", ".",
    ]


_HASH_CHUNK_BYTES = 1024 * 1024
_SHA256_HEX_LEN = 64


def _manifest_safe_name(rel_file: str) -> str:
    """Refuse names `sha256sum` would escape (backslash, newline, other control characters)."""
    if any(ch == "\\" or ord(ch) < 32 or ord(ch) == 127 for ch in rel_file):
        raise ValueError(f"Receipt dependency name is not manifest-safe: {rel_file!r}")
    return rel_file


def _sha256_of_exact_size(path: Path, size: int) -> str:
    """Hash `path` in bounded chunks, refusing if it no longer holds exactly `size` bytes."""
    digest = hashlib.sha256()
    read = 0
    with path.open("rb") as handle:
        while chunk := handle.read(min(_HASH_CHUNK_BYTES, size - read + 1)):
            read += len(chunk)
            if read > size:
                break
            digest.update(chunk)
    if read != size:
        raise ValueError(f"Receipt dependency changed size while hashed: {path}")
    return digest.hexdigest()


def receipt_closure_manifest(repo_root: Path, rel_paths: tuple[str, ...]) -> str:
    """`sha256sum` manifest of the declared read-only receipts a run reads (files, no links).

    A missing, linked, escaping, unsafely named or oversized closure refuses before anything
    is synced; the size bound is checked from `stat` before any file is read, and each file
    is hashed in bounded chunks against the size it was admitted with.
    """
    base = repo_root.resolve()
    sizes: dict[str, int] = {}
    total = 0
    for rel in rel_paths:
        parts = Path(rel).parts
        if Path(rel).is_absolute() or not parts or parts[0] != "receipts" or ".." in parts:
            raise ValueError(f"Receipt dependency must be relative under receipts/: {rel!r}")
        root = base / rel
        if not root.exists() and not root.is_symlink():
            raise ValueError(f"Declared receipt dependency is missing: {rel}")
        if root.resolve() != root:
            raise ValueError(f"Receipt dependency must not be or pass through a link: {rel}")
        entries = sorted(root.rglob("*")) if root.is_dir() else [root]
        for path in entries:
            if path.is_symlink():
                raise ValueError(f"Receipt dependency must not be or contain a link: {path}")
            if path.is_dir():
                continue
            if not path.is_file():
                raise ValueError(f"Receipt dependency must be a regular non-link file: {path}")
            rel_file = _manifest_safe_name(path.relative_to(base).as_posix())
            if rel_file in sizes:
                continue
            sizes[rel_file] = path.stat().st_size
            total += sizes[rel_file]
            if total > MAX_RECEIPT_CLOSURE_BYTES:
                raise ValueError(
                    f"Receipt closure exceeds {MAX_RECEIPT_CLOSURE_BYTES} bytes at {rel_file}"
                )
    return "".join(
        f"{_sha256_of_exact_size(base / rel, sizes[rel])}  {rel}\n" for rel in sorted(sizes)
    )


def closure_tar_and_check(repo_root: Path, manifest: str) -> tuple[list[str], str]:
    """The tar of exactly the manifest's files and the remote check that verifies them."""
    members = [line[_SHA256_HEX_LEN + 2:] for line in manifest.split("\n") if line]
    check = f"printf %s {shlex.quote(manifest)} | sha256sum --strict --quiet -c -"
    return ["tar", "-C", str(repo_root), "-cf", "-", "--", *members], check


def push_tar(host: str, tar_cmd: list[str], remote_dir: str, *, cleanup: str,
             verify: str = "") -> None:
    """Stream one tar to `remote_dir` on `host`; on any failure remove `cleanup` and raise."""
    tar_proc = subprocess.Popen(tar_cmd, stdout=subprocess.PIPE)
    assert tar_proc.stdout is not None
    check = f' && cd "{remote_dir}" && {verify}' if verify else ""
    ssh = subprocess.run(
        ["ssh", host, f'mkdir -p "{remote_dir}" && tar -C "{remote_dir}" -xf -{check}'],
        stdin=tar_proc.stdout, check=False,
    )
    tar_proc.stdout.close()
    tar_rc = tar_proc.wait()
    if tar_rc != 0 or ssh.returncode != 0:
        subprocess.run(["ssh", host, f"rm -rf {cleanup}"], check=False)
        raise RuntimeError(f"Sync to {host} failed (tar={tar_rc}, ssh={ssh.returncode})")


def extract_scoped_tar_bytes(
    tar_bytes: bytes,
    *,
    repo_root: Path,
    owned_subdir: str,
    ro_protected_files: frozenset[str],
) -> None:
    """Validate every tar member strictly inside `owned_subdir` and publish regular files safely."""
    owned_prefix = Path(owned_subdir)
    resolved_owned = (repo_root / owned_prefix).resolve()
    resolved_owned.mkdir(parents=True, exist_ok=True)

    with (
        tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:*") as tf,
        tempfile.TemporaryDirectory(prefix="erdos-pull-") as stage_tmp,
    ):
        stage_root = Path(stage_tmp)
        staged_files: list[tuple[Path, Path]] = []
        for member in tf.getmembers():
            rel = Path(member.name)
            if rel.is_absolute() or any(p == ".." for p in rel.parts):
                raise ValueError(f"Refused unsafe tar member path: {member.name!r}")
            if member.issym() or member.islnk() or member.isdev():
                raise ValueError(f"Refused link/device tar member: {member.name!r}")
            if not rel.parts or rel.parts[: len(owned_prefix.parts)] != owned_prefix.parts:
                raise ValueError(
                    f"Refused tar member outside owned subdir {owned_subdir!r}: {member.name!r}"
                )
            sub_rel = Path(*rel.parts[len(owned_prefix.parts) :])
            if not sub_rel.parts:
                continue
            sub_posix = sub_rel.as_posix()
            if sub_posix in ro_protected_files:
                continue
            if member.isdir():
                (resolved_owned / sub_rel).mkdir(parents=True, exist_ok=True)
                continue
            if not member.isfile():
                raise ValueError(f"Unsupported non-regular tar member: {member.name!r}")
            extracted = tf.extractfile(member)
            if extracted is None:
                raise ValueError(f"Unreadable tar member payload: {member.name!r}")
            stage_file = stage_root / sub_rel
            stage_file.parent.mkdir(parents=True, exist_ok=True)
            stage_file.write_bytes(extracted.read())
            dest_file = (resolved_owned / sub_rel).resolve()
            if not dest_file.is_relative_to(resolved_owned):
                raise ValueError(f"Pulled file escapes owned subdir: {member.name!r}")
            staged_files.append((stage_file, dest_file))

        for src_file, dest_file in staged_files:
            dest_file.parent.mkdir(parents=True, exist_ok=True)
            tmp_dest = dest_file.with_name(f".{dest_file.name}.{secrets.token_hex(4)}.tmp")
            try:
                shutil.copy2(src_file, tmp_dest)
                os.replace(tmp_dest, dest_file)
            finally:
                tmp_dest.unlink(missing_ok=True)
