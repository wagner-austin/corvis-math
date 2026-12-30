from __future__ import annotations

import hashlib
from pathlib import Path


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
