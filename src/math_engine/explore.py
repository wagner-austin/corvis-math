"""Bounded offline exploration lane producing provenance-only receipts under campaigns/<key>/.

Exploration receipts establish execution provenance (script/input hashes, git revision, argv,
stdout/stderr, exit code, image digest, and budgets) and NEVER certify mathematical theorems,
asymptotic bounds, or novelty. Failed, timed-out, or truncated runs are rejected on verification.
"""

from __future__ import annotations

import json
import os
import re
import secrets
import shutil
import socket
import sys
import time
from collections.abc import Sequence
from datetime import UTC, datetime
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, Field, model_validator

from erdos_verifier.lock import compute_bytes_sha256
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.solvers.contracts import MAX_CHILD_STREAM_BYTES, run_process_group_bounded
from math_engine.solvers.image_digest import resolve_runtime_image_digest

SAFE_TOKEN_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_.-]{0,127}$")
HEX40_RE = re.compile(r"^[0-9a-f]{40}$")
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
DIGEST_RE = re.compile(r"^sha256:[0-9a-f]{64}$")


class ExploreVerificationError(ValueError):
    """Raised when an exploration receipt fails provenance, completeness, or integrity checks."""


class ExploreInputFile(BaseModel):
    """Immutable hash record for one read-only input file provided to an exploration run."""

    model_config = STRICT_CONFIG

    rel_path: str = Field(min_length=1)
    sha256: str = Field(pattern=HEX64_RE.pattern)
    size_bytes: int = Field(ge=0)


class ExploreReceipt(BaseModel):
    """Provenance-only receipt for one bounded offline exploration run."""

    model_config = STRICT_CONFIG

    schema_version: Literal[1] = 1
    provenance_only: Literal[True] = True
    certifies_mathematics: Literal[False] = False
    problem_key: str = Field(pattern=SAFE_TOKEN_RE.pattern)
    run_id: str = Field(pattern=SAFE_TOKEN_RE.pattern)
    recorded_utc: str = Field(min_length=1)
    host: str = Field(min_length=1)
    image_digest: str = Field(pattern=DIGEST_RE.pattern)
    git_revision: str = Field(pattern=HEX40_RE.pattern)
    git_dirty: bool
    git_dirty_diff_sha256: str | None = Field(default=None, pattern=HEX64_RE.pattern)
    script_rel_path: str = Field(min_length=1)
    script_original_name: str = Field(min_length=1)
    script_sha256: str = Field(pattern=HEX64_RE.pattern)
    input_files: tuple[ExploreInputFile, ...] = ()
    argv: tuple[str, ...] = ()
    timeout_seconds: float = Field(gt=0.0)
    max_memory_mb: int = Field(ge=64)
    exit_code: int
    timed_out: bool
    succeeded: bool
    status: Literal["completed", "failed", "timed_out"]
    elapsed_ms: float = Field(ge=0.0)
    stdout_rel_path: str = Field(min_length=1)
    stdout_sha256: str = Field(pattern=HEX64_RE.pattern)
    stdout_bytes: int = Field(ge=0)
    stdout_truncated: bool
    stderr_rel_path: str = Field(min_length=1)
    stderr_sha256: str = Field(pattern=HEX64_RE.pattern)
    stderr_bytes: int = Field(ge=0)
    stderr_truncated: bool
    receipt_sha256: str = Field(pattern=HEX64_RE.pattern)

    @model_validator(mode="after")
    def _enforce_consistency(self) -> ExploreReceipt:
        expected_ok = (
            self.exit_code == 0
            and not self.timed_out
            and not self.stdout_truncated
            and not self.stderr_truncated
        )
        if self.succeeded != expected_ok:
            raise ValueError(
                f"succeeded={self.succeeded} contradicts exit/timeout/truncation state"
            )
        expected_status: Literal["completed", "failed", "timed_out"] = (
            "timed_out" if self.timed_out else ("completed" if self.succeeded else "failed")
        )
        if self.status != expected_status:
            raise ValueError(f"status={self.status!r} does not match expected {expected_status!r}")
        if self.git_dirty and self.git_dirty_diff_sha256 is None:
            raise ValueError("git_dirty=True requires git_dirty_diff_sha256")
        if not self.git_dirty and self.git_dirty_diff_sha256 is not None:
            raise ValueError("git_dirty=False forbids git_dirty_diff_sha256")
        return self


def _canonical_receipt_sha256(receipt: ExploreReceipt) -> str:
    payload = receipt.model_dump(mode="json", exclude={"receipt_sha256"})
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return compute_bytes_sha256(canonical)


def _validate_safe_rel_path(raw: str, base_dir: Path) -> Path:
    rel = Path(raw)
    if rel.is_absolute() or not rel.parts or any(p in {".", ".."} for p in rel.parts):
        raise ExploreVerificationError(f"Unsafe relative artifact path: {raw!r}")
    cur = base_dir.resolve()
    for part in rel.parts:
        cur = cur / part
        if cur.is_symlink():
            raise ExploreVerificationError(f"Artifact path traverses symlink: {cur}")
    return cur


def _stage_inputs(input_dir: Path, dest_dir: Path) -> tuple[ExploreInputFile, ...]:
    if input_dir.is_symlink() or not input_dir.is_dir():
        raise ValueError(f"input_dir must be a real non-symlink directory: {input_dir}")
    resolved_src = input_dir.resolve()
    records: list[ExploreInputFile] = []
    dest_dir.mkdir(parents=True, exist_ok=True)
    for item in sorted(resolved_src.rglob("*")):
        if item.is_symlink():
            raise ValueError(f"input_dir may not contain symlinks: {item}")
        if item.is_file():
            rel = item.relative_to(resolved_src)
            target = dest_dir / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            data = item.read_bytes()
            target.write_bytes(data)
            records.append(
                ExploreInputFile(
                    rel_path=f"inputs/{rel.as_posix()}",
                    sha256=compute_bytes_sha256(data),
                    size_bytes=len(data),
                )
            )
    return tuple(records)


def run_bounded_exploration(
    *,
    problem_key: str,
    script_path: Path,
    out_root: Path,
    git_revision: str,
    git_dirty: bool = False,
    git_dirty_diff_sha256: str | None = None,
    run_id: str | None = None,
    input_dir: Path | None = None,
    script_args: Sequence[str] = (),
    timeout_seconds: float = 120.0,
    max_memory_mb: int = 2048,
    max_stream_bytes: int = MAX_CHILD_STREAM_BYTES,
    expected_image_digest: str | None = None,
    host: str | None = None,
) -> tuple[ExploreReceipt, Path]:
    """Execute one bounded exploration script offline and write its provenance-only receipt."""
    if not SAFE_TOKEN_RE.fullmatch(problem_key) or problem_key in {".", ".."}:
        raise ValueError(f"Invalid problem_key {problem_key!r}")
    active_run_id = run_id if run_id is not None else f"exp-{secrets.token_hex(4)}"
    if not SAFE_TOKEN_RE.fullmatch(active_run_id) or active_run_id in {".", ".."}:
        raise ValueError(f"Invalid run_id {active_run_id!r}")
    if script_path.is_symlink() or not script_path.is_file():
        raise ValueError(f"script_path must be a regular non-symlink file: {script_path}")
    if max_stream_bytes < 1:
        raise ValueError(f"max_stream_bytes must be >= 1, got {max_stream_bytes}")
    if expected_image_digest is not None and not DIGEST_RE.fullmatch(expected_image_digest):
        raise ValueError(
            "expected_image_digest must match sha256:<64-hex>, "
            f"got {expected_image_digest!r}"
        )

    active_digest, digest_ok, digest_detail = resolve_runtime_image_digest(
        expected_image_digest=expected_image_digest,
        require_image_digest=True,
    )
    if not digest_ok or active_digest is None:
        raise ValueError(f"Pinned runtime image digest check failed: {digest_detail}")
    resolved_digest = active_digest
    resolved_host = host or os.environ.get("ERDOS_HOST_NAME") or socket.gethostname()

    run_dir = out_root / active_run_id
    if run_dir.is_symlink() or (
        run_dir.exists() and (not run_dir.is_dir() or any(run_dir.iterdir()))
    ):
        raise FileExistsError(f"Explore run_id directory already exists (immutable): {run_dir}")
    run_dir.mkdir(parents=True, exist_ok=True)
    copied_script = run_dir / "script.py"
    script_bytes = script_path.read_bytes()
    copied_script.write_bytes(script_bytes)
    script_sha = compute_bytes_sha256(script_bytes)

    input_records: tuple[ExploreInputFile, ...] = ()
    child_env = dict(os.environ)
    child_env["PYTHONDONTWRITEBYTECODE"] = "1"
    if input_dir is not None:
        staged_inputs = run_dir / "inputs"
        input_records = _stage_inputs(input_dir, staged_inputs)
        child_env["ERDOS_EXPLORE_INPUT_DIR"] = str(staged_inputs.resolve())

    argv_tuple = tuple(script_args)
    t0 = time.monotonic()
    rc, out_raw, err_raw = run_process_group_bounded(
        [sys.executable, str(copied_script), *argv_tuple],
        timeout_seconds=timeout_seconds,
        max_memory_mb=max_memory_mb,
        max_stdout_bytes=max_stream_bytes + 1,
        max_stderr_bytes=max_stream_bytes + 1,
        env=child_env,
    )
    elapsed_ms = round(max(0.0, (time.monotonic() - t0) * 1000.0), 3)

    stdout_truncated = len(out_raw) > max_stream_bytes
    stderr_truncated = len(err_raw) > max_stream_bytes
    out_bytes = out_raw[:max_stream_bytes]
    err_bytes = err_raw[:max_stream_bytes]
    timed_out = rc == 124
    succeeded = rc == 0 and not timed_out and not stdout_truncated and not stderr_truncated
    status: Literal["completed", "failed", "timed_out"] = (
        "timed_out" if timed_out else ("completed" if succeeded else "failed")
    )

    stdout_path = run_dir / "stdout.txt"
    stderr_path = run_dir / "stderr.txt"
    stdout_path.write_bytes(out_bytes)
    stderr_path.write_bytes(err_bytes)

    placeholder = ExploreReceipt(
        problem_key=problem_key,
        run_id=active_run_id,
        recorded_utc=datetime.now(UTC).isoformat(),
        host=resolved_host,
        image_digest=resolved_digest,
        git_revision=git_revision,
        git_dirty=git_dirty,
        git_dirty_diff_sha256=git_dirty_diff_sha256,
        script_rel_path="script.py",
        script_original_name=script_path.name,
        script_sha256=script_sha,
        input_files=input_records,
        argv=argv_tuple,
        timeout_seconds=timeout_seconds,
        max_memory_mb=max_memory_mb,
        exit_code=rc,
        timed_out=timed_out,
        succeeded=succeeded,
        status=status,
        elapsed_ms=elapsed_ms,
        stdout_rel_path="stdout.txt",
        stdout_sha256=compute_bytes_sha256(out_bytes),
        stdout_bytes=len(out_bytes),
        stdout_truncated=stdout_truncated,
        stderr_rel_path="stderr.txt",
        stderr_sha256=compute_bytes_sha256(err_bytes),
        stderr_bytes=len(err_bytes),
        stderr_truncated=stderr_truncated,
        receipt_sha256="0" * 64,
    )
    final_receipt = placeholder.model_copy(
        update={"receipt_sha256": _canonical_receipt_sha256(placeholder)}
    )
    receipt_path = run_dir / "explore_receipt.json"
    tmp_receipt = run_dir / f".explore_receipt.{secrets.token_hex(4)}.tmp"
    tmp_receipt.write_text(final_receipt.model_dump_json(indent=2) + "\n", encoding="utf-8")
    shutil.move(str(tmp_receipt), str(receipt_path))
    return final_receipt, receipt_path


def verify_explore_receipt_on_disk(receipt_path: Path) -> ExploreReceipt:
    """Verify an exploration receipt's integrity; reject failed, timed-out, or partial runs."""
    if receipt_path.is_symlink() or not receipt_path.is_file():
        raise ExploreVerificationError(f"Explore receipt missing or symlink: {receipt_path}")
    try:
        receipt = ExploreReceipt.model_validate_json(receipt_path.read_text(encoding="utf-8"))
    except ValueError as exc:
        raise ExploreVerificationError(
            f"Malformed ExploreReceipt at {receipt_path}: {exc}"
        ) from exc

    expected_sha = _canonical_receipt_sha256(receipt)
    if receipt.receipt_sha256 != expected_sha:
        raise ExploreVerificationError(
            f"ExploreReceipt hash mismatch: recorded={receipt.receipt_sha256} != {expected_sha}"
        )
    if not receipt.succeeded or receipt.status != "completed":
        raise ExploreVerificationError(
            f"Exploration run did not complete cleanly (status={receipt.status}, "
            f"exit_code={receipt.exit_code}, timed_out={receipt.timed_out}, "
            f"stdout_truncated={receipt.stdout_truncated}, "
            f"stderr_truncated={receipt.stderr_truncated})"
        )

    run_dir = receipt_path.parent
    script_file = _validate_safe_rel_path(receipt.script_rel_path, run_dir)
    if (
        not script_file.is_file()
        or compute_bytes_sha256(script_file.read_bytes()) != receipt.script_sha256
    ):
        raise ExploreVerificationError(f"Script artifact missing or hash mismatch: {script_file}")

    stdout_file = _validate_safe_rel_path(receipt.stdout_rel_path, run_dir)
    if not stdout_file.is_file():
        raise ExploreVerificationError(f"Stdout artifact missing: {stdout_file}")
    out_bytes = stdout_file.read_bytes()
    if (
        len(out_bytes) != receipt.stdout_bytes
        or compute_bytes_sha256(out_bytes) != receipt.stdout_sha256
    ):
        raise ExploreVerificationError(f"Stdout artifact hash/size mismatch: {stdout_file}")

    stderr_file = _validate_safe_rel_path(receipt.stderr_rel_path, run_dir)
    if not stderr_file.is_file():
        raise ExploreVerificationError(f"Stderr artifact missing: {stderr_file}")
    err_bytes = stderr_file.read_bytes()
    if (
        len(err_bytes) != receipt.stderr_bytes
        or compute_bytes_sha256(err_bytes) != receipt.stderr_sha256
    ):
        raise ExploreVerificationError(f"Stderr artifact hash/size mismatch: {stderr_file}")

    for inp in receipt.input_files:
        inp_file = _validate_safe_rel_path(inp.rel_path, run_dir)
        if not inp_file.is_file():
            raise ExploreVerificationError(f"Input artifact missing: {inp_file}")
        inp_bytes = inp_file.read_bytes()
        if len(inp_bytes) != inp.size_bytes or compute_bytes_sha256(inp_bytes) != inp.sha256:
            raise ExploreVerificationError(f"Input artifact hash/size mismatch: {inp_file}")

    return receipt
