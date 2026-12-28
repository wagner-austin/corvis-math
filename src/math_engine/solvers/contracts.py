"""Strict Pydantic v2 untrusted-producer -> trusted-verifier contracts for solver plugins."""

from __future__ import annotations

import contextlib
import hashlib
import math
import os
import select
import time
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from enum import StrEnum
from pathlib import Path

from pydantic import BaseModel, Field, model_validator

from erdos_verifier.process_tree import (
    MAX_CHILD_STREAM_BYTES as MAX_CHILD_STREAM_BYTES,
)
from erdos_verifier.process_tree import (
    format_wall_clock_timeout,
)
from erdos_verifier.process_tree import (
    kill_and_reap_pid_group as _kill_and_reap_pid_group,
)
from erdos_verifier.process_tree import (
    make_rlimit_preexec as make_rlimit_preexec,
)
from erdos_verifier.process_tree import (
    run_process_group_bounded_detailed as _run_process_group_bounded_detailed,
)
from erdos_verifier.sat_verify import CommandResult, CommandRunner
from math_engine.catalog.models import SolverFamily
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.telemetry import RunTraceSummary

MAX_LEAN4EXPORT_STDOUT_BYTES = 256 * 1024 * 1024


def is_lean4export_command(cmd: Sequence[str]) -> bool:
    """Return True when the executed binary (direct or after `env KEY=VAL...`) is `lean4export`."""
    idx = 0
    if cmd and Path(cmd[0]).name == "env":
        idx = 1
        while idx < len(cmd) and "=" in cmd[idx] and not cmd[idx].startswith("-"):
            idx += 1
    return idx < len(cmd) and Path(cmd[idx]).name == "lean4export"


def compute_payload_sha256(payload_json: str) -> str:
    """Return canonical SHA-256 digest of a SolverInput payload_json string."""
    return hashlib.sha256(payload_json.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class MonotonicBudget:
    """Single monotonic deadline shared across solve, propose, compile, verify, and replay.

    Stores only `(started_monotonic, budget_seconds)` and derives `deadline_monotonic` so
    there is one authoritative non-negative finite duration with zero triple-field drift.
    """

    started_monotonic: float
    budget_seconds: float

    def __post_init__(self) -> None:
        if not math.isfinite(self.started_monotonic):
            raise ValueError(f"started_monotonic must be finite, got {self.started_monotonic}")
        if not math.isfinite(self.budget_seconds) or self.budget_seconds <= 0.0:
            raise ValueError(f"budget_seconds must be finite and > 0, got {self.budget_seconds}")

    @classmethod
    def start(cls, budget_seconds: float) -> MonotonicBudget:
        """Start a fresh monotonic budget window of `budget_seconds`."""
        return cls(started_monotonic=time.monotonic(), budget_seconds=budget_seconds)

    @property
    def deadline_monotonic(self) -> float:
        """Derived absolute monotonic deadline (`started_monotonic + budget_seconds`)."""
        return self.started_monotonic + self.budget_seconds

    def remaining(self) -> float:
        """Return remaining non-negative seconds until the single deadline."""
        return max(0.0, self.deadline_monotonic - time.monotonic())

    def elapsed_ms(self) -> float:
        """Return elapsed monotonic milliseconds since budget start."""
        return round(max(0.0, (time.monotonic() - self.started_monotonic) * 1000.0), 3)

    def exhausted(self) -> bool:
        """Return True iff the single monotonic deadline has been reached or passed."""
        return time.monotonic() >= self.deadline_monotonic


def resolve_budget(req: SolverInput, budget: MonotonicBudget | None) -> MonotonicBudget:
    """Return the caller's shared MonotonicBudget or start one from `req.timeout_seconds`."""
    return budget if budget is not None else MonotonicBudget.start(req.timeout_seconds)


class SolverCapability(StrEnum):
    """Operational role of a solver plugin in screening, proving, or certification."""

    SCREENER = "screener"
    PROVER = "prover"
    CERTIFIER = "certifier"


class ClaimScope(StrEnum):
    """Epistemic scope distinguishing finite witnesses/obstructions from complete theorems."""

    DISCOVERY = "discovery"
    FINITE_WITNESS = "finite_witness"
    CERTIFIED_FINITE_OBSTRUCTION = "certified_finite_obstruction"
    REDUCTION = "reduction"
    COMPLETE_THEOREM = "complete_theorem"


class SolverOutcomeStatus(StrEnum):
    """Explicit per-problem solver status (HTTP success or syntax repair is never VERIFIED)."""

    VERIFIED = "verified"
    REJECTED = "rejected"
    TIMEOUT = "timeout"
    UNSUPPORTED = "unsupported"
    DISPATCHED_INCONCLUSIVE = "dispatched_inconclusive"
    ERROR = "error"


class SolverSpec(BaseModel):
    """Declarative metadata for one built-in solver plugin."""

    model_config = STRICT_CONFIG

    solver_id: str = Field(min_length=1)
    family: SolverFamily
    capability: SolverCapability
    native_tools: tuple[str, ...] = ()
    description: str = Field(min_length=1)


class SolverInput(BaseModel):
    """Strict input packet dispatched to one SolverPlugin."""

    model_config = STRICT_CONFIG

    run_id: str = Field(min_length=1)
    head_sha: str = Field(pattern=r"^[0-9a-f]{40}$")
    problem_key: str = Field(min_length=1)
    statement_summary: str = Field(min_length=1)
    work_dir: str = Field(min_length=1)
    timeout_seconds: float = Field(gt=0.0, default=30.0)
    max_memory_mb: int = Field(ge=64, default=2048)
    payload_json: str = Field(min_length=2)


class SolverResult(BaseModel):
    """Uniform solver receipt enforcing the untrusted-producer -> trusted-verifier boundary."""

    model_config = STRICT_CONFIG

    solver_id: str = Field(min_length=1)
    family: SolverFamily
    capability: SolverCapability
    problem_key: str = Field(min_length=1)
    run_id: str | None = None
    head_sha: str | None = Field(default=None, pattern=r"^[0-9a-f]{40}$")
    payload_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    outcome: SolverOutcomeStatus
    claim_scope: ClaimScope
    producer_claimed_hit: bool
    independently_verified: bool
    verified_receipt_path: str | None = None
    receipt_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    artifact_hashes: dict[str, str] = Field(default_factory=dict)
    detail: str = Field(min_length=1)
    trace: RunTraceSummary | None = None

    @model_validator(mode="after")
    def _enforce_zero_trust_verification(self) -> SolverResult:
        if self.outcome is SolverOutcomeStatus.VERIFIED:
            if not self.independently_verified:
                raise ValueError("VERIFIED SolverResult requires independently_verified=True")
            if self.receipt_sha256 is None or self.verified_receipt_path is None:
                raise ValueError(
                    "VERIFIED SolverResult requires verified_receipt_path and receipt_sha256"
                )
        if self.independently_verified and self.outcome is not SolverOutcomeStatus.VERIFIED:
            raise ValueError("independently_verified=True is only valid with outcome=VERIFIED")
        return self


def run_process_group_bounded(
    cmd: Sequence[str],
    *,
    timeout_seconds: float,
    max_memory_mb: int | None = None,
    max_stdout_bytes: int = MAX_CHILD_STREAM_BYTES,
    max_stderr_bytes: int = MAX_CHILD_STREAM_BYTES,
    stdin_bytes: bytes | None = None,
    env: dict[str, str] | None = None,
) -> tuple[int, bytes, bytes]:
    """Run a child process in its own process group with nonblocking stdin, capped IO & killpg."""
    rc, out_b, err_b, _capped = _run_process_group_bounded_detailed(
        cmd,
        timeout_seconds=timeout_seconds,
        max_memory_mb=max_memory_mb,
        max_stdout_bytes=max_stdout_bytes,
        max_stderr_bytes=max_stderr_bytes,
        stdin_bytes=stdin_bytes,
        env=env,
    )
    return rc, out_b, err_b


def _run_forked_child_body(
    fn: Callable[[], bytes],
    write_fd: int,
    max_memory_mb: int | None,
) -> int:
    try:
        os.setsid()
        if max_memory_mb is not None:
            make_rlimit_preexec(max_memory_mb, new_session=False)()
        payload = fn()
        view = memoryview(payload)
        pos = 0
        while pos < len(view):
            pos += os.write(write_fd, view[pos:])
        return 0
    except BaseException as exc:
        err_msg = f"ERR:{type(exc).__name__}:{exc}".encode("utf-8", errors="replace")[:4096]
        with contextlib.suppress(OSError):
            os.write(write_fd, err_msg)
        return 1
    finally:
        with contextlib.suppress(OSError):
            os.close(write_fd)


def run_callable_in_process_group(
    fn: Callable[[], bytes],
    *,
    timeout_seconds: float,
    max_memory_mb: int | None = None,
    max_output_bytes: int = MAX_CHILD_STREAM_BYTES,
) -> bytes:
    """Execute a Python callback inside a killable forked process group with hard wall deadline.

    Guarantees the forked child ALWAYS terminates via `os._exit` (never escaping into parent
    exception handlers), transports child errors with non-zero exit status, and kills + reaps
    the entire child process group before raising `TimeoutError` on timeout.
    """
    if timeout_seconds <= 0.0:
        raise TimeoutError("outer per-problem timeout budget exhausted")
    read_fd, write_fd = os.pipe()
    pid = os.fork()
    if pid == 0:
        code = 1
        try:
            os.close(read_fd)
            code = _run_forked_child_body(fn, write_fd, max_memory_mb)
        finally:
            os._exit(code)

    os.close(write_fd)
    deadline = time.monotonic() + timeout_seconds
    buf = bytearray()
    try:
        while True:
            rem = deadline - time.monotonic()
            if rem <= 0.0:
                _kill_and_reap_pid_group(pid)
                raise TimeoutError(f"Callback timed out after {timeout_seconds}s")
            ready, _, _ = select.select([read_fd], [], [], min(rem, 0.05))
            if not ready:
                continue
            chunk = os.read(read_fd, 8192)
            if not chunk:
                break
            buf.extend(chunk)
            if len(buf) > max_output_bytes:
                _kill_and_reap_pid_group(pid)
                raise RuntimeError("Callback output exceeded cap")
        while True:
            done_pid, status = os.waitpid(pid, os.WNOHANG)
            if done_pid == pid:
                break
            rem_w = deadline - time.monotonic()
            if rem_w <= 0.0:
                _kill_and_reap_pid_group(pid)
                raise TimeoutError(f"Callback child hung after pipe EOF past {timeout_seconds}s")
            time.sleep(min(rem_w, 0.01))
        if not os.WIFEXITED(status) or os.WEXITSTATUS(status) != 0:
            err_detail = bytes(buf).decode("utf-8", errors="replace")[:200]
            raise RuntimeError(
                f"Callback child exited abnormally (status={status}): {err_detail}"
            )
        return bytes(buf)
    finally:
        with contextlib.suppress(OSError):
            os.close(read_fd)
        _kill_and_reap_pid_group(pid)


def make_deadline_command_runner(
    deadline: float, *, max_memory_mb: int | None = None
) -> CommandRunner:
    """Return a CommandRunner sharing one outer deadline, process-group killpg, & stream bounds.

    Grants the canonical bounded `MAX_LEAN4EXPORT_STDOUT_BYTES` (256 MiB) stdout allowance strictly
    when executing `lean4export` (covering Mathlib and Duper/Auto reflective exports), while keeping
    `MAX_CHILD_STREAM_BYTES` (256 KiB) for all other commands and all stderr streams.
    """

    def _run(cmd: Sequence[str]) -> CommandResult:
        remaining = deadline - time.monotonic()
        if remaining <= 0.0:
            msg = f"outer per-problem timeout budget exhausted ({format_wall_clock_timeout(0.0)})"
            return CommandResult(124, "", msg)
        stdout_cap = (
            MAX_LEAN4EXPORT_STDOUT_BYTES
            if is_lean4export_command(cmd)
            else MAX_CHILD_STREAM_BYTES
        )
        rc, out_b, err_b, capped = _run_process_group_bounded_detailed(
            cmd,
            timeout_seconds=remaining,
            max_memory_mb=max_memory_mb,
            max_stdout_bytes=stdout_cap,
            max_stderr_bytes=MAX_CHILD_STREAM_BYTES,
        )
        return CommandResult(
            rc,
            out_b.decode("utf-8", errors="replace"),
            err_b.decode("utf-8", errors="replace"),
            output_capped=capped,
        )

    return _run
