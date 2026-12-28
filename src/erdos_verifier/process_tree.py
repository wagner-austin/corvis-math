"""Stdlib-only bounded process-tree execution and canonical wall-clock timeout formatting.

Shared by `math_engine.solvers.contracts`, `erdos_verifier.lean_frontend_models`, and
Pydantic-free host scripts (`scripts/host_stmt_ref.py`) so every native Lean command uses
one process-tree killer and one canonical wall-clock expiry wording.
"""

from __future__ import annotations

import contextlib
import os
import re
import resource
import select
import signal
import subprocess
import time
from collections.abc import Callable, Sequence
from pathlib import Path

MAX_CHILD_STREAM_BYTES = 262_144

_WALL_CLOCK_SECONDS_RE = re.compile(
    r"wall_clock budget expired after ([0-9]+(?:\.[0-9]+)?)s\b"
)


def format_wall_clock_timeout(seconds: float) -> str:
    """Format a deterministic human-readable wall-clock expiry message with exact seconds."""
    return f"wall_clock budget expired after {max(0.0, seconds):.3f}s"


def append_wall_clock_timeout_bytes(stderr: bytes, seconds: float) -> bytes:
    """Append a wall-clock expiry notice naming exact seconds to child stderr bytes."""
    notice = format_wall_clock_timeout(seconds).encode("utf-8")
    return stderr + b"\n" + notice if stderr else notice


def parse_wall_clock_timeout_seconds(stderr: str) -> float | None:
    """Extract the last wall-clock limit in seconds from a runner timeout stderr message."""
    matches = list(_WALL_CLOCK_SECONDS_RE.finditer(stderr))
    return float(matches[-1].group(1)) if matches else None


def make_rlimit_preexec(max_memory_mb: int, *, new_session: bool = False) -> Callable[[], None]:
    """Return a child-process `preexec_fn` enforcing `RLIMIT_AS` (and optional `setsid`)."""
    limit_bytes = max_memory_mb * 1024 * 1024

    def _apply() -> None:
        if new_session:
            os.setsid()
        resource.setrlimit(resource.RLIMIT_AS, (limit_bytes, limit_bytes))

    return _apply


def collect_descendant_pids(root_pid: int) -> list[int]:
    """Walk Linux `/proc/<pid>/task/*/children` to find live descendants (best-effort hygiene)."""
    descendants: list[int] = []
    stack = [root_pid]
    while stack:
        cur = stack.pop()
        task_root = Path(f"/proc/{cur}/task")
        if not task_root.is_dir():
            continue
        for task_dir in task_root.iterdir():
            with contextlib.suppress(OSError):
                raw = (task_dir / "children").read_text(encoding="utf-8")
                for tok in raw.split():
                    child = int(tok)
                    descendants.append(child)
                    stack.append(child)
    return descendants


def kill_tree_and_pgid(root_pid: int) -> None:
    """Stop `root_pid`, discover descendants (incl. new sessions), and SIGKILL every PGID/PID.

    Best-effort host-side cleanup complementing hard container/cgroup isolation (`--pids-limit`
    and `docker rm -f`), which remains the authoritative containment boundary.
    """
    own_pgid = os.getpgrp()
    with contextlib.suppress(ProcessLookupError):
        os.killpg(root_pid, signal.SIGSTOP)
    descendants = collect_descendant_pids(root_pid)
    pgids: set[int] = set()
    for pid in descendants:
        with contextlib.suppress(ProcessLookupError):
            pgids.add(os.getpgid(pid))
    pgids.discard(own_pgid)
    for pgid in pgids:
        with contextlib.suppress(ProcessLookupError):
            os.killpg(pgid, signal.SIGKILL)
    for pid in descendants:
        with contextlib.suppress(ProcessLookupError):
            os.kill(pid, signal.SIGKILL)
    with contextlib.suppress(ProcessLookupError):
        os.killpg(root_pid, signal.SIGKILL)


def kill_and_reap_process_group(proc: subprocess.Popen[bytes]) -> None:
    """Terminate an entire child process tree/groups and reap the lead process cleanly."""
    kill_tree_and_pgid(proc.pid)
    if proc.poll() is None:
        proc.wait()


def kill_and_reap_pid_group(pid: int) -> None:
    """Terminate a forked child's entire process tree/groups and reap it cleanly."""
    kill_tree_and_pgid(pid)
    with contextlib.suppress(ChildProcessError):
        os.waitpid(pid, 0)


def run_process_group_bounded_detailed(
    cmd: Sequence[str],
    *,
    timeout_seconds: float,
    max_memory_mb: int | None = None,
    max_stdout_bytes: int = MAX_CHILD_STREAM_BYTES,
    max_stderr_bytes: int = MAX_CHILD_STREAM_BYTES,
    stdin_bytes: bytes | None = None,
    env: dict[str, str] | None = None,
) -> tuple[int, bytes, bytes, bool]:
    """Run one subprocess in its own session with strict wall-clock, memory, and stream caps."""
    if timeout_seconds <= 0.0:
        msg = f"outer per-problem timeout budget exhausted ({format_wall_clock_timeout(0.0)})"
        return 124, b"", msg.encode("utf-8"), False

    stdin_pipe = subprocess.PIPE if stdin_bytes is not None else subprocess.DEVNULL
    if max_memory_mb is not None:
        proc = subprocess.Popen(
            list(cmd), stdin=stdin_pipe, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            env=env, preexec_fn=make_rlimit_preexec(max_memory_mb, new_session=True),
        )
    else:
        proc = subprocess.Popen(
            list(cmd), stdin=stdin_pipe, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            env=env, start_new_session=True,
        )
    assert proc.stdout is not None and proc.stderr is not None
    deadline = time.monotonic() + timeout_seconds
    out_buf = bytearray()
    err_buf = bytearray()
    stdout_fd = proc.stdout.fileno()
    stderr_fd = proc.stderr.fileno()
    open_r: dict[int, tuple[bytearray, int, bytes]] = {
        stdout_fd: (out_buf, max_stdout_bytes, b"stdout cap exceeded"),
        stderr_fd: (err_buf, max_stderr_bytes, b"stderr cap exceeded"),
    }
    stdin_fd: int | None = None
    stdin_view = memoryview(stdin_bytes) if stdin_bytes is not None else memoryview(b"")
    stdin_pos = 0
    if stdin_bytes is not None:
        assert proc.stdin is not None
        stdin_fd = proc.stdin.fileno()
        os.set_blocking(stdin_fd, False)

    def _close_stdin() -> None:
        nonlocal stdin_fd
        if stdin_fd is not None and proc.stdin is not None:
            with contextlib.suppress(OSError):
                proc.stdin.close()
            stdin_fd = None

    try:
        while open_r or stdin_fd is not None:
            rem = deadline - time.monotonic()
            if rem <= 0.0:
                _close_stdin()
                kill_and_reap_process_group(proc)
                err_out = append_wall_clock_timeout_bytes(bytes(err_buf), timeout_seconds)
                return 124, bytes(out_buf), err_out, False
            wlist = [stdin_fd] if stdin_fd is not None else []
            ready_r, ready_w, _ = select.select(list(open_r), wlist, [], min(rem, 0.05))
            if stdin_fd is not None and stdin_fd in ready_w:
                try:
                    written = os.write(stdin_fd, stdin_view[stdin_pos : stdin_pos + 65536])
                    stdin_pos += written
                    if stdin_pos >= len(stdin_view):
                        _close_stdin()
                except BrokenPipeError:
                    _close_stdin()
            for fd in ready_r:
                chunk = os.read(fd, 65536)
                if not chunk:
                    del open_r[fd]
                    continue
                buf, cap, reason = open_r[fd]
                buf.extend(chunk)
                if len(buf) > cap:
                    _close_stdin()
                    kill_and_reap_process_group(proc)
                    return -2, bytes(out_buf[:max_stdout_bytes]), reason, True
        try:
            rc = proc.wait(timeout=max(0.0, deadline - time.monotonic()))
        except subprocess.TimeoutExpired:
            kill_and_reap_process_group(proc)
            err_out = append_wall_clock_timeout_bytes(bytes(err_buf), timeout_seconds)
            return 124, bytes(out_buf), err_out, False
        return rc, bytes(out_buf), bytes(err_buf), False
    finally:
        _close_stdin()
        kill_and_reap_process_group(proc)
        proc.stdout.close()
        proc.stderr.close()
