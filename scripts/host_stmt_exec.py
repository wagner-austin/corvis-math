"""Stdlib-only bounded subprocess and named-container execution helpers for host_stmt_ref."""

from __future__ import annotations

import io
import secrets
import shlex
import tarfile
import tempfile
from collections.abc import Sequence
from pathlib import Path
from typing import Final

from scripts.host_lean_driver import ensure_src_on_path
from scripts.run_in_container import SSH_KEEPALIVE_ARGS

_DOCKER_HARDEN_FLAGS: Final[tuple[str, ...]] = (
    "--rm", "--init", "--label", "io.corvis.fleet.probe=session",
    "--cap-drop=ALL", "--security-opt=no-new-privileges",
    "--network=none", "--read-only", "--cpus=2", "--memory=4g", "--memory-swap=4g",
)
_MAX_EXPORT_STDOUT_BYTES: Final[int] = 256 * 1024 * 1024


def run_tree_bounded(
    cmd: Sequence[str],
    *,
    timeout_seconds: float,
    env: dict[str, str] | None = None,
    stdin_bytes: bytes | None = None,
) -> tuple[int, bytes, bytes]:
    """Run one subprocess under the shared stdlib process-tree killer (zero Pydantic)."""
    ensure_src_on_path(Path(__file__).resolve().parents[1])
    from erdos_verifier.process_tree import run_process_group_bounded_detailed

    rc, out_b, err_b, _capped = run_process_group_bounded_detailed(
        cmd,
        timeout_seconds=timeout_seconds,
        max_stdout_bytes=_MAX_EXPORT_STDOUT_BYTES,
        stdin_bytes=stdin_bytes,
        env=env,
    )
    return rc, out_b, err_b


def run_pinned_export_container(
    *,
    host: str,
    pinned: str,
    inner_cmd: str,
    timeout_seconds: int,
    purpose: str,
    input_files: Sequence[tuple[str, bytes]] | None = None,
    error_cls: type[RuntimeError],
) -> bytes:
    """Run a pinned export container with explicit name, deadline, and verified cleanup."""
    run_id = f"stmt-ref-{secrets.token_hex(8)}"
    cname = f"erdos-{run_id}"
    remote_dir = f"$HOME/erdos-pilot-runs/{run_id}" if (host != "local" and input_files) else ""
    rc = 1
    out_b = err_b = b""
    try:
        if host == "local":
            extra = ["--name", cname, "--pids-limit=128" if input_files else "--pids-limit=64"]
            if input_files is not None:
                extra.extend(["--tmpfs", "/tmp:rw,nosuid,nodev,exec,size=512m"])
                with tempfile.TemporaryDirectory(prefix="corvis-stmt-ref-") as td:
                    sdir = Path(td)
                    for rel, data in input_files:
                        dst = sdir / rel
                        dst.parent.mkdir(parents=True, exist_ok=True)
                        dst.write_bytes(data)
                    cmd = [
                        "docker", "run", *_DOCKER_HARDEN_FLAGS, *extra,
                        "-v", f"{sdir}:/stmt_in:ro", pinned,
                        "timeout", "--kill-after=5", str(timeout_seconds),
                        "bash", "-lc", inner_cmd,
                    ]
                    rc, out_b, err_b = run_tree_bounded(
                        cmd, timeout_seconds=float(timeout_seconds + 15)
                    )
            else:
                cmd = [
                    "docker", "run", *_DOCKER_HARDEN_FLAGS, *extra,
                    pinned, "timeout", "--kill-after=5", str(timeout_seconds),
                    "bash", "-lc", inner_cmd,
                ]
                rc, out_b, err_b = run_tree_bounded(
                    cmd, timeout_seconds=float(timeout_seconds + 15)
                )
        else:
            stdin_bytes: bytes | None = None
            prep_and_mount = mount_flags = ""
            pids = 64
            q_cname = shlex.quote(cname)
            cleanup_trap = ""
            if input_files is not None:
                pids = 128
                buf = io.BytesIO()
                with tarfile.open(fileobj=buf, mode="w") as tf:
                    for rel, data in input_files:
                        ti = tarfile.TarInfo(name=rel)
                        ti.size = len(data)
                        tf.addfile(ti, io.BytesIO(data))
                stdin_bytes = buf.getvalue()
                cleanup_trap = (
                    f'_d="{remote_dir}"; '
                    'trap \'rm -rf "$_d"\' EXIT; '
                )
                prep_and_mount = 'mkdir -p "$_d"; tar -C "$_d" -xf -; '
                mount_flags = '--tmpfs /tmp:rw,nosuid,nodev,exec,size=512m -v "$_d:/stmt_in:ro" '
            remote_script = (
                f"set -euo pipefail; {cleanup_trap}"
                f'_got="$(docker image inspect --format "{{{{.Id}}}}" {shlex.quote(pinned)})"; '
                f'if [ "$_got" != {shlex.quote(pinned)} ]; then '
                'echo "PINNED_IMAGE_MISMATCH" >&2; exit 3; fi; '
                f"{prep_and_mount}"
                f"docker run --rm --init --name {q_cname} --label io.corvis.fleet.probe=session "
                "--cap-drop=ALL --security-opt=no-new-privileges --network=none --read-only "
                f"--pids-limit={pids} --cpus=2 --memory=4g --memory-swap=4g {mount_flags}"
                f"{shlex.quote(pinned)} timeout --kill-after=5 {timeout_seconds} "
                f"bash -lc {shlex.quote(inner_cmd)}"
            )
            rc, out_b, err_b = run_tree_bounded(
                ["ssh", *SSH_KEEPALIVE_ARGS, host, remote_script],
                stdin_bytes=stdin_bytes,
                timeout_seconds=float(timeout_seconds + 15),
            )
    finally:
        pass
    if rc != 0 or not out_b.strip():
        raise error_cls(
            f"{purpose} failed on {host} (rc={rc}): "
            f"{err_b.decode('utf-8', errors='replace').strip()[:240]}"
        )
    return out_b
