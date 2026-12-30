from __future__ import annotations

import contextlib
import os
import shlex
import signal
import subprocess

DOCKER_HOSTS_ENV = "CORVIS_MATH_DOCKER_HOSTS"
FLEET_DOCKER_HOSTS: frozenset[str] = frozenset()


def configured_docker_hosts() -> frozenset[str]:
    raw = os.environ.get(DOCKER_HOSTS_ENV, "")
    extra = frozenset(h.strip().lower() for h in raw.split(",") if h.strip())
    return FLEET_DOCKER_HOSTS | extra

_CLEANUP_VERIFIED_MARKER = "CLEANUP_VERIFIED_ABSENT"

def validate_docker_host(host: str) -> str:
    lowered = host.strip().lower()
    allowed_docker = configured_docker_hosts() | {"local"}
    if lowered not in allowed_docker:
        raise ValueError(
            f"Host {host!r} is not an allowed execution host "
            f"(allowed: {sorted(allowed_docker)}; "
            f"set {DOCKER_HOSTS_ENV} for remote SSH Docker hosts)."
        )
    return lowered


def verify_remote_container_cleaned(
    host: str,
    job_run_id: str,
    *,
    cleanup_timeout_seconds: float = 15.0,
) -> tuple[bool, str]:
    """Remove job container + run/input dirs and explicitly verify absence (fail-loud)."""
    clean_host = validate_docker_host(host)
    cid = f"erdos-pilot-{job_run_id}"
    if clean_host == "local":
        try:
            subprocess.run(
                ["docker", "rm", "-f", cid],
                capture_output=True,
                text=True,
                check=False,
                timeout=cleanup_timeout_seconds,
            )
            ps_proc = subprocess.run(
                ["docker", "ps", "-a", "-q", "--filter", f"name=^/{cid}$"],
                capture_output=True,
                text=True,
                check=False,
                timeout=cleanup_timeout_seconds,
            )
        except subprocess.TimeoutExpired:
            return False, f"local cleanup verification timed out for {cid}"
        if ps_proc.returncode != 0:
            return (
                False,
                f"local docker ps failed (rc={ps_proc.returncode}): {ps_proc.stderr.strip()[:120]}",
            )
        if ps_proc.stdout.strip():
            return False, f"local container {cid} still present after cleanup"
        return True, f"verified local container {cid} absent"

    q_cid = shlex.quote(cid)
    q_run = shlex.quote(job_run_id)
    remote_cmd = (
        f"docker rm -f {q_cid} >/dev/null 2>&1 || true; "
        f"rm -rf ~/erdos-pilot-runs/{q_run} ~/erdos-pilot-runs/{q_run}-input; "
        f'rem=$(docker ps -a -q --filter "name=^/{cid}$") || exit 4; '
        'if [ -n "$rem" ]; then echo "CONTAINER_PRESENT:$rem" >&2; exit 2; fi; '
        f"if [ -e ~/erdos-pilot-runs/{q_run} ] || [ -e ~/erdos-pilot-runs/{q_run}-input ]; "
        'then echo "RUN_DIR_PRESENT" >&2; exit 3; fi; '
        f"echo {_CLEANUP_VERIFIED_MARKER}"
    )
    try:
        proc = subprocess.run(
            ["ssh", clean_host, remote_cmd],
            capture_output=True,
            text=True,
            check=False,
            timeout=cleanup_timeout_seconds,
        )
    except subprocess.TimeoutExpired:
        return False, f"remote cleanup verification timed out on {clean_host} for {cid}"
    if proc.returncode != 0 or _CLEANUP_VERIFIED_MARKER not in proc.stdout:
        err = (proc.stderr or proc.stdout).strip()[:160]
        return (
            False,
            f"remote cleanup verification failed on {clean_host} (rc={proc.returncode}): {err}",
        )
    return True, f"verified {cid} and run/input dirs absent on {clean_host}"


def run_remote_launcher_bounded(
    cmd: list[str],
    *,
    host: str,
    job_run_id: str,
    timeout_seconds: float,
    cleanup_timeout_seconds: float = 15.0,
) -> tuple[int, str, str, bool, bool, str]:
    """Own the launcher process group and verify remote container/dir absence on timeout.

    Returns `(returncode, stdout, stderr, timed_out, cleanup_verified, cleanup_detail)`.
    """
    proc = subprocess.Popen(
        cmd,
        start_new_session=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    try:
        stdout, stderr = proc.communicate(timeout=timeout_seconds)
        return proc.returncode, stdout, stderr, False, True, "completed within deadline"
    except subprocess.TimeoutExpired:
        with contextlib.suppress(ProcessLookupError):
            os.killpg(proc.pid, signal.SIGKILL)
        proc.communicate()
        ok_clean, detail = verify_remote_container_cleaned(
            host,
            job_run_id,
            cleanup_timeout_seconds=cleanup_timeout_seconds,
        )
        return (124 if ok_clean else 125), "", "", True, ok_clean, detail
