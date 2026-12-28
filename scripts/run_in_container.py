"""Run corvis-math checks and verifications inside isolated offline Docker containers.

Enforces:
- Single canonical host policy from `math_engine.batch_encodings` (local Docker execution
  by default, with optional SSH Docker hosts configured via `CORVIS_MATH_DOCKER_HOSTS`).
- Per-run unique directory (`~/erdos-pilot-runs/<run-id>`) eliminating AGY/Codex collisions.
- Never syncs or mounts `audit/` writable (reserved exclusively for independent Codex verifiers).
- Strict POSIX `shlex.quote` command construction, validated identifiers, `--cap-drop=ALL`,
  `--security-opt=no-new-privileges`, unprivileged UID/GID, `--network=none`, `--read-only`,
  resolved immutable image digest execution, scoped writable mounts restricted to
  `campaigns/<slug>` or `receipts`, member-validated atomic pull-back restricted strictly to
  the owned `writable_subdir`, and cleanup on exit.
- Remote runs receive tracked receipts only as a declared, manifest-verified closure.
- One tag per image: a rebuilt verifier gets a new tag, never an old one, and a run that
  replays a retained receipt names the exact image id the receipt pins (`--image-digest`),
  which must already be on the host: a malformed id is a usage error (ERDOS_IMAGE_INVALID)
  and an absent one exits IMAGE_UNAVAILABLE_EXIT (ERDOS_IMAGE_UNAVAILABLE), nothing run.
"""

from __future__ import annotations

import argparse
import contextlib
import math
import os
import re
import secrets
import shlex
import shutil
import socket
import subprocess
import sys
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import Final

# Run as `python3 scripts/run_in_container.py`, repo root and `src/` must be importable.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

from math_engine.batch_encodings import (
    FLEET_DOCKER_HOSTS as FLEET_DOCKER_HOSTS,
)
from math_engine.batch_encodings import (
    configured_docker_hosts,
)
from math_engine.batch_encodings import (
    validate_docker_host as validate_docker_host,
)
from scripts.container_rehydrate import (
    SEGMENT_RE as SEGMENT_RE,
)
from scripts.container_rehydrate import (
    ScratchIsolationError,
    acquire_campaign_host_lock,
    commit_rehydrated_export_only,
    extract_rehydrate_tar_and_commit,
    is_host_lock_held_by_launcher,
    read_expected_rehydrate_target,
    snapshot_regular_file_hashes,
)
from scripts.container_rehydrate import (
    collect_ro_statement_files as collect_ro_statement_files,
)
from scripts.container_rehydrate import (
    validate_writable_subdir as validate_writable_subdir,
)
from scripts.container_transport import (
    build_remote_tar_cmd,
    closure_tar_and_check,
    extract_scoped_tar_bytes,
    push_tar,
    receipt_closure_manifest,
)

_collect_ro_statement_files = collect_ro_statement_files

# The image whose /opt/venv is synced from uv.lock (with pytest-xdist).
# Earlier images keep their own tags (erdos-pilot-verifier:v4.33.1 and
# erdos-pilot-verifier:v4.33.1-uv), which retained receipts pin and replay under through
# --image-digest. When the pinned Lean version changes, whoever changes it replays the archived
# campaign locks once by hand with the existing verification command.
IMAGE_TAG = "erdos-pilot-verifier:v4.33.1-httpx"
GRAPH_TOOL_IMAGE_TAGS: Final[dict[str, str]] = {
    "lrat": "erdos-pilot-verifier:v4.33.1-lrat",
    "leansms": "erdos-pilot-verifier:v4.33.1-leansms",
    "flag": "erdos-pilot-verifier:v4.33.1-flag",
}
REPO_ROOT = Path(__file__).resolve().parent.parent
RUN_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_-]{0,63}$")
MEMORY_SPEC_RE = re.compile(r"^[1-9][0-9]*[kmgKMG]?$")
DIGEST_RE = re.compile(r"^sha256:[0-9a-f]{64}$")
SSH_KEEPALIVE_ARGS: tuple[str, ...] = (
    "-o",
    "ServerAliveInterval=15",
    "-o",
    "ServerAliveCountMax=3",
    "-o",
    "ConnectTimeout=15",
)
TRANSPORT_FAILED_EXIT = 125


class ContainerTransportError(RuntimeError):
    """Raised when SSH or remote transport fails before/during container execution."""


def validate_timeout_seconds(timeout_seconds: int) -> int:
    """Require a positive integer wall-clock timeout in seconds."""
    if (
        isinstance(timeout_seconds, bool)
        or not isinstance(timeout_seconds, int)
        or timeout_seconds < 1
    ):
        raise ValueError(f"Invalid timeout_seconds {timeout_seconds!r}: must be integer >= 1")
    return timeout_seconds


def run_docker_cmd(
    *,
    cmd: list[str],
    host: str,
    container_name: str,
    on_completed: Callable[[int], None] | None = None,
    remote_cleanup: str | None = None,
) -> int:
    """Run one local or remote `docker run --rm --init` command and clean remote staging dirs."""
    cleanup_remote = False
    try:
        proc = subprocess.run(cmd, check=False)
        if host != "local" and proc.returncode == 255:
            raise ContainerTransportError(
                f"SSH transport to {host} failed for {container_name} (rc=255)"
            )
        if on_completed is not None:
            on_completed(proc.returncode)
        cleanup_remote = True
        return proc.returncode
    finally:
        if host != "local" and remote_cleanup:
            if cleanup_remote:
                subprocess.run(
                    ["ssh", *SSH_KEEPALIVE_ARGS, host, f"rm -rf {remote_cleanup}"],
                    capture_output=True,
                    check=False,
                )
            else:
                print(
                    f"Preserving remote run directory on {host} after failed copy/transport: "
                    f"{remote_cleanup}",
                    file=sys.stderr,
                )


def build_remote_docker_command(
    *,
    container_name: str,
    image_ref: str,
    inner_cmd: str,
    cpus: str,
    memory: str,
    pids_limit: int,
    timeout_seconds: int,
    remote_root: str,
    host: str,
    prep_writable: str = "",
    extra_mounts: str = "",
    tmpfs_size: str = "1024m",
    cidfile_path: str | None = None,
) -> str:
    """Build a plain `docker run --rm --init` shell command with inner `timeout --kill-after=5`."""
    cid_flag = f' --cidfile "{cidfile_path}"' if cidfile_path is not None else ""
    return (
        f"{prep_writable}"
        'uflags=""; '
        'if ! docker info --format "{{.SecurityOptions}}" 2>/dev/null | '
        'grep -q "name=rootless"; then uflags="--user $(id -u):$(id -g)"; fi; '
        f"docker run --rm --init --name {shlex.quote(container_name)}{cid_flag} "
        "--label io.corvis.fleet.probe=session $uflags "
        "--cap-drop=ALL --security-opt=no-new-privileges "
        "--network=none --read-only "
        f"--tmpfs /tmp:rw,nosuid,nodev,exec,size={shlex.quote(tmpfs_size)} "
        f"--pids-limit={pids_limit} --cpus={shlex.quote(cpus)} "
        f"--memory={shlex.quote(memory)} --memory-swap={shlex.quote(memory)} "
        f"-e HOME=/tmp -e ERDOS_IMAGE_DIGEST={shlex.quote(image_ref)} "
        f"-e ERDOS_HOST_NAME={shlex.quote(host)} "
        f'-v "{remote_root}:/workspace:ro"{extra_mounts} '
        f"-w /workspace {shlex.quote(image_ref)} "
        f"timeout --kill-after=5 {timeout_seconds} bash -lc {shlex.quote(inner_cmd)}"
    )


def validate_local_runtime_host(hostname: str | None = None) -> str:
    raw = hostname if hostname is not None else socket.gethostname()
    short = raw.strip().split(".")[0].lower()
    configured = configured_docker_hosts()
    if not short or (configured and short not in configured):
        raise ValueError(
            f"Local runtime host {raw!r} is not an allowed local Docker host "
            f"(allowed: {sorted(configured)})."
        )
    return short


def validate_resource_budgets(*, cpus: str, memory: str, pids_limit: int) -> None:
    """Require positive finite CPU, memory, and PID limits before launching a container."""
    try:
        cpu_val = float(cpus)
    except ValueError as exc:
        raise ValueError(f"Invalid cpus budget {cpus!r}: must be a positive number") from exc
    if not math.isfinite(cpu_val) or cpu_val <= 0.0:
        raise ValueError(f"Invalid cpus budget {cpus!r}: must be finite and > 0")
    if not MEMORY_SPEC_RE.fullmatch(memory):
        raise ValueError(f"Invalid memory budget {memory!r}: must match {MEMORY_SPEC_RE.pattern}")
    if pids_limit < 1:
        raise ValueError(f"Invalid pids_limit {pids_limit!r}: must be >= 1")


def validate_run_id(run_id: str) -> str:
    """Validate container/directory run identifier against strict safe token syntax."""
    if not RUN_ID_RE.fullmatch(run_id):
        raise ValueError(f"Invalid run_id {run_id!r}: must match {RUN_ID_RE.pattern}")
    return run_id


def _new_run_id(prefix: str = "run") -> str:
    return f"{prefix}-{secrets.token_hex(8)}"


def _is_local_docker_rootless() -> bool:
    """Return True when the local Docker daemon runs rootless (e.g. fleet execdocker)."""
    proc = subprocess.run(
        ["docker", "info", "--format", "{{.SecurityOptions}}"],
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.returncode == 0 and "name=rootless" in proc.stdout


#: The command line's exit status when the image a run names is not on its host.
IMAGE_UNAVAILABLE_EXIT = 3


class ImageInvalidError(ValueError):
    """A run named an image that is neither the pinned tag nor an exact sha256 image id."""


class ImageUnavailableError(RuntimeError):
    """The image a run names is not on the Docker host that would run it; nothing ran."""


def validate_image(image: str) -> str:
    allowed_tags = (IMAGE_TAG, *GRAPH_TOOL_IMAGE_TAGS.values())
    if image not in allowed_tags and not DIGEST_RE.fullmatch(image):
        raise ImageInvalidError(
            f"ERDOS_IMAGE_INVALID: {image!r} is neither a pinned tag {allowed_tags!r} "
            "nor a sha256:<64 hex> image id; nothing ran. A replay passes the id its "
            "manifest entry pins: make -s export-pin TARGET=<target_id>."
        )
    return image


def _image_arg(value: str) -> str:
    """--image-digest's argparse type: validate_image's rule, refused as a usage error."""
    try:
        return validate_image(value)
    except ImageInvalidError as exc:
        raise argparse.ArgumentTypeError(str(exc)) from exc


def _checked_image_id(image: str, where: str, proc: subprocess.CompletedProcess[str]) -> str:
    """Return the image id `docker image inspect` printed, refusing absence or another id."""
    digest = proc.stdout.strip()
    if (
        proc.returncode != 0
        or not DIGEST_RE.fullmatch(digest)
        or (DIGEST_RE.fullmatch(image) is not None and digest != image)
    ):
        raise ImageUnavailableError(
            f"ERDOS_IMAGE_UNAVAILABLE: {image} is not on {where} (rc={proc.returncode}, "
            f"out={digest!r}, err={proc.stderr.strip()!r}); nothing ran. Load the image that "
            "holds it there (docker save where it is, docker load on that host) or run on a "
            "host that holds it: a run never falls back to another image."
        )
    return digest


def _resolve_local_image_digest(image: str) -> str:
    """Resolve the run's image to its immutable sha256 id on the local daemon (fail closed)."""
    proc = subprocess.run(
        ["docker", "image", "inspect", image, "--format", "{{.Id}}"],
        capture_output=True,
        text=True,
        check=False,
    )
    return _checked_image_id(image, "the local Docker daemon", proc)


def _resolve_remote_image_digest(host: str, image: str) -> str:
    """Resolve the run's image to its sha256 id on `host` before anything is sent there."""
    proc = subprocess.run(
        ["ssh", host, f"docker image inspect {shlex.quote(image)} --format '{{{{.Id}}}}'"],
        capture_output=True,
        text=True,
        check=False,
    )
    return _checked_image_id(image, host, proc)


def run_in_container(
    *,
    host: str,
    inner_cmd: str,
    cpus: str = "4",
    memory: str = "8g",
    pids_limit: int = 256,
    timeout_seconds: int = 300,
    pull_receipts: bool = False,
    pull_on_failure: bool = False,
    writable_subdir: str | None = None,
    rehydrate_export: bool = False,
    ro_input_dir: Path | None = None,
    run_id: str | None = None,
    receipt_paths: tuple[str, ...] = (),
    image: str = IMAGE_TAG,
) -> int:
    """Sync workspace (excluding audit/) into a per-run isolated `--network=none` container."""
    closure = receipt_closure_manifest(REPO_ROOT, receipt_paths) if receipt_paths else ""
    validate_docker_host(host)
    validate_image(image)
    validate_resource_budgets(cpus=cpus, memory=memory, pids_limit=pids_limit)
    validate_timeout_seconds(timeout_seconds)
    clean_sub = (
        validate_writable_subdir(writable_subdir, REPO_ROOT, rehydrate_export=rehydrate_export)
        if writable_subdir is not None
        else None
    )
    if pull_receipts and clean_sub is None:
        raise ValueError("--pull-receipts requires an explicit --writable-subdir scope")
    if pull_on_failure:
        sub_parts = Path(clean_sub).parts if clean_sub is not None else ()
        is_campaign_leaf = (
            len(sub_parts) == 4
            and sub_parts[0] == "campaigns"
            and sub_parts[2] in {"explore", "solve"}
        )
        if not pull_receipts or not is_campaign_leaf:
            raise ValueError(
                "--pull-on-failure is restricted to campaigns/<slug>/{explore,solve}/<id>"
            )
    campaign_rehydrate = (
        rehydrate_export
        and clean_sub is not None
        and len(Path(clean_sub).parts) == 2
        and Path(clean_sub).parts[0] == "campaigns"
    )
    resolved_input: Path | None = None
    if ro_input_dir is not None:
        if ro_input_dir.is_symlink() or not ro_input_dir.is_dir():
            raise ValueError(f"ro_input_dir must be a real non-symlink directory: {ro_input_dir}")
        resolved_input = ro_input_dir.resolve()
    active_run_id = validate_run_id(run_id) if run_id is not None else _new_run_id()
    container_name = f"erdos-{active_run_id}"

    lock_ctx: contextlib.AbstractContextManager[None] = contextlib.nullcontext()
    if campaign_rehydrate:
        assert clean_sub is not None
        live_cdir = (REPO_ROOT / clean_sub).resolve()
        lock_ctx = (
            contextlib.nullcontext()
            if is_host_lock_held_by_launcher(live_cdir)
            else acquire_campaign_host_lock(live_cdir)
        )

    with lock_ctx:
        rehydrate_target: tuple[str, str] | None = None
        rehydrate_baseline: dict[str, str] | None = None
        if campaign_rehydrate:
            assert clean_sub is not None
            live_cdir = (REPO_ROOT / clean_sub).resolve()
            rehydrate_target = read_expected_rehydrate_target(live_cdir)
            rehydrate_baseline = snapshot_regular_file_hashes(live_cdir)

        if host == "local":
            runtime_host = validate_local_runtime_host()
            image_ref = _resolve_local_image_digest(image)
            user_flags: list[str] = (
                [] if _is_local_docker_rootless() else ["--user", f"{os.getuid()}:{os.getgid()}"]
            )
            with contextlib.ExitStack() as stack:
                vol_flags = ["-v", f"{REPO_ROOT}:/workspace:ro"]
                if resolved_input is not None:
                    vol_flags.extend(["-v", f"{resolved_input}:/input:ro"])
                staged_rehydrate_dir: Path | None = None
                if clean_sub is not None:
                    target_dir = REPO_ROOT / clean_sub
                    if campaign_rehydrate:
                        tmp_dir = Path(
                            stack.enter_context(tempfile.TemporaryDirectory(prefix="rehyd-"))
                        )
                        staged_rehydrate_dir = tmp_dir / target_dir.name
                        shutil.copytree(target_dir, staged_rehydrate_dir, symlinks=False)
                        mount_src = staged_rehydrate_dir
                    else:
                        target_dir.mkdir(parents=True, exist_ok=True)
                        mount_src = target_dir
                    vol_flags.extend(["-v", f"{mount_src}:/workspace/{clean_sub}:rw"])
                    for rel_stmt in _collect_ro_statement_files(target_dir):
                        vol_flags.extend(
                            ["-v", f"{target_dir / rel_stmt}:/workspace/{clean_sub}/{rel_stmt}:ro"]
                        )
                docker_cmd = [
                    "docker", "run", "--rm", "--init", "--name", container_name,
                    "--label", "io.corvis.fleet.probe=session", *user_flags,
                    "--cap-drop=ALL", "--security-opt=no-new-privileges",
                    "--network=none", "--read-only",
                    "--tmpfs", "/tmp:rw,nosuid,nodev,exec,size=1024m",
                    f"--pids-limit={pids_limit}", f"--cpus={cpus}",
                    f"--memory={memory}", f"--memory-swap={memory}",
                    "-e", "HOME=/tmp", "-e", f"ERDOS_IMAGE_DIGEST={image_ref}",
                    "-e", f"ERDOS_HOST_NAME={runtime_host}", *vol_flags,
                    "-w", "/workspace", image_ref,
                    "timeout", "--kill-after=5", str(timeout_seconds),
                    "bash", "-lc", inner_cmd,
                ]
                rc = run_docker_cmd(cmd=docker_cmd, host="local", container_name=container_name)
                if rc == 0 and campaign_rehydrate:
                    assert clean_sub is not None and staged_rehydrate_dir is not None
                    assert rehydrate_target is not None and rehydrate_baseline is not None
                    commit_rehydrated_export_only(
                        staged_dir=staged_rehydrate_dir,
                        live_campaign_dir=REPO_ROOT / clean_sub,
                        baseline_hashes=rehydrate_baseline,
                        export_rel=rehydrate_target[0],
                        expected_sha256=rehydrate_target[1],
                    )
                return rc

        image_ref = _resolve_remote_image_digest(host, image)
        remote_root = f"$HOME/erdos-pilot-runs/{active_run_id}"
        remote_input_root = f"$HOME/erdos-pilot-runs/{active_run_id}-input"
        cleanup = f'"{remote_root}" "{remote_input_root}"'
        include_receipts = clean_sub is not None and Path(clean_sub).parts[0] == "receipts"
        push_tar(host, build_remote_tar_cmd(REPO_ROOT, include_receipts=include_receipts),
                 remote_root, cleanup=cleanup)
        if closure and not include_receipts:
            closure_tar, closure_check = closure_tar_and_check(REPO_ROOT, closure)
            push_tar(host, closure_tar, remote_root, cleanup=cleanup, verify=closure_check)

        extra_mounts = ""
        prep_writable = ""
        ro_protected: tuple[str, ...] = ()
        if resolved_input is not None:
            push_tar(host, ["tar", "-C", str(resolved_input), "-cf", "-", "."], remote_input_root,
                     cleanup=cleanup)
            extra_mounts += f' -v "{remote_input_root}:/input:ro"'
        if clean_sub is not None:
            prep_writable = f'mkdir -p "{remote_root}/{clean_sub}" && '
            extra_mounts += f' -v "{remote_root}/{clean_sub}:/workspace/{clean_sub}:rw"'
            ro_protected = _collect_ro_statement_files(REPO_ROOT / clean_sub)
            for rel_stmt in ro_protected:
                extra_mounts += (
                    f' -v "{remote_root}/{clean_sub}/{rel_stmt}:'
                    f'/workspace/{clean_sub}/{rel_stmt}:ro"'
                )

        remote_docker = build_remote_docker_command(
            container_name=container_name,
            image_ref=image_ref,
            inner_cmd=inner_cmd,
            cpus=cpus,
            memory=memory,
            pids_limit=pids_limit,
            timeout_seconds=timeout_seconds,
            remote_root=remote_root,
            host=host,
            prep_writable=prep_writable,
            extra_mounts=extra_mounts,
        )

        def _pull_scoped_receipts(rc: int) -> None:
            if not (pull_receipts and (rc == 0 or pull_on_failure) and clean_sub):
                return
            quoted_sub = shlex.quote(clean_sub)
            pull_cmd = f'cd "{remote_root}" && tar -cf - {quoted_sub}'
            pull_res = subprocess.run(
                ["ssh", *SSH_KEEPALIVE_ARGS, host, pull_cmd],
                capture_output=True,
                check=False,
            )
            if pull_res.returncode != 0:
                raise RuntimeError("Failed to pull scoped receipts back from remote host")
            if campaign_rehydrate:
                assert rehydrate_target is not None and rehydrate_baseline is not None
                extract_rehydrate_tar_and_commit(
                    pull_res.stdout,
                    live_campaign_dir=REPO_ROOT / clean_sub,
                    owned_subdir=clean_sub,
                    baseline_hashes=rehydrate_baseline,
                    export_rel=rehydrate_target[0],
                    expected_sha256=rehydrate_target[1],
                    ro_protected_files=frozenset(ro_protected),
                )
            else:
                extract_scoped_tar_bytes(
                    pull_res.stdout,
                    repo_root=REPO_ROOT,
                    owned_subdir=clean_sub,
                    ro_protected_files=frozenset(ro_protected),
                )

        return run_docker_cmd(
            cmd=["ssh", *SSH_KEEPALIVE_ARGS, host, remote_docker],
            host=host,
            container_name=container_name,
            on_completed=_pull_scoped_receipts,
            remote_cleanup=cleanup,
        )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--host", default="local")
    parser.add_argument("--cpus", default="4")
    parser.add_argument("--memory", default="8g")
    parser.add_argument("--pids-limit", type=int, default=256)
    parser.add_argument("--timeout-seconds", type=int, default=300)
    parser.add_argument("--run-id", default=None)
    parser.add_argument("--pull-receipts", action="store_true")
    parser.add_argument("--pull-on-failure", action="store_true")
    parser.add_argument("--writable-subdir", default=None)
    parser.add_argument("--rehydrate-export", action="store_true")
    parser.add_argument("--ro-input-dir", type=Path, default=None)
    parser.add_argument("--receipt-path", action="append", default=[],
                        help="Read-only receipts file/dir the run reads (repeatable).")
    parser.add_argument("--image-digest", type=_image_arg, default=None,
                        help="Run this exact sha256 image id, as a retained receipt pins it, "
                             f"instead of {IMAGE_TAG}.")
    parser.add_argument("inner_cmd")
    args = parser.parse_args()
    try:
        return run_in_container(
            host=args.host, inner_cmd=args.inner_cmd, cpus=args.cpus, memory=args.memory,
            pids_limit=args.pids_limit, timeout_seconds=args.timeout_seconds,
            pull_receipts=args.pull_receipts, pull_on_failure=args.pull_on_failure,
            writable_subdir=args.writable_subdir,
            rehydrate_export=args.rehydrate_export,
            ro_input_dir=args.ro_input_dir,
            run_id=args.run_id, receipt_paths=tuple(args.receipt_path),
            image=args.image_digest if args.image_digest is not None else IMAGE_TAG,
        )
    except ImageUnavailableError as exc:
        print(exc, file=sys.stderr)
        return IMAGE_UNAVAILABLE_EXIT
    except ContainerTransportError as exc:
        print(exc, file=sys.stderr)
        return TRANSPORT_FAILED_EXIT
    except ScratchIsolationError as exc:
        print(exc, file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
