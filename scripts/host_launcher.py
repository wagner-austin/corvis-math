"""Stdlib-only host-to-container launcher for make solve, explore, and solvers.

Wraps `scripts/run_in_container.py` so every command runs inside the pinned offline Docker
verifier image via `python3 -m math_engine ...` with validated paths, staged read-only inputs,
git-revision provenance, scoped writable mounts, and propagated non-zero exit status.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import secrets
import shlex
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Sequence
from pathlib import Path

from scripts.run_in_container import GRAPH_TOOL_IMAGE_TAGS, IMAGE_TAG, validate_image

SAFE_KEY_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_.-]{0,127}$")
FULL_SHA_RE = re.compile(r"^[0-9a-f]{40}$")
REPO_ROOT = Path(__file__).resolve().parent.parent
RUNNER_SCRIPT = Path(__file__).resolve().parent / "run_in_container.py"


def sanitize_key_segment(key: str) -> str:
    """Validate a safe single path segment for campaign/explore directory scoping."""
    cleaned = key.strip()
    if not SAFE_KEY_RE.fullmatch(cleaned) or cleaned in {".", ".."}:
        raise ValueError(f"Unsafe problem/campaign key {key!r}: must match {SAFE_KEY_RE.pattern}")
    return cleaned


def resolve_git_provenance(repo_root: Path) -> tuple[str, bool, str | None]:
    """Return `(head_sha, is_dirty, dirty_diff_sha256)` for the host repository."""
    head_proc = subprocess.run(
        ["git", "-C", str(repo_root), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=False,
    )
    head_sha = head_proc.stdout.strip()
    if head_proc.returncode != 0 or not FULL_SHA_RE.fullmatch(head_sha):
        raise RuntimeError(
            f"Unable to resolve 40-hex git HEAD in {repo_root}: {head_proc.stderr.strip()}"
        )
    status_proc = subprocess.run(
        ["git", "-C", str(repo_root), "status", "--porcelain"],
        capture_output=True,
        text=True,
        check=False,
    )
    if status_proc.returncode != 0:
        raise RuntimeError(f"git status failed in {repo_root}: {status_proc.stderr.strip()}")
    dirty = bool(status_proc.stdout.strip())
    if not dirty:
        return head_sha, False, None
    diff_proc = subprocess.run(
        ["git", "-C", str(repo_root), "diff", "HEAD"],
        capture_output=True,
        check=False,
    )
    if diff_proc.returncode != 0:
        raise RuntimeError(f"git diff HEAD failed in {repo_root}")
    digest = hashlib.sha256(
        status_proc.stdout.encode("utf-8") + b"\x00" + diff_proc.stdout
    ).hexdigest()
    return head_sha, True, digest


def copy_regular_file(src: Path, dst: Path) -> None:
    """Copy a regular non-symlink file into a read-only container staging directory."""
    if src.is_symlink() or not src.is_file():
        raise ValueError(f"Input path must be a regular non-symlink file: {src}")
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src, dst)


def copy_input_tree(src_dir: Path, dst_dir: Path) -> None:
    """Recursively copy a non-symlink directory tree into a read-only staging directory."""
    if src_dir.is_symlink() or not src_dir.is_dir():
        raise ValueError(f"Input directory must be a real non-symlink directory: {src_dir}")
    resolved_src = src_dir.resolve()
    dst_dir.mkdir(parents=True, exist_ok=True)
    for item in sorted(resolved_src.rglob("*")):
        if item.is_symlink():
            raise ValueError(f"Input directory may not contain symlinks: {item}")
        if item.is_file():
            rel = item.relative_to(resolved_src)
            target = dst_dir / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(item, target)


def payload_receipt_paths(payload_path: Path) -> tuple[str, ...]:
    """Tracked receipts a solver payload reads, as its own `/workspace/receipts/...` values say."""
    found: set[str] = set()
    stack: list[object] = [json.loads(payload_path.read_text(encoding="utf-8"))]
    while stack:
        node = stack.pop()
        if isinstance(node, dict):
            stack.extend(node.values())
        elif isinstance(node, list):
            stack.extend(node)
        elif isinstance(node, str) and node.startswith("/workspace/receipts/"):
            found.add(node.removeprefix("/workspace/"))
    return tuple(sorted(found))


def stage_preparation_bundle(preparation_path: Path, stage_dir: Path) -> str:
    """Stage `preparation.json` and its sibling `capture/` tree under `/input/prep`."""
    copy_regular_file(preparation_path, stage_dir / "prep" / "preparation.json")
    capture_dir = preparation_path.parent / "capture"
    if capture_dir.exists() or capture_dir.is_symlink():
        copy_input_tree(capture_dir, stage_dir / "prep" / "capture")
    return "/input/prep/preparation.json"


_copy_regular_file = copy_regular_file
_copy_input_tree = copy_input_tree

__all__ = [
    "FULL_SHA_RE",
    "REPO_ROOT",
    "RUNNER_SCRIPT",
    "SAFE_KEY_RE",
    "launch_explore",
    "launch_solve",
    "launch_solvers",
    "main",
    "resolve_git_provenance",
    "sanitize_key_segment",
]


def _invoke_container(
    *,
    runner_script: Path,
    host: str,
    cpus: str,
    memory: str,
    timeout_seconds: int,
    inner_cmd: str,
    writable_subdir: str | None = None,
    pull_receipts: bool = False,
    pull_on_failure: bool = False,
    ro_input_dir: Path | None = None,
    receipt_paths: tuple[str, ...] = (),
    image: str | None = None,
) -> int:
    cmd: list[str] = [
        sys.executable,
        str(runner_script),
        "--host",
        host,
        "--cpus",
        cpus,
        "--memory",
        memory,
        "--timeout-seconds",
        str(timeout_seconds),
    ]
    if image is not None:
        cmd.extend(["--image-digest", image])
    if ro_input_dir is not None:
        cmd.extend(["--ro-input-dir", str(ro_input_dir)])
    if writable_subdir is not None:
        cmd.extend(["--writable-subdir", writable_subdir])
    if pull_receipts:
        cmd.append("--pull-receipts")
    if pull_on_failure:
        cmd.append("--pull-on-failure")
    for rel in receipt_paths:
        cmd.extend(["--receipt-path", rel])
    cmd.append(inner_cmd)
    proc = subprocess.run(cmd, check=False)
    return proc.returncode


def launch_solve(
    *,
    host: str,
    solver: str,
    problem_key: str,
    payload_path: Path,
    work_dir_rel: str | None = None,
    out_rel: str | None = None,
    run_id: str = "make-solve",
    head_sha: str | None = None,
    timeout_seconds: float = 30.0,
    max_memory_mb: int = 2048,
    cpus: str = "4",
    memory: str = "8g",
    exit_zero_on_result: bool = False,
    repo_root: Path = REPO_ROOT,
    runner_script: Path = RUNNER_SCRIPT,
) -> int:
    """Launch `python3 -m math_engine solve` inside the pinned offline container."""
    safe_key = sanitize_key_segment(problem_key.replace(":", "-"))
    safe_solver = sanitize_key_segment(solver)
    default_work = f"campaigns/{safe_key}/solve/{safe_solver}"
    active_work = work_dir_rel.strip("/") if work_dir_rel else default_work
    active_out = out_rel.strip("/") if out_rel else f"{active_work}/solver_result.json"
    if head_sha is None:
        resolved_sha, _, _ = resolve_git_provenance(repo_root)
    else:
        if not FULL_SHA_RE.fullmatch(head_sha):
            raise ValueError(f"head_sha must be 40-hex, got {head_sha!r}")
        resolved_sha = head_sha
    zero_flag = " --exit-zero-on-result" if exit_zero_on_result else ""
    with tempfile.TemporaryDirectory(prefix="corvis-solve-in-") as tmp_in:
        _copy_regular_file(payload_path, Path(tmp_in) / "payload.json")
        inner = (
            "PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=src python3 -m math_engine solve "
            f"--solver {shlex.quote(solver)} "
            f"--problem-key {shlex.quote(problem_key)} "
            "--payload /input/payload.json "
            f"--work-dir /workspace/{shlex.quote(active_work)} "
            f"--out /workspace/{shlex.quote(active_out)} "
            f"--run-id {shlex.quote(run_id)} "
            f"--head-sha {shlex.quote(resolved_sha)} "
            f"--timeout-seconds {timeout_seconds} "
            f"--max-memory-mb {max_memory_mb}{zero_flag}"
        )
        return _invoke_container(
            runner_script=runner_script,
            host=host,
            cpus=cpus,
            memory=memory,
            timeout_seconds=max(30, math.ceil(timeout_seconds) + 30),
            inner_cmd=inner,
            writable_subdir=active_work,
            pull_receipts=True,
            # Rejected or inconclusive results exit non-zero; keep their receipts on the host.
            pull_on_failure=active_work == default_work,
            ro_input_dir=Path(tmp_in),
            receipt_paths=payload_receipt_paths(payload_path),
        )


def launch_explore(
    *,
    host: str,
    script_path: Path,
    problem_key: str,
    run_id: str | None = None,
    input_dir: Path | None = None,
    script_args: Sequence[str] = (),
    timeout_seconds: float = 120.0,
    max_memory_mb: int = 2048,
    cpus: str = "4",
    memory: str = "8g",
    image: str = IMAGE_TAG,
    repo_root: Path = REPO_ROOT,
    runner_script: Path = RUNNER_SCRIPT,
) -> int:
    validated_image = validate_image(image)
    safe_key = sanitize_key_segment(problem_key)
    active_run_id = sanitize_key_segment(
        run_id if run_id is not None else f"exp-{secrets.token_hex(4)}"
    )
    head_sha, is_dirty, dirty_sha = resolve_git_provenance(repo_root)
    explore_root_sub = f"campaigns/{safe_key}/explore"
    writable_sub = f"{explore_root_sub}/{active_run_id}"
    if (repo_root / writable_sub).exists():
        raise FileExistsError(
            f"Explore run_id already exists on host (immutable): {repo_root / writable_sub}"
        )

    with tempfile.TemporaryDirectory(prefix="corvis-explore-in-") as tmp_in:
        stage = Path(tmp_in)
        script_name = script_path.name
        _copy_regular_file(script_path, stage / "script" / script_name)
        in_flag = ""
        if input_dir is not None:
            _copy_input_tree(input_dir, stage / "inputs")
            in_flag = " --input-dir /input/inputs"
        dirty_flag = (
            f" --git-dirty --git-dirty-diff-sha256 {shlex.quote(dirty_sha)}"
            if is_dirty and dirty_sha is not None
            else ""
        )
        arg_tail = (
            " -- " + " ".join(shlex.quote(a) for a in script_args) if script_args else ""
        )
        inner = (
            "PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=src python3 -m math_engine explore run "
            f"--key {shlex.quote(safe_key)} "
            f"--run-id {shlex.quote(active_run_id)} "
            f"--script /input/script/{shlex.quote(script_name)}{in_flag} "
            f"--out-dir /workspace/{shlex.quote(explore_root_sub)} "
            f"--git-rev {shlex.quote(head_sha)}{dirty_flag} "
            f"--timeout-seconds {timeout_seconds} "
            f"--max-memory-mb {max_memory_mb}{arg_tail}"
        )
        return _invoke_container(
            runner_script=runner_script,
            host=host,
            cpus=cpus,
            memory=memory,
            timeout_seconds=max(30, math.ceil(timeout_seconds) + 30),
            inner_cmd=inner,
            writable_subdir=writable_sub,
            pull_receipts=True,
            pull_on_failure=True,
            ro_input_dir=stage,
            image=validated_image,
        )


def launch_solvers(
    *,
    host: str,
    solver_id: str | None = None,
    as_json: bool = False,
    cpus: str = "2",
    memory: str = "2g",
    runner_script: Path = RUNNER_SCRIPT,
) -> int:
    """List built-in solver plugins, JSON schemas, and example paths via the pinned container."""
    flags = ""
    if solver_id:
        flags += f" --solver {shlex.quote(solver_id)}"
    if as_json:
        flags += " --json"
    inner = f"PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=src python3 -m math_engine solvers{flags}"
    return _invoke_container(
        runner_script=runner_script,
        host=host,
        cpus=cpus,
        memory=memory,
        timeout_seconds=60,
        inner_cmd=inner,
    )


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="host_launcher",
        description="Host-to-container launcher for corvis-math make targets.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    sp = sub.add_parser("solve", help="Run one solver plugin inside the pinned offline container.")
    sp.add_argument("--host", default="local")
    sp.add_argument("--solver", required=True)
    sp.add_argument("--key", required=True)
    sp.add_argument("--payload", type=Path, required=True)
    sp.add_argument("--work-dir", default=None)
    sp.add_argument("--out", default=None)
    sp.add_argument("--run-id", default="make-solve")
    sp.add_argument("--head-sha", default=None)
    sp.add_argument("--timeout-seconds", type=float, default=30.0)
    sp.add_argument("--max-memory-mb", type=int, default=2048)
    sp.add_argument("--cpus", default="4")
    sp.add_argument("--memory", default="8g")
    sp.add_argument("--exit-zero-on-result", action="store_true")

    ep = sub.add_parser("explore", help="Run a bounded offline exploration script with receipt.")
    ep.add_argument("--host", default="local")
    ep.add_argument("--script", type=Path, required=True)
    ep.add_argument("--key", required=True)
    ep.add_argument("--run-id", default=None)
    ep.add_argument("--input-dir", type=Path, default=None)
    ep.add_argument("--args", default="")
    ep.add_argument("--timeout-seconds", type=float, default=120.0)
    ep.add_argument("--max-memory-mb", type=int, default=2048)
    ep.add_argument("--cpus", default="4")
    ep.add_argument("--memory", default="8g")
    ep.add_argument("--tool-image", choices=tuple(GRAPH_TOOL_IMAGE_TAGS), default=None)

    lp = sub.add_parser("solvers", help="List registered solvers, payload schemas, and examples.")
    lp.add_argument("--host", default="local")
    lp.add_argument("--solver", default=None)
    lp.add_argument("--json", dest="as_json", action="store_true")
    lp.add_argument("--cpus", default="2")
    lp.add_argument("--memory", default="2g")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    if args.cmd == "solve":
        return launch_solve(
            host=args.host,
            solver=args.solver,
            problem_key=args.key,
            payload_path=args.payload,
            work_dir_rel=args.work_dir,
            out_rel=args.out,
            run_id=args.run_id,
            head_sha=args.head_sha,
            timeout_seconds=args.timeout_seconds,
            max_memory_mb=args.max_memory_mb,
            cpus=args.cpus,
            memory=args.memory,
            exit_zero_on_result=args.exit_zero_on_result,
        )
    if args.cmd == "explore":
        resolved_image = (
            GRAPH_TOOL_IMAGE_TAGS[args.tool_image]
            if args.tool_image is not None
            else IMAGE_TAG
        )
        extra_args = shlex.split(args.args) if args.args.strip() else []
        return launch_explore(
            host=args.host,
            script_path=args.script,
            problem_key=args.key,
            run_id=args.run_id,
            input_dir=args.input_dir,
            script_args=extra_args,
            timeout_seconds=args.timeout_seconds,
            max_memory_mb=args.max_memory_mb,
            cpus=args.cpus,
            memory=args.memory,
            image=resolved_image,
        )
    return launch_solvers(
        host=args.host,
        solver_id=args.solver,
        as_json=args.as_json,
        cpus=args.cpus,
        memory=args.memory,
    )


if __name__ == "__main__":
    raise SystemExit(main())
