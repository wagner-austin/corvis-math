from __future__ import annotations

import argparse
import math
import os
import secrets
import shlex
import sys
from collections.abc import Sequence
from pathlib import Path

from math_engine.batch_encodings import run_remote_launcher_bounded, validate_docker_host
from math_engine.catalog.pipeline import RankedQueueRefusalError
from math_engine.cli_phase5 import dispatch_phase5_command, register_phase5_subcommands
from math_engine.cli_prepare import dispatch_prepare_command, register_prepare_command
from math_engine.cli_workspace import dispatch_workspace_command, register_workspace_subcommands
from math_engine.encoders.models import RoutePolicyDispatchError
from math_engine.result_validation import validate_dispatched_result
from math_engine.solvers import SolverRegistry, UnknownSolverError, build_default_solver_registry
from math_engine.solvers.contracts import MonotonicBudget, SolverInput, SolverOutcomeStatus

_DEFAULT_RUNNER_SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "run_in_container.py"


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="math-engine")
    top = parser.add_subparsers(dest="group", required=True)

    solve_p = top.add_parser("solve", help="Run one solver plugin locally or via fleet container.")
    solve_p.add_argument("--solver", required=True)
    solve_p.add_argument("--problem-key", required=True)
    solve_p.add_argument("--payload", type=Path, required=True)
    solve_p.add_argument("--work-dir", type=Path, required=True)
    solve_p.add_argument("--out", type=Path, required=True)
    solve_p.add_argument("--run-id", default="solve-cli")
    solve_p.add_argument("--head-sha", default="0" * 40)
    solve_p.add_argument("--timeout-seconds", type=float, default=30.0)
    solve_p.add_argument("--max-memory-mb", type=int, default=2048)
    solve_p.add_argument("--host", default=None)
    solve_p.add_argument("--exit-zero-on-result", action="store_true")

    register_phase5_subcommands(top)
    register_workspace_subcommands(top)
    register_prepare_command(top)
    return parser


def _dispatch_remote_solve(
    *,
    host: str,
    solver: str,
    problem_key: str,
    payload_path: Path,
    work_dir_rel: str,
    out_rel: str,
    run_id: str,
    head_sha: str,
    timeout_seconds: float,
    max_memory_mb: int,
    exit_zero_on_result: bool,
    runner_script: Path,
) -> int:
    clean_host = validate_docker_host(host)
    rem_seconds = max(0.05, timeout_seconds)
    container_timeout = max(1, math.ceil(rem_seconds))
    job_run_id = f"slv-{secrets.token_hex(6)}"
    extra_flag = " --exit-zero-on-result" if exit_zero_on_result else ""
    inner = (
        "PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=src python3 -m math_engine "
        f"solve --solver {shlex.quote(solver)} "
        f"--problem-key {shlex.quote(problem_key)} "
        f"--payload /input/{shlex.quote(payload_path.name)} "
        f"--work-dir /workspace/{shlex.quote(work_dir_rel)} "
        f"--out /workspace/{shlex.quote(out_rel)} "
        f"--run-id {shlex.quote(run_id)} "
        f"--head-sha {shlex.quote(head_sha)} "
        f"--timeout-seconds {rem_seconds} "
        f"--max-memory-mb {max_memory_mb}{extra_flag}"
    )
    rc, _out, _err, _timed_out, _clean_ok, _clean_detail = run_remote_launcher_bounded(
        [
            sys.executable,
            str(runner_script),
            "--host",
            clean_host,
            "--run-id",
            job_run_id,
            "--memory",
            f"{max_memory_mb}m",
            "--timeout-seconds",
            str(container_timeout),
            "--ro-input-dir",
            str(payload_path.resolve().parent),
            "--writable-subdir",
            work_dir_rel,
            "--pull-receipts",
            inner,
        ],
        host=clean_host,
        job_run_id=job_run_id,
        timeout_seconds=rem_seconds,
    )
    return rc


def main(
    argv: Sequence[str] | None = None,
    *,
    solver_registry: SolverRegistry | None = None,
    runner_script: Path = _DEFAULT_RUNNER_SCRIPT,
) -> int:
    """Execute `math-engine` CLI and return a POSIX exit status code."""
    parser = _build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    try:
        return _dispatch(
            args, solver_registry=solver_registry, runner_script=runner_script,
        )
    except RankedQueueRefusalError as refusal:
        print(f"QUEUE_REFUSED code={refusal.code} detail={' '.join(refusal.detail.split())} "
              f"action={' '.join(refusal.action.split())}", file=sys.stderr)
        return 2
    except RoutePolicyDispatchError as refusal:
        print(f"ROUTE_DISPATCH_REFUSED detail={' '.join(str(refusal).split())}", file=sys.stderr)
        return 2


def _dispatch(
    args: argparse.Namespace,
    *,
    solver_registry: SolverRegistry | None,
    runner_script: Path,
) -> int:
    if args.group == "prepare":
        return dispatch_prepare_command(args)

    s_reg = solver_registry if solver_registry is not None else build_default_solver_registry()
    if args.group == "export":
        return dispatch_phase5_command(args, solver_registry=s_reg)
    if args.group in {"solvers", "explore", "replay"}:
        return dispatch_workspace_command(args, solver_registry=s_reg)

    if args.host is not None:
        return _dispatch_remote_solve(
            host=args.host,
            solver=args.solver,
            problem_key=args.problem_key,
            payload_path=args.payload,
            work_dir_rel=args.work_dir.as_posix(),
            out_rel=args.out.as_posix(),
            run_id=args.run_id,
            head_sha=args.head_sha,
            timeout_seconds=args.timeout_seconds,
            max_memory_mb=args.max_memory_mb,
            exit_zero_on_result=args.exit_zero_on_result,
            runner_script=runner_script,
        )
    try:
        plugin = s_reg.get(args.solver)
    except UnknownSolverError as exc:
        print(f"SOLVE_REFUSED code=unknown_solver solver={exc.solver_id}", file=sys.stderr)
        return 2
    req = SolverInput(
        run_id=args.run_id,
        head_sha=args.head_sha,
        problem_key=args.problem_key,
        statement_summary=f"CLI solve for {args.problem_key}",
        work_dir=str(args.work_dir),
        timeout_seconds=args.timeout_seconds,
        max_memory_mb=args.max_memory_mb,
        payload_json=args.payload.read_text(encoding="utf-8"),
    )
    job_budget = MonotonicBudget.start(args.timeout_seconds)
    result = validate_dispatched_result(
        plugin.solve(req, budget=job_budget),
        req=req,
        expected_solver_id=args.solver,
        expected_family=plugin.spec.family,
        expected_host=os.environ.get("ERDOS_HOST_NAME") or "local",
        require_host_match=False,
        budget=job_budget,
        registry=s_reg,
    )
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(result.model_dump_json(indent=2) + "\n", encoding="utf-8")
    print(
        f"SOLVE_DONE solver={result.solver_id} outcome={result.outcome.value} "
        f"verified={result.independently_verified} out={args.out}"
    )
    if args.exit_zero_on_result or result.outcome is SolverOutcomeStatus.VERIFIED:
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
