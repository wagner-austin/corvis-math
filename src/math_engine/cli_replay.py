"""CLI handler for the versioned replay route (`math-engine replay v1`)."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from math_engine.audit_replay import ReplayRouteRefusalError, run_versioned_replay_v1
from math_engine.solvers import SolverRegistry
from math_engine.solvers.lean_toolchain_gate import write_text_atomic


def _validate_json_object(raw: str) -> None:
    parsed = json.loads(raw)
    if not isinstance(parsed, dict):
        raise ValueError("Expected JSON object")


def register_replay_subcommand(
    sub: argparse._SubParsersAction[argparse.ArgumentParser],
) -> None:
    """Register the versioned `replay` subcommand tree (`replay v1`) on the root CLI parser."""
    replay_p = sub.add_parser(
        "replay",
        help="Versioned receipt replay routed through SolverRegistry.replay_check_for.",
    )
    replay_sub = replay_p.add_subparsers(dest="replay_version", required=True)

    v1 = replay_sub.add_parser(
        "v1",
        help="Schema-1 receipt/payload replay through a registered solver replay mode.",
    )
    v1.add_argument("--solver", required=True, help="Registered solver_id in SolverRegistry.")
    v1.add_argument("--mode", required=True, help="Replay mode owned by --solver.")
    v1.add_argument("--receipt", type=Path, required=True, help="Sealed artifact JSON path.")
    v1.add_argument("--payload", type=Path, required=True, help="Sealed request payload JSON path.")
    v1.add_argument(
        "--recipe-manifest",
        type=Path,
        default=None,
        help="Optional sealed v1 migration manifest (requires --recipe-id).",
    )
    v1.add_argument(
        "--recipe-id",
        default=None,
        help="Optional historical recipe id inside --recipe-manifest.",
    )
    v1.add_argument(
        "--historical-audit-dir",
        type=Path,
        default=None,
        help="Optional read-only audit/ dir to hash-check the bound historical file.",
    )
    v1.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Optional output path for verified ReplayReportV1 JSON (untouched on failure).",
    )


def dispatch_replay_command(
    args: argparse.Namespace,
    *,
    solver_registry: SolverRegistry,
) -> int:
    """Execute `math-engine replay v1` fail-closed through `solver_registry.replay_check_for`."""
    try:
        report = run_versioned_replay_v1(
            solver_registry=solver_registry,
            solver_id=args.solver,
            mode=args.mode,
            receipt_path=args.receipt,
            payload_path=args.payload,
            recipe_manifest_path=args.recipe_manifest,
            recipe_id=args.recipe_id,
            historical_audit_dir=args.historical_audit_dir,
        )
    except ReplayRouteRefusalError as refusal:
        detail = " ".join(refusal.detail.split())
        action = " ".join(refusal.action.split())
        sys.stderr.write(f"REPLAY_REFUSED code={refusal.code} detail={detail} action={action}\n")
        return 2

    if not report.verified:
        detail = " ".join(report.detail.split())
        sys.stdout.write(
            f"REPLAY_REJECTED version=v1 solver={report.solver_id} "
            f"mode={report.replay_mode} detail={detail}\n"
        )
        return 1

    if args.out is not None:
        write_text_atomic(
            args.out,
            report.model_dump_json(indent=2) + "\n",
            validator=_validate_json_object,
        )
    recipe_part = f" recipe={report.recipe_id}" if report.recipe_id is not None else ""
    detail = " ".join(report.detail.split())
    sys.stdout.write(
        f"REPLAY_OK version=v1 solver={report.solver_id} mode={report.replay_mode}"
        f"{recipe_part} detail={detail}\n"
    )
    return 0
