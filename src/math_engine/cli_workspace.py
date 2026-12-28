"""CLI subcommands for solver discovery (`solvers`) and bounded offline exploration (`explore`)."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from pydantic import BaseModel, Field

from math_engine.cli_replay import dispatch_replay_command, register_replay_subcommand
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.explore import run_bounded_exploration
from math_engine.solvers import (
    SolverRegistration,
    SolverRegistry,
    UnknownSolverError,
    build_default_solver_registry,
)

SOLVER_EXAMPLES_DIR_REL = "receipts/solver_examples"


class SolverCatalogEntry(BaseModel):
    """Discovery entry derived strictly from one live solver registration."""

    model_config = STRICT_CONFIG

    solver_id: str = Field(min_length=1)
    family: str = Field(min_length=1)
    capability: str = Field(min_length=1)
    native_tools: tuple[str, ...] = ()
    description: str = Field(min_length=1)
    payload_model: str = Field(min_length=1)
    example_payload_path: str = Field(min_length=1)
    payload_schema_json: str = Field(min_length=2)
    replay_verify: str = Field(min_length=1)
    replay_modes: tuple[str, ...] = ()


def example_payload_rel_path(solver_id: str) -> str:
    """Return the canonical repo-relative example payload path for `solver_id`."""
    return f"{SOLVER_EXAMPLES_DIR_REL}/{solver_id}.json"


def build_solver_catalog_entries(
    registry: SolverRegistry | None = None,
    *,
    solver_id: str | None = None,
) -> tuple[SolverCatalogEntry, ...]:
    """Derive solver discovery entries, producer and replay, from the solver registrations."""
    active = registry if registry is not None else build_default_solver_registry()
    registrations: tuple[SolverRegistration, ...] = (
        (active.registration(solver_id),) if solver_id is not None else active.registrations()
    )
    entries: list[SolverCatalogEntry] = []
    for registration in registrations:
        spec = registration.plugin.spec
        model_cls = registration.plugin.payload_model
        schema_str = json.dumps(model_cls.model_json_schema(), indent=2, sort_keys=True)
        verify = registration.replay.verify
        entries.append(
            SolverCatalogEntry(
                solver_id=spec.solver_id,
                family=spec.family.value,
                capability=spec.capability.value,
                native_tools=spec.native_tools,
                description=spec.description,
                payload_model=model_cls.__name__,
                example_payload_path=example_payload_rel_path(spec.solver_id),
                payload_schema_json=schema_str,
                replay_verify=f"{verify.__module__}.{verify.__qualname__}",
                replay_modes=tuple(mode.name for mode in registration.replay.modes),
            )
        )
    return tuple(entries)


def register_workspace_subcommands(
    sub: argparse._SubParsersAction[argparse.ArgumentParser],
) -> None:
    """Register `solvers` and `explore` subcommands on the root `math-engine` CLI parser."""
    solvers_p = sub.add_parser(
        "solvers",
        help="List registered solver plugins with Pydantic payload schemas and example paths.",
    )
    solvers_p.add_argument("--solver", default=None, help="Show full schema for one solver_id.")
    solvers_p.add_argument(
        "--json",
        dest="as_json",
        action="store_true",
        help="Emit machine-readable JSON array derived directly from SolverRegistry.",
    )

    exp_p = sub.add_parser(
        "explore",
        help="Run bounded offline exploration scripts with provenance-only receipts.",
    )
    exp_sub = exp_p.add_subparsers(dest="explore_cmd", required=True)

    exp_run = exp_sub.add_parser(
        "run",
        help="Execute one bounded exploration script and record a provenance-only receipt.",
    )
    exp_run.add_argument("--key", required=True)
    exp_run.add_argument("--script", type=Path, required=True)
    exp_run.add_argument("--out-dir", type=Path, required=True)
    exp_run.add_argument("--git-rev", required=True)
    exp_run.add_argument("--git-dirty", action="store_true")
    exp_run.add_argument("--git-dirty-diff-sha256", default=None)
    exp_run.add_argument("--run-id", default=None)
    exp_run.add_argument("--input-dir", type=Path, default=None)
    exp_run.add_argument("--timeout-seconds", type=float, default=120.0)
    exp_run.add_argument("--max-memory-mb", type=int, default=2048)
    exp_run.add_argument(
        "--image-digest",
        default=None,
        help="Optional expected runtime ERDOS_IMAGE_DIGEST pin (never overrides runtime digest).",
    )
    exp_run.add_argument("script_args", nargs=argparse.REMAINDER)

    register_replay_subcommand(sub)


def dispatch_workspace_command(
    args: argparse.Namespace,
    *,
    solver_registry: SolverRegistry,
) -> int:
    if args.group == "replay":
        return dispatch_replay_command(args, solver_registry=solver_registry)
    if args.group == "solvers":
        try:
            entries = build_solver_catalog_entries(solver_registry, solver_id=args.solver)
        except UnknownSolverError as exc:
            sys.stderr.write(f"SOLVERS_ERROR: {exc}\n")
            return 2
        if args.as_json:
            doc = [
                {
                    "solver_id": e.solver_id,
                    "family": e.family,
                    "capability": e.capability,
                    "native_tools": list(e.native_tools),
                    "description": e.description,
                    "payload_model": e.payload_model,
                    "example_payload_path": e.example_payload_path,
                    "payload_schema": json.loads(e.payload_schema_json),
                    "replay_verify": e.replay_verify,
                    "replay_modes": list(e.replay_modes),
                }
                for e in entries
            ]
            sys.stdout.write(json.dumps(doc, indent=2, sort_keys=True) + "\n")
            return 0
        for e in entries:
            tools = ", ".join(e.native_tools) if e.native_tools else "none"
            sys.stdout.write(
                f"{e.solver_id} [{e.family} / {e.capability}] tools=({tools})\n"
                f"  model:   {e.payload_model}\n"
                f"  example: {e.example_payload_path}\n"
                f"  desc:    {e.description}\n"
                f"  replay:  {e.replay_verify} modes=({', '.join(e.replay_modes) or 'none'})\n"
            )
            if args.solver is not None:
                sys.stdout.write(f"  schema:\n{e.payload_schema_json}\n")
        return 0

    raw_tail: list[str] = list(args.script_args)
    if raw_tail and raw_tail[0] == "--":
        raw_tail = raw_tail[1:]
    try:
        receipt, receipt_path = run_bounded_exploration(
            problem_key=args.key,
            script_path=args.script,
            out_root=args.out_dir,
            git_revision=args.git_rev,
            git_dirty=args.git_dirty,
            git_dirty_diff_sha256=args.git_dirty_diff_sha256,
            run_id=args.run_id,
            input_dir=args.input_dir,
            script_args=raw_tail,
            timeout_seconds=args.timeout_seconds,
            max_memory_mb=args.max_memory_mb,
            expected_image_digest=args.image_digest,
        )
    except (FileExistsError, ValueError) as exc:
        sys.stderr.write(f"EXPLORE_ERROR: {exc}\n")
        return 1
    sys.stdout.write(
        f"EXPLORE_DONE key={receipt.problem_key} run_id={receipt.run_id} "
        f"status={receipt.status} exit_code={receipt.exit_code} "
        f"provenance_only={receipt.provenance_only} receipt={receipt_path}\n"
    )
    if receipt.succeeded:
        return 0
    if receipt.timed_out:
        return 124
    return receipt.exit_code if receipt.exit_code > 0 else 1
