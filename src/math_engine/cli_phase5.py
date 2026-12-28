"""Phase 5A/5B CLI subcommand registrations and handlers (`export`, `lean`)."""

from __future__ import annotations

import argparse
import sys
import time
from pathlib import Path

from math_engine.adapters.export_rehydrate import (
    ExportRehydrateRefusalError,
    export_pin,
    rehydrate_manifest_bundle,
)
from math_engine.solvers import SolverRegistry
from math_engine.solvers.contracts import make_deadline_command_runner


def register_phase5_subcommands(
    sub: argparse._SubParsersAction[argparse.ArgumentParser],
) -> None:
    """Register `export` and `lean` subcommand trees on the root CLI parser."""
    exp_p = sub.add_parser(
        "export",
        help="Deterministically rehydrate reproducible second-kernel NDJSON exports.",
    )
    exp_sub = exp_p.add_subparsers(dest="export_cmd", required=True)
    exp_reh = exp_sub.add_parser(
        "rehydrate",
        help="Regenerate and SHA-256 verify _TargetExport.ndjson files from a sealed manifest.",
    )
    exp_reh.add_argument("--manifest", type=Path, required=True)
    exp_reh.add_argument("--repo-root", type=Path, default=Path("."))
    exp_reh.add_argument("--lean-base-dir", type=Path, default=Path("/opt/erdos-lean"))
    exp_reh.add_argument("--target-id", type=str, default=None)
    exp_reh.add_argument("--executing-image-digest", type=str, default=None)
    exp_reh.add_argument("--timeout-seconds", type=float, default=1800.0)
    exp_pin = exp_sub.add_parser(
        "pin",
        help="Print one target's pinned image id and directory from the sealed manifest.",
    )
    exp_pin.add_argument("--manifest", type=Path, required=True)
    exp_pin.add_argument("--target-id", type=str, required=True)


def dispatch_phase5_command(
    args: argparse.Namespace,
    *,
    solver_registry: SolverRegistry,
) -> int:
    """Execute a registered Phase 5A/5B CLI subcommand."""
    del solver_registry
    if args.export_cmd == "pin":
        try:
            pin = export_pin(args.manifest, args.target_id)
        except ValueError as refusal:
            sys.stderr.write(
                f"EXPORT_PIN_REFUSED target={args.target_id} manifest={args.manifest} "
                f"detail={' '.join(str(refusal).split())}\n"
            )
            return 2
        sys.stdout.write(f"EXPORT_PIN {pin.image_digest} {pin.target_dir_rel}\n")
        return 0

    try:
        results = rehydrate_manifest_bundle(
            args.manifest,
            repo_root=args.repo_root.resolve(),
            lean_base_dir=args.lean_base_dir,
            target_id=args.target_id,
            executing_image_digest=args.executing_image_digest,
            run_cmd=make_deadline_command_runner(time.monotonic() + args.timeout_seconds),
        )
    except ExportRehydrateRefusalError as refusal:
        detail = " ".join(refusal.detail.split())
        action = " ".join(refusal.action.split())
        sys.stderr.write(
            f"EXPORT_REHYDRATE_REFUSED code={refusal.code} target={refusal.target_id} "
            f"destination={refusal.destination} detail={detail} action={action}\n"
        )
        return 2
    all_ok = all(r.exact_match and r.bundle_verified for r in results)
    for res in results:
        sys.stdout.write(
            f"EXPORT_REHYDRATE target={res.target_id} exact={res.exact_match} "
            f"bundle_ok={res.bundle_verified} sha={res.actual_sha256 or 'none'}\n"
        )
    return 0 if all_ok else 1
