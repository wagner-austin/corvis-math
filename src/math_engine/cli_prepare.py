"""Real process entrypoint for source-bound preparation into existing encoder inputs."""

from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path

from math_engine.encoders.source_prepare import prepare_sources


def register_prepare_command(sub: argparse._SubParsersAction[argparse.ArgumentParser]) -> None:
    """Register the offline half of `make prepare`."""
    parser = sub.add_parser(
        "prepare", help="Prepare captured Erdos statements for existing solvers.",
    )
    parser.add_argument("--queue", type=Path, required=True)
    parser.add_argument("--capture", type=Path, required=True)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--head-sha", required=True)
    parser.add_argument("--source-dirty", action="store_true")
    parser.add_argument("--source-diff-sha256")
    parser.add_argument("--timeout-seconds", type=float, default=120.0)


def dispatch_prepare_command(args: argparse.Namespace) -> int:
    """Emit preparation status; unsupported candidates remain recorded without solver payloads."""
    manifest = prepare_sources(
        queue_path=args.queue, capture_path=args.capture, output_dir=args.out_dir,
        head_sha=args.head_sha, timeout_seconds=args.timeout_seconds,
        source_dirty=args.source_dirty, source_diff_sha256=args.source_diff_sha256,
    )
    count = sum(e.status == "prepared" for e in manifest.entries)
    unresolved = sum(e.refusal_kind == "unresolved_value" for e in manifest.entries)
    defaulted = manifest.input_queue_defaulted_fields
    print(f"PREPARE_OK selected={len(manifest.entries)} prepared={count} "
          f"unsupported={len(manifest.entries) - count} unresolved_value={unresolved} "
          f"input_queue_sha256={manifest.input_queue_sha256} "
          f"input_defaulted_fields={len(defaulted)} out={args.out_dir}")
    if defaulted:
        print("input queue predates schema fields (defaults recorded in preparation.json): "
              + ", ".join(defaulted))
    refusals = Counter(e.refusal_kind for e in manifest.entries if e.refusal_kind is not None)
    print("PREPARE_REFUSALS " + " ".join(f"{k}={n}" for k, n in sorted(refusals.items())))
    for entry in manifest.entries:
        tag = f" [{entry.refusal_kind}]" if entry.refusal_kind is not None else ""
        print(f"{entry.original.problem_key} {entry.status}{tag}: {entry.reason}")
    return 0
