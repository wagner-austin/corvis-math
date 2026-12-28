from __future__ import annotations

import argparse
import hashlib
import time
from collections.abc import Sequence
from pathlib import Path

from erdos_verifier.lean_constant_audit import collect_campaign_forbidden_constants
from erdos_verifier.models import StatementLock
from math_engine.adapters.lean_verifier import verify_shared_lean_proof
from math_engine.solvers.contracts import make_deadline_command_runner


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Check a locked proof with both kernels.")
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--lock-sha256", required=True)
    parser.add_argument("--proof-sha256", required=True)
    parser.add_argument("--proof", default="Proof.lean")
    parser.add_argument("--module", default="Proof")
    parser.add_argument("--declaration", default="target_proof")
    parser.add_argument("--lean-base", type=Path, default=Path("/opt/erdos-lean"))
    parser.add_argument("--exclude", action="append", default=[])
    parser.add_argument("--seconds", type=float, default=300.0)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(argv)
    if not 0 < args.seconds <= 600:
        parser.error("--seconds must be positive and at most 600")
    lock_bytes = (args.project / "lock.json").read_bytes()
    if hashlib.sha256(lock_bytes).hexdigest() != args.lock_sha256:
        parser.error("lock.json differs from the trusted input hash")
    lock = StatementLock.model_validate_json(lock_bytes)
    forbidden = collect_campaign_forbidden_constants(
        problem_id=lock.problem_id,
        variant=lock.variant,
        primary_source_url=lock.primary_source_url,
        primary_source_locator=lock.primary_source_locator,
        canonical_prop=lock.canonical_prop,
        excluded_premises=args.exclude,
    )
    args.out.mkdir(parents=True, exist_ok=False)
    report = verify_shared_lean_proof(
        lock=lock,
        statement_root=args.project,
        proof_file=args.project / args.proof,
        proof_module=args.module,
        proof_declaration=args.declaration,
        lean_base_dir=args.lean_base,
        forbidden_constants=forbidden,
        sealed_proof_sha256=args.proof_sha256,
        run_cmd=make_deadline_command_runner(time.monotonic() + args.seconds),
        second_kernel_artifact_dir=args.out / "artifacts",
    )
    (args.out / "report.json").write_text(report.model_dump_json(indent=2) + "\n")
    certificate = report.dual_kernel_receipt
    accepted = report.passed and certificate is not None and certificate.dual_kernel_certified
    print("PROOF_ACCEPTED" if accepted else "PROOF_REJECTED", flush=True)
    return 0 if accepted else 1


if __name__ == "__main__":
    raise SystemExit(main())
