"""Untrusted-producer receipt preservation, Z3/FLINT guards, and Lean verifier exports."""

from __future__ import annotations

from collections.abc import Callable
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, Field, model_validator

from erdos_verifier.lock import compute_sha256
from erdos_verifier.models import SatVerificationReport
from erdos_verifier.sat_verify import CommandRunner, verify_sat_witness, verify_unsat_drat
from math_engine.adapters.lean_verifier import (
    ALL_OWNED_PASS_MARKER,
    MathlibReconReport,
    MathlibTargetCheck,
    SecondKernelRunner,
    recon_mathlib_modules,
    verify_shared_lean_proof,
)
from math_engine.adapters.second_kernel import (
    SecondKernelOutcome,
    check_ndjson_with_nanoda,
    run_nanoda_second_kernel,
)
from math_engine.exec_core.contracts import STRICT_CONFIG

__all__ = [
    "ALL_OWNED_PASS_MARKER",
    "FlintCheckReceipt",
    "MathlibReconReport",
    "MathlibTargetCheck",
    "PreservedReceipt",
    "SecondKernelOutcome",
    "SecondKernelRunner",
    "Z3CheckReceipt",
    "check_ndjson_with_nanoda",
    "preserve_exact_witness_receipt",
    "preserve_sat_witness_receipt",
    "preserve_unsat_drat_receipt",
    "recon_mathlib_modules",
    "run_nanoda_second_kernel",
    "verify_shared_lean_proof",
]


class PreservedReceipt(BaseModel):
    """Trusted receipt produced ONLY by re-verifying an untrusted producer artifact."""

    model_config = STRICT_CONFIG

    run_id: str = Field(min_length=1)
    head_sha: str = Field(min_length=7)
    problem_id: str = Field(min_length=1)
    kind: Literal["sat_witness", "unsat_drat", "unsat_lrat", "exact_witness"]
    artifact_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    proof_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    checker_stdout_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    image_digest: str | None = Field(default=None, pattern=r"^sha256:[0-9a-f]{64}$")
    verified: bool
    detail: str = Field(min_length=1)


def preserve_sat_witness_receipt(
    *,
    run_id: str,
    head_sha: str,
    problem_id: str,
    cnf_path: Path,
    run_cmd: CommandRunner,
    domain_checker: Callable[[dict[int, bool]], str],
    out_receipt_path: Path,
    image_digest: str | None = None,
) -> tuple[PreservedReceipt, SatVerificationReport]:
    """Re-verify a SAT witness against CNF + domain predicate and preserve immutable receipt."""
    report = verify_sat_witness(
        problem_id=problem_id,
        cnf_path=cnf_path,
        run_cmd=run_cmd,
        domain_checker=domain_checker,
    )
    preserved = PreservedReceipt(
        run_id=run_id,
        head_sha=head_sha,
        problem_id=problem_id,
        kind="sat_witness",
        artifact_sha256=report.cnf_sha256,
        image_digest=image_digest,
        verified=report.passed,
        detail=report.independent_check_detail,
    )
    out_receipt_path.parent.mkdir(parents=True, exist_ok=True)
    out_receipt_path.write_text(preserved.model_dump_json(indent=2) + "\n", encoding="utf-8")
    return preserved, report


def preserve_unsat_drat_receipt(
    *,
    run_id: str,
    head_sha: str,
    problem_id: str,
    cnf_path: Path,
    proof_path: Path,
    run_cmd: CommandRunner,
    out_receipt_path: Path,
    image_digest: str | None = None,
) -> tuple[PreservedReceipt, SatVerificationReport]:
    """Re-verify a DRAT UNSAT certificate via drat-trim and preserve immutable receipt."""
    report = verify_unsat_drat(
        problem_id=problem_id,
        cnf_path=cnf_path,
        proof_path=proof_path,
        run_cmd=run_cmd,
    )
    out_receipt_path.parent.mkdir(parents=True, exist_ok=True)
    checker_stdout_sha: str | None = None
    if report.proof_checker_stdout is not None:
        stdout_path = out_receipt_path.parent / "drat_trim.stdout.txt"
        stdout_path.write_text(report.proof_checker_stdout, encoding="utf-8")
        checker_stdout_sha = compute_sha256(stdout_path)
    preserved = PreservedReceipt(
        run_id=run_id,
        head_sha=head_sha,
        problem_id=problem_id,
        kind="unsat_drat",
        artifact_sha256=report.cnf_sha256,
        proof_sha256=report.proof_sha256,
        checker_stdout_sha256=checker_stdout_sha,
        image_digest=image_digest,
        verified=report.passed,
        detail=report.independent_check_detail,
    )
    out_receipt_path.write_text(preserved.model_dump_json(indent=2) + "\n", encoding="utf-8")
    return preserved, report


# The one name a campaign retains its exact-witness receipt under, beside the witness itself.
EXACT_WITNESS_RECEIPT_NAME = "exact_witness_receipt.json"


def preserve_exact_witness_receipt(
    *,
    run_id: str,
    head_sha: str,
    problem_id: str,
    artifact_path: Path,
    independent_verifier: Callable[[Path], tuple[bool, str]],
    out_receipt_path: Path,
) -> PreservedReceipt:
    """Independently re-verify an untrusted exact-arithmetic witness and preserve its receipt."""
    artifact_sha = compute_sha256(artifact_path)
    verified, detail = independent_verifier(artifact_path)
    preserved = PreservedReceipt(
        run_id=run_id,
        head_sha=head_sha,
        problem_id=problem_id,
        kind="exact_witness",
        artifact_sha256=artifact_sha,
        verified=verified,
        detail=detail,
    )
    out_receipt_path.parent.mkdir(parents=True, exist_ok=True)
    out_receipt_path.write_text(preserved.model_dump_json(indent=2) + "\n", encoding="utf-8")
    return preserved


class Z3CheckReceipt(BaseModel):
    """Typed Z3 solver check separating SAT/UNSAT/UNKNOWN and asserting zero scope leakage."""

    model_config = STRICT_CONFIG

    mode: Literal["one_shot", "scoped_push_pop"]
    status: Literal["SAT", "UNSAT", "UNKNOWN"]
    witness_verified: bool
    leaked_assertions_detected: bool
    detail: str = Field(min_length=1)

    @model_validator(mode="after")
    def _validate_z3_invariants(self) -> Z3CheckReceipt:
        if self.status == "UNKNOWN" and self.witness_verified:
            raise ValueError("UNKNOWN Z3 result cannot set witness_verified=True")
        return self


class FlintCheckReceipt(BaseModel):
    """Typed FLINT check distinguishing exact integer/rational types from Arb intervals."""

    model_config = STRICT_CONFIG

    numeric_kind: Literal["exact_fmpz_fmpq", "arb_interval"]
    conclusion: Literal["PROVED", "REFUTED", "INCONCLUSIVE"]
    interval_contains_zero: bool = False
    detail: str = Field(min_length=1)

    @model_validator(mode="after")
    def _validate_arb_inconclusive(self) -> FlintCheckReceipt:
        if (
            self.numeric_kind == "arb_interval"
            and self.interval_contains_zero
            and self.conclusion != "INCONCLUSIVE"
        ):
            raise ValueError(
                "Inconclusive Arb midpoint-radius interval containing zero must report "
                "conclusion='INCONCLUSIVE', never PROVED or REFUTED"
            )
        return self
