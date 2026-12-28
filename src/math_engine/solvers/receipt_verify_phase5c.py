"""Semantic disk receipt replay workers for Phase 5C exact SDP solver."""

from __future__ import annotations

from pathlib import Path

from math_engine.solvers.contracts import ClaimScope, MonotonicBudget, SolverInput
from math_engine.solvers.exact_sdp_cert import (
    ALLOWED_SDP_CLAIM_SCOPES,
    ExactSdpFlagCertificateArtifact,
    ExactSdpFlagProblem,
)
from math_engine.solvers.exact_sdp_verify import verify_sdp_receipt_on_disk
from math_engine.solvers.receipt_verify_workers import (
    check_regular_sha,
    parse_and_check_preserved_receipt,
    run_bounded_replay,
)
from math_engine.solvers.registration import ReceiptReplay, ReceiptReplayOutcome, ReplayMode


def verify_sdp_receipt(
    receipt_file: Path,
    req: SolverInput,
    claimed_scope: ClaimScope,
    budget: MonotonicBudget,
) -> ReceiptReplayOutcome:
    """Semantically verify an exact FLINT rational SDP/flag-algebra certificate receipt."""
    if claimed_scope not in ALLOWED_SDP_CLAIM_SCOPES:
        return ReceiptReplayOutcome.rejected(
            f"Solver 'exact_rational_sdp_cert' cannot verify scope={claimed_scope.value!r}"
        )
    receipt, msg = parse_and_check_preserved_receipt(
        receipt_file, req, frozenset({"exact_witness"})
    )
    if receipt is None:
        return ReceiptReplayOutcome.rejected(msg)
    cert_file = receipt_file.parent / "exact_sdp_certificate.json"
    ok_sha, sha_msg = check_regular_sha(
        cert_file, receipt.artifact_sha256, "Exact SDP certificate"
    )
    if not ok_sha:
        return ReceiptReplayOutcome.rejected(sha_msg)
    art = ExactSdpFlagCertificateArtifact.model_validate_json(
        cert_file.read_text(encoding="utf-8")
    )
    prob = ExactSdpFlagProblem.model_validate_json(req.payload_json)
    if art.problem_key != req.problem_key or art.problem != prob:
        return ReceiptReplayOutcome.rejected(
            "Sealed SDP certificate does not match requested SolverInput"
        )
    if claimed_scope is not art.claim_scope:
        return ReceiptReplayOutcome.rejected(
            f"SDP claim_scope={claimed_scope.value!r} != artifact {art.claim_scope.value!r}"
        )
    return run_bounded_replay(
        "exact_sdp",
        cert_file,
        receipt_file.parent / "solver_input_payload.json",
        budget,
        req.max_memory_mb,
    )


SDP_RECEIPT_REPLAY = ReceiptReplay(
    verify=verify_sdp_receipt, modes=(ReplayMode("exact_sdp", verify_sdp_receipt_on_disk),)
)
