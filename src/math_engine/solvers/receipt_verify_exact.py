"""Consumer replay for the fixed-scope exact witnesses: LP certificate, symbolic, native search."""

from __future__ import annotations

from pathlib import Path

from math_engine.solvers.contracts import ClaimScope, MonotonicBudget, SolverInput
from math_engine.solvers.exact_lp_cert import (
    ExactLpCertificateArtifact,
    ExactLpCertificateProblem,
    verify_lp_certificate_artifact,
)
from math_engine.solvers.native_runner import (
    NativeSearchSpec,
    NativeWitnessPayload,
    verify_witness_matches_spec,
)
from math_engine.solvers.receipt_verify_workers import (
    check_regular_sha,
    parse_and_check_preserved_receipt,
    refuse_unless_scope,
    run_bounded_replay,
)
from math_engine.solvers.registration import ReceiptReplay, ReceiptReplayOutcome, ReplayMode
from math_engine.solvers.symbolic_elim import (
    SymbolicElimCertificateArtifact,
    SymbolicElimProblem,
    verify_root_bound_elimination,
)


def verify_lp_receipt(
    receipt_file: Path, req: SolverInput, claimed_scope: ClaimScope, budget: MonotonicBudget
) -> ReceiptReplayOutcome:
    """Semantically verify an exact-rational LP certificate receipt."""
    refusal = refuse_unless_scope(
        "exact_rational_lp_cert", claimed_scope, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
    )
    if refusal is not None:
        return refusal
    receipt, msg = parse_and_check_preserved_receipt(
        receipt_file, req, frozenset({"exact_witness"})
    )
    if receipt is None:
        return ReceiptReplayOutcome.rejected(msg)
    cert_file = receipt_file.parent / "exact_lp_certificate.json"
    ok_sha, sha_msg = check_regular_sha(cert_file, receipt.artifact_sha256, "LP certificate")
    if not ok_sha:
        return ReceiptReplayOutcome.rejected(sha_msg)
    art = ExactLpCertificateArtifact.model_validate_json(cert_file.read_text(encoding="utf-8"))
    prob = ExactLpCertificateProblem.model_validate_json(req.payload_json)
    if (
        art.problem_key != req.problem_key
        or art.matrix_a != prob.matrix_a
        or art.rhs_b != prob.rhs_b
        or art.obj_c != prob.obj_c
        or art.target_upper_bound != prob.target_upper_bound
        or art.transfer_margin != prob.transfer_margin
        or art.symmetric_pd_matrix != prob.symmetric_pd_matrix
    ):
        return ReceiptReplayOutcome.rejected(
            "Sealed LP certificate mathematical inputs do not match requested SolverInput"
        )
    return run_bounded_replay(
        "lp",
        cert_file,
        receipt_file.parent / "solver_input_payload.json",
        budget,
        req.max_memory_mb,
    )


def verify_symbolic_receipt(
    receipt_file: Path, req: SolverInput, claimed_scope: ClaimScope, budget: MonotonicBudget
) -> ReceiptReplayOutcome:
    """Semantically verify a symbolic determinant elimination receipt."""
    refusal = refuse_unless_scope(
        "symbolic_det_elimination", claimed_scope, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
    )
    if refusal is not None:
        return refusal
    receipt, msg = parse_and_check_preserved_receipt(
        receipt_file, req, frozenset({"exact_witness"})
    )
    if receipt is None:
        return ReceiptReplayOutcome.rejected(msg)
    wit_file = receipt_file.parent / "symbolic_elim_witness.json"
    ok_sha, sha_msg = check_regular_sha(wit_file, receipt.artifact_sha256, "Symbolic witness")
    if not ok_sha:
        return ReceiptReplayOutcome.rejected(sha_msg)
    art = SymbolicElimCertificateArtifact.model_validate_json(wit_file.read_text(encoding="utf-8"))
    prob = SymbolicElimProblem.model_validate_json(req.payload_json)
    if art.problem_key != req.problem_key or art.problem != prob:
        return ReceiptReplayOutcome.rejected(
            "Sealed symbolic elimination artifact does not match requested SolverInput"
        )
    return run_bounded_replay(
        "symbolic",
        wit_file,
        receipt_file.parent / "solver_input_payload.json",
        budget,
        req.max_memory_mb,
    )


def verify_native_receipt(
    receipt_file: Path, req: SolverInput, claimed_scope: ClaimScope, budget: MonotonicBudget
) -> ReceiptReplayOutcome:
    """Semantically verify a sandboxed C++20 native search witness receipt."""
    refusal = refuse_unless_scope(
        "native_cpp_combinatorial", claimed_scope, ClaimScope.FINITE_WITNESS
    )
    if refusal is not None:
        return refusal
    receipt, msg = parse_and_check_preserved_receipt(
        receipt_file, req, frozenset({"exact_witness"})
    )
    if receipt is None:
        return ReceiptReplayOutcome.rejected(msg)
    wit_file = receipt_file.parent / "native_witness.json"
    ok_sha, sha_msg = check_regular_sha(wit_file, receipt.artifact_sha256, "Native witness")
    if not ok_sha:
        return ReceiptReplayOutcome.rejected(sha_msg)
    wit = NativeWitnessPayload.model_validate_json(wit_file.read_text(encoding="utf-8"))
    NativeSearchSpec.model_validate_json(req.payload_json)
    if not wit.found:
        return ReceiptReplayOutcome.rejected("Sealed native witness has found=False")
    return run_bounded_replay(
        "native",
        wit_file,
        receipt_file.parent / "solver_input_payload.json",
        budget,
        req.max_memory_mb,
    )


def replay_lp_certificate(art_path: str, _payload_path: str) -> tuple[bool, str]:
    """Bounded-subprocess check: exact rational re-verification of a sealed LP certificate."""
    return verify_lp_certificate_artifact(
        ExactLpCertificateArtifact.model_validate_json(Path(art_path).read_text(encoding="utf-8"))
    )


def replay_symbolic_elimination(art_path: str, _payload_path: str) -> tuple[bool, str]:
    """Bounded-subprocess check: root-bound elimination of a sealed symbolic artifact."""
    art = SymbolicElimCertificateArtifact.model_validate_json(
        Path(art_path).read_text(encoding="utf-8")
    )
    ok, _det, msg = verify_root_bound_elimination(art.problem)
    return ok, msg


def replay_native_witness(art_path: str, payload_path: str) -> tuple[bool, str]:
    """Bounded-subprocess check: a sealed native witness against the sealed search spec."""
    wit = NativeWitnessPayload.model_validate_json(Path(art_path).read_text(encoding="utf-8"))
    spec = NativeSearchSpec.model_validate_json(Path(payload_path).read_text(encoding="utf-8"))
    return verify_witness_matches_spec(wit, spec)


LP_RECEIPT_REPLAY = ReceiptReplay(
    verify=verify_lp_receipt, modes=(ReplayMode("lp", replay_lp_certificate),)
)
SYMBOLIC_RECEIPT_REPLAY = ReceiptReplay(
    verify=verify_symbolic_receipt, modes=(ReplayMode("symbolic", replay_symbolic_elimination),)
)
NATIVE_RECEIPT_REPLAY = ReceiptReplay(
    verify=verify_native_receipt, modes=(ReplayMode("native", replay_native_witness),)
)
