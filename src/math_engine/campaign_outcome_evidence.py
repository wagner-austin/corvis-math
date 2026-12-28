"""Dual-kernel and host-kernel evidence checks for evidence-bound campaign outcomes."""

from __future__ import annotations

import hashlib
from collections.abc import Sequence
from pathlib import Path

from pydantic import ValidationError

from erdos_verifier.lean_constant_audit import campaign_requires_forbidden_constants
from erdos_verifier.ndjson_cert import ALLOWED_EXPORT_AXIOM_SET, PINNED_CORE_REF_SHA256
from erdos_verifier.ndjson_closure import compute_statement_closure_excluded_premises
from erdos_verifier.ndjson_parse import ExportCertificateError, parse_lean4export_ndjson_bytes
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.adapters.store import CampaignInputFormatError, CampaignStore
from math_engine.adapters.verifiers import (
    EXACT_WITNESS_RECEIPT_NAME as _WITNESS_RECEIPT,
)
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.brain.state import CampaignState
from math_engine.campaign_models import (
    CampaignRunSummary,
    CampaignTargetSpec,
    spec_split_forbidden_constants,
)
from math_engine.host_verification_models import (
    HostExactWitnessVerificationReceipt,
    HostKernelVerificationReceipt,
)

PROMOTING_DIR_SUFFIX = ".promoting"
HOST_EXACT_WITNESS_RECEIPT_REL = "host_exact_witness_verification.json"

__all__ = [
    "HOST_EXACT_WITNESS_RECEIPT_REL",
    "PROMOTING_DIR_SUFFIX",
    "is_final_audit_authorized",
    "load_host_kernel_verification_receipt",
    "missing_dual_kernel_evidence",
    "missing_theorem_evidence",
    "promoting_dir_path",
    "proof_blob_matches_host_receipt",
    "validate_campaign_journal",
]


def _regular_file_sha256_matches(path: Path, expected_sha256: str) -> bool:
    """Return True iff `path` is a regular non-symlink file whose SHA-256 equals expected."""
    if path.is_symlink() or not path.is_file():
        return False
    return hashlib.sha256(path.read_bytes()).hexdigest() == expected_sha256


def proof_blob_matches_host_receipt(
    campaign_dir: Path,
    state: CampaignState,
    rec: HostKernelVerificationReceipt,
) -> bool:
    """Verify host receipt's proof_blob_sha256 binds state.json and the sealed blob on disk."""
    expected_blob_rel = f"sealed_artifacts/{rec.proof_blob_sha256}.blob"
    if (
        rec.proof_blob_sha256 != state.sealed_artifact_sha256
        or state.sealed_blob_rel_path != expected_blob_rel
    ):
        return False
    return _regular_file_sha256_matches(campaign_dir / expected_blob_rel, rec.proof_blob_sha256)


def load_host_kernel_verification_receipt(
    campaign_dir: Path,
) -> HostKernelVerificationReceipt | None:
    """Load `host_kernel_verification.json` when present, refusing symlinks or invalid files."""
    path = campaign_dir / "host_kernel_verification.json"
    if not path.exists() and not path.is_symlink():
        return None
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"host_kernel_verification.json is not a regular file: {path}")
    return HostKernelVerificationReceipt.model_validate_json(path.read_bytes())


def promoting_dir_path(campaign_dir: Path) -> Path:
    """Return the fixed sibling staging-commit path for an active host promotion."""
    return campaign_dir.parent / f".{campaign_dir.name}{PROMOTING_DIR_SUFFIX}"


def validate_campaign_journal(campaign_dir: Path, state: CampaignState) -> str | None:
    """Verify journal.jsonl parses strictly as JournalEntry rows with no orphan or bad receipts."""
    store = CampaignStore(campaign_dir)
    try:
        entries = store.read_journal()
    except (CampaignInputFormatError, UnicodeDecodeError) as exc:
        return f"Malformed journal.jsonl at {campaign_dir / 'journal.jsonl'}: {exc}"
    intent_keys: set[tuple[str, int]] = set()
    for entry in entries:
        if entry.kind == "intent" and entry.intent is not None:
            intent_keys.add((entry.intent.run_id, entry.intent.sequence_id))
    for entry in entries:
        if entry.kind == "receipt" and entry.receipt is not None:
            key = (entry.receipt.run_id, entry.receipt.intent_sequence_id)
            if key not in intent_keys:
                return f"journal contains orphan receipt without matching intent: {key}"
    report = store.recover_unpaired_intents(
        last_committed_sequence_id=state.last_committed_sequence_id
    )
    if report.mismatched_receipts:
        return "journal contains receipt(s) mismatched with their dispatched intent"
    if report.uncommitted_receipts:
        return (
            "journal contains uncommitted receipt(s) beyond "
            f"state.last_committed_sequence_id={state.last_committed_sequence_id}"
        )
    return None


def _missing_host_kernel_evidence(
    state: CampaignState,
    campaign_dir: Path,
    *,
    canonical_prop: str,
    export_sha256: str | None,
    statement_sha256: str | None,
    expected_targets: tuple[str, ...],
    expected_excluded: tuple[str, ...],
    expected_statement_ref_sha256: str | None = None,
) -> str | None:
    path = campaign_dir / "host_kernel_verification.json"
    if path.is_symlink() or not path.is_file():
        return "host kernel verification receipt"
    try:
        rec = HostKernelVerificationReceipt.model_validate_json(path.read_bytes())
    except (OSError, ValidationError):
        return "host kernel verification receipt"
    receipt = state.dual_kernel_receipt
    retained = receipt.retained_artifact_dir if receipt is not None else None
    exp_path = (campaign_dir / retained / "_TargetExport.ndjson") if retained else None
    if exp_path is None or exp_path.is_symlink() or not exp_path.is_file():
        return "host kernel verification receipt"
    exp_bytes = exp_path.read_bytes()
    actual_exp_sha = hashlib.sha256(exp_bytes).hexdigest()
    try:
        export_env = parse_lean4export_ndjson_bytes(exp_bytes, source_label=str(exp_path))
        expected_border = compute_statement_closure_excluded_premises(
            export_env, canonical_prop, expected_excluded
        )
    except ExportCertificateError:
        return "host kernel verification receipt"
    ref_ok = (
        expected_statement_ref_sha256 is None
        or rec.statement_ref_sha256 == expected_statement_ref_sha256
    )
    if not proof_blob_matches_host_receipt(campaign_dir, state, rec):
        return "host kernel verification receipt sealed blob binding"
    ok = (
        rec.verified
        and rec.export_ndjson_sha256 == actual_exp_sha
        and rec.export_ndjson_sha256 == export_sha256
        and rec.statement_sha256 == statement_sha256
        and rec.core_ref_sha256 == PINNED_CORE_REF_SHA256
        and ref_ok
        and set((*expected_targets, *expected_excluded)).issubset(
            rec.forbidden_constants_checked
        )
        and rec.statement_closure_excluded_premises == expected_border
        and set(rec.axioms).issubset(ALLOWED_EXPORT_AXIOM_SET)
    )
    return None if ok else "host kernel verification receipt"


def missing_dual_kernel_evidence(
    state: CampaignState,
    spec: CampaignTargetSpec,
    campaign_dir: Path,
    *,
    require_host_verification: bool = True,
    expected_statement_ref_sha256: str | None = None,
) -> str | None:
    """Name the first dual-kernel certificate item absent or disagreeing, or None when whole."""
    receipt = state.dual_kernel_receipt
    locked_sha = state.primary_statement_sha256()
    closure_sha = state.current_lock_closure_sha256()
    if receipt is None or not receipt.dual_kernel_certified:
        return "certified dual-kernel receipt"
    gaps = (
        (locked_sha is None or receipt.statement_sha256 != locked_sha, "receipt statement"),
        (
            receipt.lock_closure_sha256 is None or receipt.lock_closure_sha256 != closure_sha,
            "receipt lock closure",
        ),
        (receipt.proof_artifact_sha256 != state.sealed_artifact_sha256, "receipt proof artifact"),
        (receipt.retained_artifact_dir is None, "retained certificate directory"),
        (receipt.export_ndjson_sha256 is None, "export certificate hash"),
        (receipt.config_json_sha256 is None, "kernel config hash"),
        (receipt.kernel_stdout_sha256 is None, "kernel output hash"),
    )
    first_gap = next((name for missing, name in gaps if missing), None)
    if first_gap is not None:
        return first_gap
    require_forbidden = campaign_requires_forbidden_constants(
        is_model_arm=spec.proposer_id is not None,
        problem_id=spec.problem_id,
        primary_source_url=spec.primary_source_url,
        excluded_premises=spec.retrieval_excluded_premises,
    )
    try:
        split_forb = spec_split_forbidden_constants(spec, require_non_empty=require_forbidden)
    except ValueError:
        return "non-empty forbidden_constants set covering target and excluded premises"
    expected_forbidden = split_forb.all_constants
    if require_host_verification:
        host_gap = _missing_host_kernel_evidence(
            state,
            campaign_dir,
            canonical_prop=spec.canonical_prop,
            export_sha256=receipt.export_ndjson_sha256,
            statement_sha256=locked_sha,
            expected_targets=split_forb.target_constants,
            expected_excluded=split_forb.excluded_premises,
            expected_statement_ref_sha256=expected_statement_ref_sha256,
        )
        if host_gap is not None:
            return host_gap
    if expected_forbidden:
        report_path = campaign_dir / "lean_verification_receipt.json"
        try:
            lean_report = SharedLeanVerificationReport.model_validate_json(
                report_path.read_bytes()
            )
        except (OSError, ValidationError):
            return "lean verification receipt recording forbidden_constants_checked"
        checked_set = set(lean_report.forbidden_constants_checked)
        if not lean_report.passed or not set(expected_forbidden).issubset(checked_set):
            return "forbidden_constants_checked covering target and excluded premises"
    return None


def _missing_host_witness_evidence(
    state: CampaignState, spec: CampaignTargetSpec, campaign_dir: Path
) -> str | None:
    """Verify host-owned `host_exact_witness_verification.json` and live witness digest."""
    host_path = campaign_dir / HOST_EXACT_WITNESS_RECEIPT_REL
    if host_path.is_symlink() or not host_path.is_file():
        return "host exact-witness verification receipt"
    try:
        host_rec = HostExactWitnessVerificationReceipt.model_validate_json(host_path.read_bytes())
    except (OSError, ValidationError):
        return "host exact-witness verification receipt"
    if (
        not host_rec.verified
        or host_rec.problem_id != spec.problem_id
        or host_rec.witness_rel_path != spec.exact_witness_file_rel
        or host_rec.witness_sha256 != state.sealed_artifact_sha256
        or host_rec.verifier_cmd != spec.exact_witness_verifier_cmd
    ):
        return "matching host exact-witness verification receipt"
    witness_path = campaign_dir / host_rec.witness_rel_path
    if not _regular_file_sha256_matches(witness_path, host_rec.witness_sha256):
        return "host witness file digest matching host verification receipt"
    return None


def _missing_witness_evidence(
    state: CampaignState,
    spec: CampaignTargetSpec,
    campaign_dir: Path,
    *,
    require_host_verification: bool = True,
) -> str | None:
    """Name the exact-witness receipt item absent or disagreeing, or None when it binds."""
    if (campaign_dir / "second_kernel_artifacts" / "_TargetExport.ndjson").exists():
        return "unmixed exact-witness route (unexpected _TargetExport.ndjson)"
    receipt_path = campaign_dir / _WITNESS_RECEIPT
    try:
        receipt = PreservedReceipt.model_validate_json(receipt_path.read_bytes())
    except (OSError, ValidationError):
        return f"verified {_WITNESS_RECEIPT}"
    if (
        receipt.kind != "exact_witness"
        or not receipt.verified
        or receipt.problem_id != spec.problem_id
    ):
        return f"verified {_WITNESS_RECEIPT}"
    # The witness file itself is the agenda's to re-hash against the sealed digest.
    if receipt.artifact_sha256 != state.sealed_artifact_sha256:
        return "witness receipt artifact"
    if require_host_verification:
        return _missing_host_witness_evidence(state, spec, campaign_dir)
    return None


def missing_theorem_evidence(
    summary: CampaignRunSummary,
    state: CampaignState,
    spec: CampaignTargetSpec,
    campaign_dir: Path,
    *,
    require_host_verification: bool = True,
    expected_statement_ref_sha256: str | None = None,
    require_final_audit: bool = True,
    allow_witness_route: bool = True,
) -> str | None:
    """Name the first piece of theorem evidence absent or disagreeing, or None when complete."""
    witness_route = (
        allow_witness_route
        and bool(spec.exact_witness_verifier_cmd)
        and spec.exact_witness_file_rel is not None
        and state.sealed_artifact_rel_path == spec.exact_witness_file_rel
        and state.dual_kernel_receipt is None
    )
    missing_route = (
        _missing_witness_evidence(
            state,
            spec,
            campaign_dir,
            require_host_verification=require_host_verification,
        )
        if witness_route
        else missing_dual_kernel_evidence(
            state,
            spec,
            campaign_dir,
            require_host_verification=require_host_verification,
            expected_statement_ref_sha256=expected_statement_ref_sha256,
        )
    )
    if missing_route is not None:
        return missing_route
    locked_sha = state.primary_statement_sha256()
    closure_sha = state.current_lock_closure_sha256()
    audit_gaps: tuple[tuple[bool, str], ...] = (
        (
            (not state.final_audit_passed, "final independent audit"),
            (state.final_audit_artifact_sha256 != state.sealed_artifact_sha256, "audited artifact"),
        )
        if require_final_audit
        else (
            (state.final_audit_passed, "unexpected final_audit_passed on unaudited summary"),
            (
                state.final_audit_artifact_sha256 is not None,
                "unexpected final_audit_artifact_sha256 on unaudited summary",
            ),
        )
    )
    gaps = (
        (state.sealed_artifact_rel_path is None, "sealed artifact path"),
        (state.sealed_blob_rel_path is None, "sealed blob"),
        *audit_gaps,
        (summary.statement_sha256 != locked_sha, "summary statement"),
        (summary.lock_closure_sha256 != closure_sha, "summary lock closure"),
        (summary.sealed_artifact_sha256 != state.sealed_artifact_sha256, "summary artifact"),
    )
    return next((name for missing, name in gaps if missing), None)


def is_final_audit_authorized(
    final_audit_artifact_sha256: str | None,
    authorized_final_audit_shas: Sequence[str],
) -> bool:
    """Return True iff `final_audit_artifact_sha256` was explicitly authorized by the host."""
    return (
        final_audit_artifact_sha256 is not None
        and final_audit_artifact_sha256 in frozenset(authorized_final_audit_shas)
    )
