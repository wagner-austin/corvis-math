"""Disk-observation helpers re-hashing locked statements, sealed blobs, and certificates."""

from __future__ import annotations

from pathlib import Path

from erdos_verifier.lock import compute_sha256, create_statement_lock
from erdos_verifier.models import StatementLock
from math_engine.brain.state import (
    CampaignState,
    CampaignView,
    DualKernelReceipt,
    lock_closure_sha256,
)
from math_engine.campaign_models import CampaignTargetSpec


def observe_sealed_hashes(
    campaign_dir: Path,
    artifact_rel_path: str | None,
    blob_rel_path: str | None,
) -> tuple[str | None, str | None]:
    """Re-hash live sealed source/witness file and its content-addressed blob from disk."""
    obs_art: str | None = None
    if artifact_rel_path is not None:
        p = campaign_dir / artifact_rel_path
        obs_art = compute_sha256(p) if p.is_file() else ("0" * 64)
    obs_blob: str | None = None
    if blob_rel_path is not None:
        bp = campaign_dir / blob_rel_path
        obs_blob = compute_sha256(bp) if bp.is_file() else ("0" * 64)
    return obs_art, obs_blob


def _retained_certificate_pins(receipt: DualKernelReceipt) -> tuple[tuple[str, str], ...]:
    """Each retained certificate file the receipt pins, with its pinned digest."""
    pins = (
        ("_TargetExport.ndjson", receipt.export_ndjson_sha256),
        ("nanoda_config.json", receipt.config_json_sha256),
        ("nanoda.stdout.txt", receipt.kernel_stdout_sha256),
    )
    return tuple((name, sha) for name, sha in pins if sha is not None)


def _retained_certificate_dir(campaign_dir: Path, rel: str) -> tuple[Path | None, str | None]:
    """The certificate dir, or None and why the recorded path is forbidden (one rule for all)."""
    rel_dir = Path(rel)
    if rel_dir.is_absolute() or ".." in rel_dir.parts:
        return None, f"Retained certificate dir must be campaign-relative: {rel_dir}"
    resolved_root = campaign_dir.resolve()
    cert_dir = (resolved_root / rel_dir).resolve()
    if not cert_dir.is_relative_to(resolved_root):
        return None, f"Retained certificate dir escapes campaign_dir: {rel_dir}"
    return cert_dir, None


def missing_retained_certificate_files(
    campaign_dir: Path, receipt: DualKernelReceipt | None
) -> tuple[str, ...]:
    """Pinned retained certificate files absent from a campaign-relative certificate dir.

    Absence (an export the container transport never shipped, or one awaiting rehydration) is
    an infrastructure gap a launcher can refuse before running. A present file with another
    digest, or a directory outside the campaign, is drift that only the agenda judges.
    """
    if receipt is None or receipt.retained_artifact_dir is None:
        return ()
    cert_dir, _forbidden = _retained_certificate_dir(campaign_dir, receipt.retained_artifact_dir)
    if cert_dir is None:
        return ()
    return tuple(
        name
        for name, _sha in _retained_certificate_pins(receipt)
        if not (cert_dir / name).is_file()
    )


def verify_retained_certificate_bundle(
    campaign_dir: Path,
    receipt: DualKernelReceipt | None,
) -> tuple[bool, str | None]:
    """Re-hash every retained second-kernel certificate artifact strictly under `campaign_dir`."""
    if receipt is None or receipt.retained_artifact_dir is None:
        return True, None
    cert_dir, forbidden = _retained_certificate_dir(campaign_dir, receipt.retained_artifact_dir)
    if cert_dir is None:
        return False, forbidden
    for fname, expected in _retained_certificate_pins(receipt):
        target = cert_dir / fname
        if not target.is_file():
            return False, f"Retained certificate file missing: {fname}"
        actual = compute_sha256(target)
        if actual != expected:
            return False, f"Retained certificate drift in {fname}: {actual} != {expected}"
    return True, None


def observe_lock_hashes(
    lock: StatementLock,
    campaign_dir: Path,
    lean_base_dir: Path,
    *,
    spec: CampaignTargetSpec | None = None,
) -> tuple[str, str]:
    """Re-hash canonical statement file and entire StatementLock closure from disk."""
    canonical_entry = next(
        e
        for e in lock.statement_files
        if ".".join(Path(e.path).with_suffix("").parts) == lock.canonical_module
    )
    canonical_path = campaign_dir / canonical_entry.path
    observed_stmt = compute_sha256(canonical_path) if canonical_path.is_file() else ("0" * 64)
    try:
        live_lock = create_statement_lock(
            root_dir=campaign_dir,
            problem_id=spec.problem_id if spec is not None else lock.problem_id,
            variant=spec.variant if spec is not None else lock.variant,
            canonical_module=spec.canonical_module if spec is not None else lock.canonical_module,
            canonical_prop=spec.canonical_prop if spec is not None else lock.canonical_prop,
            lean_toolchain=(lean_base_dir / "lean-toolchain").read_text(encoding="utf-8").strip(),
            lake_manifest_sha256=compute_sha256(lean_base_dir / "lake-manifest.json"),
            relative_paths=(
                spec.statement_relative_paths
                if spec is not None
                else tuple(e.path for e in lock.statement_files)
            ),
            primary_source_url=(
                spec.primary_source_url if spec is not None else lock.primary_source_url
            ),
            primary_source_locator=(
                spec.primary_source_locator if spec is not None else lock.primary_source_locator
            ),
        )
        observed_closure = lock_closure_sha256(live_lock)
    except (OSError, ValueError):
        observed_closure = "0" * 64
    return observed_stmt, observed_closure


def build_campaign_view(
    *,
    run_id: str,
    lock: StatementLock,
    state: CampaignState,
    spec: CampaignTargetSpec,
    campaign_dir: Path,
    lean_base_dir: Path,
    axiom_violation_reason: str | None,
) -> CampaignView:
    """Build an immutable CampaignView snapshot re-hashing live lock, sealed blobs, and certs."""
    observed_stmt, observed_closure = observe_lock_hashes(
        lock, campaign_dir, lean_base_dir, spec=spec
    )
    obs_art, obs_blob = observe_sealed_hashes(
        campaign_dir, state.sealed_artifact_rel_path, state.sealed_blob_rel_path
    )
    cert_ok, cert_detail = verify_retained_certificate_bundle(
        campaign_dir, state.dual_kernel_receipt
    )
    axiom_violated = axiom_violation_reason in {
        "STATIC_AUDIT_FAILED",
        "ALL_OWNED_AUDIT_FAILED",
        "DISALLOWED_AXIOMS",
        "SECOND_KERNEL_REJECT",
    }
    return CampaignView(
        run_id=run_id,
        observed_statement_sha256=observed_stmt,
        observed_lock_closure_sha256=observed_closure,
        observed_sealed_artifact_sha256=obs_art,
        observed_sealed_blob_sha256=obs_blob,
        certificate_bundle_intact=cert_ok,
        certificate_bundle_detail=cert_detail,
        axiom_violation_detected=axiom_violated,
        axiom_violation_detail=axiom_violation_reason,
    )
