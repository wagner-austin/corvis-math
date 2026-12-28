"""Deterministic byte-exact rehydration for reproducible Lean second-kernel NDJSON exports.

Proves clean-checkout replay without tracking multi-megabyte `_TargetExport.ndjson` blobs in
git: under the pinned container image, `verify_shared_lean_proof` reproduces every campaign
and demo `_TargetExport.ndjson` byte-for-byte identically, verified in staging BEFORE atomic
publication so any digest, image-pin, or bundle failure leaves prior destinations untouched.
"""

from __future__ import annotations

import hashlib
import os
import secrets
import shutil
import tempfile
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, Field

from erdos_verifier.lock import compute_sha256
from erdos_verifier.models import StatementLock
from erdos_verifier.sat_verify import CommandRunner
from math_engine.adapters.lean_verifier import SecondKernelRunner, verify_shared_lean_proof
from math_engine.brain.state import CampaignState
from math_engine.campaign_lock_observe import verify_retained_certificate_bundle
from math_engine.campaign_models import CampaignTargetSpec
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.scorecard_models import LedgerIntegrityError

ExportTargetKind = Literal["campaign", "lean_demo"]
ExportRehydrateRefusalCode = Literal["DESTINATION_UNWRITABLE"]


class ExportRehydrateRefusalError(Exception):
    """Typed fail-closed refusal when an export destination cannot be written safely."""

    def __init__(
        self,
        code: ExportRehydrateRefusalCode,
        *,
        target_id: str,
        destination: Path,
        detail: str,
        action: str,
    ) -> None:
        super().__init__(f"{code} ({target_id}): {detail}")
        self.code: ExportRehydrateRefusalCode = code
        self.target_id = target_id
        self.destination = destination
        self.detail = detail
        self.action = action


class ExportManifestEntry(BaseModel):
    """Deterministic regeneration recipe and SHA-256 pin for one `_TargetExport.ndjson`."""

    model_config = STRICT_CONFIG

    target_id: str = Field(min_length=1)
    kind: ExportTargetKind
    target_dir_rel: str = Field(min_length=1)
    export_rel_path: str = Field(min_length=1)
    export_ndjson_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    export_bytes: int = Field(ge=1)
    pinned_image_digest: str = Field(min_length=1)
    lock_rel_path: str | None = None
    statement_root_rel: str | None = None
    proof_rel_path: str | None = None
    proof_module: str | None = None
    proof_declaration: str | None = None


class ExportManifestBundle(BaseModel):
    """SHA-256-sealed manifest of all byte-reproducible second-kernel NDJSON exports."""

    model_config = STRICT_CONFIG

    schema_version: int = Field(default=1, ge=1)
    pinned_image_digest: str = Field(min_length=1)
    entries: tuple[ExportManifestEntry, ...] = Field(min_length=1)
    manifest_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")


class ExportPin(BaseModel):
    """The exact image id a retained export replays under, and the directory it writes."""

    model_config = STRICT_CONFIG

    image_digest: str = Field(pattern=r"^sha256:[0-9a-f]{64}$")
    target_dir_rel: str = Field(min_length=1)


class RehydrationResult(BaseModel):
    """Per-target clean-checkout regeneration and SHA-256 verification receipt."""

    model_config = STRICT_CONFIG

    target_id: str = Field(min_length=1)
    export_path: str = Field(min_length=1)
    expected_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    actual_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    actual_bytes: int | None = Field(default=None, ge=0)
    exact_match: bool
    bundle_verified: bool
    detail: str = Field(min_length=1)


def compute_export_manifest_sha256(bundle: ExportManifestBundle) -> str:
    """Compute a deterministic SHA-256 digest over an ExportManifestBundle."""
    payload = bundle.model_copy(update={"manifest_sha256": "0" * 64}).model_dump_json()
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def load_export_manifest_bundle(path: Path) -> ExportManifestBundle:
    """Strictly load and SHA-256 seal-verify an ExportManifestBundle from disk."""
    bundle = ExportManifestBundle.model_validate_json(path.read_text(encoding="utf-8"))
    expected = compute_export_manifest_sha256(bundle)
    if bundle.manifest_sha256 != expected:
        raise LedgerIntegrityError(
            f"ExportManifestBundle SHA-256 mismatch at {path}: "
            f"stored={bundle.manifest_sha256[:16]} computed={expected[:16]}"
        )
    return bundle


def _resolve_executing_image_digest(explicit: str | None) -> str | None:
    if explicit is not None:
        return explicit
    return os.environ.get("ERDOS_IMAGE_DIGEST")


def _unwritable_action(entry: ExportManifestEntry, destination: Path) -> str:
    return (
        f"run make rehydrate TARGET={entry.target_id}, which mounts {entry.target_dir_rel} "
        "writable through scripts/run_in_container.py --writable-subdir, or make "
        f"{destination.parent} writable; campaign state, certificate metadata, and any "
        "previous destination were left unchanged"
    )


def _is_readonly_filesystem(path: Path) -> bool:
    return bool(os.statvfs(path).f_flag & os.ST_RDONLY)


def _check_destination_writable(destination: Path, entry: ExportManifestEntry) -> None:
    """Fail closed before regeneration when `destination` cannot be written safely."""
    if destination.is_dir():
        raise ExportRehydrateRefusalError(
            "DESTINATION_UNWRITABLE",
            target_id=entry.target_id,
            destination=destination,
            detail=f"export destination is a directory: {destination}",
            action=_unwritable_action(entry, destination),
        )
    probe = destination.parent
    while not probe.exists():
        probe = probe.parent
    if not probe.is_dir():
        raise ExportRehydrateRefusalError(
            "DESTINATION_UNWRITABLE",
            target_id=entry.target_id,
            destination=destination,
            detail=f"destination ancestor is not a directory: {probe}",
            action=_unwritable_action(entry, destination),
        )
    if _is_readonly_filesystem(probe):
        raise ExportRehydrateRefusalError(
            "DESTINATION_UNWRITABLE",
            target_id=entry.target_id,
            destination=destination,
            detail=f"read-only filesystem at {probe}",
            action=_unwritable_action(entry, destination),
        )
    if not os.access(probe, os.W_OK | os.X_OK):
        raise ExportRehydrateRefusalError(
            "DESTINATION_UNWRITABLE",
            target_id=entry.target_id,
            destination=destination,
            detail=f"destination directory is not writable: {probe}",
            action=_unwritable_action(entry, destination),
        )


def _unlink_if_exists(path: Path | None) -> None:
    if path is not None and path.exists():
        path.unlink()


def _restore_backup(destination: Path, backup: Path | None) -> None:
    if backup is not None:
        os.replace(backup, destination)
    else:
        destination.unlink(missing_ok=True)


def _atomic_publish_with_rollback(
    staged_source: Path,
    destination: Path,
    *,
    entry: ExportManifestEntry,
    post_verify: tuple[Path, CampaignState] | None,
) -> tuple[bool, str | None]:
    """Atomically install `staged_source` at `destination`, rolling back on failure or error."""
    token = secrets.token_hex(4)
    sibling_stage = destination.parent / f".tmp_rehydrate_{token}"
    backup: Path | None = None
    try:
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(staged_source, sibling_stage)
        if destination.is_file():
            backup = destination.parent / f".bak_rehydrate_{token}"
            shutil.copyfile(destination, backup)
        os.replace(sibling_stage, destination)
    except OSError as exc:
        _unlink_if_exists(sibling_stage)
        _unlink_if_exists(backup)
        raise ExportRehydrateRefusalError(
            "DESTINATION_UNWRITABLE",
            target_id=entry.target_id,
            destination=destination,
            detail=f"failed writing export destination {destination}: {exc}",
            action=_unwritable_action(entry, destination),
        ) from exc
    if post_verify is None:
        if backup is not None:
            backup.unlink(missing_ok=True)
        return True, "ok"
    cdir, state = post_verify
    try:
        bundle_ok, bundle_err = verify_retained_certificate_bundle(cdir, state.dual_kernel_receipt)
    except BaseException:
        _restore_backup(destination, backup)
        raise
    if bundle_ok:
        if backup is not None:
            backup.unlink(missing_ok=True)
        return True, "ok"
    _restore_backup(destination, backup)
    return False, bundle_err


def rehydrate_export_entry(
    entry: ExportManifestEntry,
    *,
    repo_root: Path,
    lean_base_dir: Path,
    executing_image_digest: str | None = None,
    run_cmd: CommandRunner | None = None,
    second_kernel_runner: SecondKernelRunner | None = None,
) -> RehydrationResult:
    """Regenerate one `_TargetExport.ndjson` in staging, verify pin/digest, then publish."""
    export_path = repo_root / entry.export_rel_path
    active_digest = _resolve_executing_image_digest(executing_image_digest)
    if active_digest is None or active_digest != entry.pinned_image_digest:
        return RehydrationResult(
            target_id=entry.target_id,
            export_path=entry.export_rel_path,
            expected_sha256=entry.export_ndjson_sha256,
            exact_match=False,
            bundle_verified=False,
            detail=(
                f"Pinned image digest mismatch or absent: executing={active_digest!r} "
                f"!= pinned={entry.pinned_image_digest!r}"
            ),
        )

    with tempfile.TemporaryDirectory(prefix="corvis-rehydrate-") as tmp_str:
        tmp_out = Path(tmp_str)
        tmp_export = tmp_out / export_path.name
        post_verify: tuple[Path, CampaignState] | None = None
        if entry.kind == "campaign":
            cdir = repo_root / entry.target_dir_rel
            spec = CampaignTargetSpec.model_validate_json((cdir / "spec.json").read_text("utf-8"))
            state = CampaignState.model_validate_json((cdir / "state.json").read_text("utf-8"))
            assert state.statement_lock is not None
            assert spec.proof_file_rel is not None
            assert spec.proof_module is not None
            assert spec.proof_declaration is not None
            report = verify_shared_lean_proof(
                lock=state.statement_lock,
                statement_root=cdir,
                proof_file=cdir / spec.proof_file_rel,
                proof_module=spec.proof_module,
                proof_declaration=spec.proof_declaration,
                lean_base_dir=lean_base_dir,
                run_cmd=run_cmd,
                second_kernel_runner=second_kernel_runner,
                second_kernel_artifact_dir=tmp_out,
                sealed_proof_sha256=state.sealed_artifact_sha256,
            )
            post_verify = (cdir, state)
        else:
            assert (
                entry.lock_rel_path is not None
                and entry.statement_root_rel is not None
                and entry.proof_rel_path is not None
                and entry.proof_module is not None
                and entry.proof_declaration is not None
            )
            lock = StatementLock.model_validate_json(
                (repo_root / entry.lock_rel_path).read_text("utf-8")
            )
            report = verify_shared_lean_proof(
                lock=lock,
                statement_root=repo_root / entry.statement_root_rel,
                proof_file=repo_root / entry.proof_rel_path,
                proof_module=entry.proof_module,
                proof_declaration=entry.proof_declaration,
                lean_base_dir=lean_base_dir,
                run_cmd=run_cmd,
                second_kernel_runner=second_kernel_runner,
                second_kernel_artifact_dir=tmp_out,
            )

        if not report.passed or not tmp_export.is_file():
            return RehydrationResult(
                target_id=entry.target_id,
                export_path=entry.export_rel_path,
                expected_sha256=entry.export_ndjson_sha256,
                exact_match=False,
                bundle_verified=False,
                detail=f"Lean export regeneration failed: {report.failure_summary()}",
            )

        actual_sha = compute_sha256(tmp_export)
        actual_bytes = tmp_export.stat().st_size
        exact = actual_sha == entry.export_ndjson_sha256 and actual_bytes == entry.export_bytes
        if not exact:
            return RehydrationResult(
                target_id=entry.target_id,
                export_path=entry.export_rel_path,
                expected_sha256=entry.export_ndjson_sha256,
                actual_sha256=actual_sha,
                actual_bytes=actual_bytes,
                exact_match=False,
                bundle_verified=False,
                detail=(
                    f"Staging digest/size mismatch (destination untouched): "
                    f"got sha={actual_sha[:16]} bytes={actual_bytes}; "
                    f"an export sealed before the native driver must be rebuilt with "
                    f"the code revision that sealed it"
                ),
            )

        bundle_ok, bundle_err = _atomic_publish_with_rollback(
            tmp_export, export_path, entry=entry, post_verify=post_verify
        )
        detail = (
            "Rehydrated byte-identically and verified retained certificate bundle"
            if bundle_ok
            else f"Bundle verification failed (destination restored): {bundle_err}"
        )
        return RehydrationResult(
            target_id=entry.target_id,
            export_path=entry.export_rel_path,
            expected_sha256=entry.export_ndjson_sha256,
            actual_sha256=actual_sha,
            actual_bytes=actual_bytes,
            exact_match=True,
            bundle_verified=bundle_ok,
            detail=detail,
        )


def select_export_entries(
    bundle: ExportManifestBundle, target_id: str | None, manifest_path: Path
) -> tuple[ExportManifestEntry, ...]:
    """The entries a run selects (one target, or all), each held to the bundle's image pin."""
    selected = (
        tuple(e for e in bundle.entries if e.target_id == target_id)
        if target_id is not None
        else bundle.entries
    )
    if not selected:
        raise ValueError(f"Export target_id {target_id!r} not found in {manifest_path}")
    for entry in selected:
        if entry.pinned_image_digest != bundle.pinned_image_digest:
            raise LedgerIntegrityError(
                f"Entry {entry.target_id!r} image pin {entry.pinned_image_digest} "
                f"!= bundle pin {bundle.pinned_image_digest}"
            )
    return selected


def export_pin(manifest_path: Path, target_id: str) -> ExportPin:
    """The image and directory a replay of one target runs under, read from the sealed bundle.

    The launcher picks the replay's image from this before anything runs, so it comes
    through the same seal check and selection the replay itself applies.
    """
    bundle = load_export_manifest_bundle(manifest_path)
    selected = select_export_entries(bundle, target_id, manifest_path)
    if len(selected) != 1:
        raise LedgerIntegrityError(
            f"Export target_id {target_id!r} names {len(selected)} entries in {manifest_path}"
        )
    return ExportPin(
        image_digest=bundle.pinned_image_digest, target_dir_rel=selected[0].target_dir_rel
    )


def rehydrate_manifest_bundle(
    manifest_path: Path,
    *,
    repo_root: Path,
    lean_base_dir: Path,
    target_id: str | None = None,
    executing_image_digest: str | None = None,
    run_cmd: CommandRunner | None = None,
    second_kernel_runner: SecondKernelRunner | None = None,
) -> tuple[RehydrationResult, ...]:
    """Rehydrate all (or one selected) reproducible exports from a sealed manifest bundle."""
    bundle = load_export_manifest_bundle(manifest_path)
    active_digest = _resolve_executing_image_digest(executing_image_digest)
    if active_digest is None or active_digest != bundle.pinned_image_digest:
        raise LedgerIntegrityError(
            f"ExportManifestBundle image pin mismatch or absent: executing={active_digest!r} "
            f"!= bundle.pinned_image_digest={bundle.pinned_image_digest!r}"
        )
    selected = select_export_entries(bundle, target_id, manifest_path)
    for entry in selected:
        _check_destination_writable(repo_root / entry.export_rel_path, entry)
    return tuple(
        rehydrate_export_entry(
            entry,
            repo_root=repo_root,
            lean_base_dir=lean_base_dir,
            executing_image_digest=executing_image_digest,
            run_cmd=run_cmd,
            second_kernel_runner=second_kernel_runner,
        )
        for entry in selected
    )
