"""Copied retained campaigns rebound to a hermetic Lean base, for campaign outcome tests.

`campaigns/calibration_euclid` is a real completed, certified campaign, but its 10 MB
second-kernel export is not tracked and its lock closure binds the image's Lake manifest. A
bound copy keeps every retained file and record, replaces only the manifest digest with that of a
small synthetic Lean base, writes a small synthetic export, and rebinds the closure and export
digests to them. The frozen agenda then re-derives completion from a live re-hash of the copy
exactly as it does for the original under the pinned image, without Lean or the full export.
The copy also pins its own spec.json, as every campaign initialized since spec pinning does.
"""

from __future__ import annotations

import hashlib
import os
import shutil
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

import pytest

from erdos_verifier.ndjson_cert import PINNED_CORE_REF_SHA256
from erdos_verifier.sat_verify import CommandResult
from math_engine.brain.state import CampaignState, lock_closure_sha256
from math_engine.campaign_metadata import CampaignTelemetryMetadata, write_campaign_metadata
from math_engine.campaign_models import (
    CampaignRunSummary,
    CampaignTargetSpec,
    compute_spec_sha256,
)
from math_engine.host_verification_models import HostKernelVerificationReceipt

ROOT = Path(__file__).resolve().parents[1]
RETAINED_CAMPAIGNS = ROOT / "campaigns"
_LEAN_TOOLCHAIN = "leanprover/lean4:v4.33.1"


@dataclass(frozen=True)
class BoundCampaign:
    """A copied campaign directory and the synthetic Lean base its lock is bound to."""

    campaign_dir: Path
    lean_base_dir: Path


def make_fake_lean_base(tmp_path: Path) -> tuple[Path, str]:
    """A minimal Lean base (toolchain and Lake manifest) and its manifest digest."""
    base = tmp_path / "lean_base"
    base.mkdir(parents=True, exist_ok=True)
    (base / "lean-toolchain").write_text(_LEAN_TOOLCHAIN + "\n", encoding="utf-8")
    manifest = base / "lake-manifest.json"
    manifest.write_text('{"version": "1.1.0"}\n', encoding="utf-8")
    return base, hashlib.sha256(manifest.read_bytes()).hexdigest()


def put_second_kernel_on_path(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Put stand-in `lean4export` and `nanoda_bin` first on PATH, so the verifier takes its real
    retained second-kernel path; a fake command runner answers them via `second_kernel_result`.
    """
    bin_dir = tmp_path / "second_kernel_bin"
    bin_dir.mkdir()
    for name in ("lean4export", "nanoda_bin"):
        stand_in = bin_dir / name
        stand_in.write_text(f"#!/bin/sh\necho 'stand-in {name} never runs' >&2\nexit 97\n")
        stand_in.chmod(0o755)
    monkeypatch.setenv("PATH", f"{bin_dir}{os.pathsep}{os.environ.get('PATH', '')}")


def second_kernel_result(cmd: Sequence[str]) -> CommandResult | None:
    """Answer the verifier's real export and check commands as passing ones, else None."""
    if any(Path(arg).name == "lean4export" for arg in cmd):
        return CommandResult(0, '{"fixture": "second-kernel export"}\n', "")
    if cmd and Path(cmd[0]).name == "nanoda_bin":
        return CommandResult(0, "fixture: nanoda checked the export\n", "")
    return None


def load_state(campaign_dir: Path) -> CampaignState:
    return CampaignState.model_validate_json((campaign_dir / "state.json").read_bytes())


def write_state(campaign_dir: Path, state: CampaignState) -> None:
    (campaign_dir / "state.json").write_text(state.model_dump_json(indent=2), encoding="utf-8")


def load_summary(campaign_dir: Path) -> CampaignRunSummary:
    return CampaignRunSummary.model_validate_json((campaign_dir / "run_summary.json").read_bytes())


def write_summary(campaign_dir: Path, summary: CampaignRunSummary) -> None:
    (campaign_dir / "run_summary.json").write_text(
        summary.model_dump_json(indent=2), encoding="utf-8"
    )


def copy_retained(slug: str, dest_root: Path) -> Path:
    """Copy one tracked retained campaign directory under `dest_root`."""
    dest = dest_root / slug
    shutil.copytree(RETAINED_CAMPAIGNS / slug, dest)
    return dest


def bind_calibration(tmp_path: Path) -> BoundCampaign:
    """Copy the retained Euclid calibration and rebind it to a hermetic Lean base and export."""
    cdir = copy_retained("calibration_euclid", tmp_path / "campaigns")
    lean_base = tmp_path / "lean_base"
    lean_base.mkdir(parents=True, exist_ok=True)
    (lean_base / "lean-toolchain").write_text(_LEAN_TOOLCHAIN + "\n", encoding="utf-8")
    manifest = b'{"packages": [], "fixture": "synthetic lake manifest"}\n'
    (lean_base / "lake-manifest.json").write_bytes(manifest)

    state = load_state(cdir)
    assert state.statement_lock is not None and state.dual_kernel_receipt is not None
    assert state.readback_receipt is not None
    receipt = state.dual_kernel_receipt
    assert receipt.retained_artifact_dir is not None
    export = (
        b'{"meta":{"format":{"version":"3.1.0"}}}\n'
        b'{"in":1,"str":{"pre":0,"str":"CalibrationEuclid"}}\n'
        b'{"in":2,"str":{"pre":1,"str":"TargetProp"}}\n'
        b'{"ie":0,"sort":0}\n'
        b'{"def":{"name":2,"levelParams":[],"type":0,"value":0,"safety":"safe"}}\n'
    )
    export_sha = hashlib.sha256(export).hexdigest()
    (cdir / receipt.retained_artifact_dir / "_TargetExport.ndjson").write_bytes(export)

    lock = state.statement_lock.model_copy(
        update={"lake_manifest_sha256": hashlib.sha256(manifest).hexdigest()}
    )
    closure = lock_closure_sha256(lock)
    updated_state = state.model_copy(
        update={
            "statement_lock": lock,
            "readback_receipt": state.readback_receipt.model_copy(
                update={"lock_closure_sha256": closure}
            ),
            "dual_kernel_receipt": receipt.model_copy(
                update={
                    "lock_closure_sha256": closure,
                    "export_ndjson_sha256": export_sha,
                }
            ),
        }
    )
    write_state(cdir, updated_state)
    write_summary(cdir, load_summary(cdir).model_copy(update={"lock_closure_sha256": closure}))
    stmt_sha = updated_state.primary_statement_sha256()
    assert stmt_sha is not None
    proof_sha = updated_state.sealed_artifact_sha256
    assert proof_sha is not None
    (cdir / "host_kernel_verification.json").write_text(
        HostKernelVerificationReceipt(
            schema_version=2,
            verified=True,
            target_declaration="_erdos_verifier_target",
            export_ndjson_sha256=export_sha,
            proof_blob_sha256=proof_sha,
            statement_sha256=stmt_sha,
            statement_ref_sha256="a" * 64,
            core_ref_sha256=PINNED_CORE_REF_SHA256,
            axioms=(),
            forbidden_constants_checked=(),
            statement_closure_excluded_premises=(),
            checked_constants_count=1,
            detail="synthetic host kernel verification fixture",
            verified_utc="2026-12-25T00:00:00Z",
        ).model_dump_json(indent=2)
        + "\n",
        encoding="utf-8",
    )
    # The retained calibration predates spec pinning; the copy is pinned the way a fresh run of
    # its spec.json pins it at initialization, so reporting can bind the spec to the run.
    spec = CampaignTargetSpec.model_validate_json((cdir / "spec.json").read_bytes())
    write_campaign_metadata(
        cdir, CampaignTelemetryMetadata(slug=spec.slug, spec_sha256=compute_spec_sha256(spec))
    )
    return BoundCampaign(campaign_dir=cdir, lean_base_dir=lean_base)
