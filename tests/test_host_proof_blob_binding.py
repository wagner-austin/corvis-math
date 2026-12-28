from __future__ import annotations

import hashlib
import json
import shutil
from pathlib import Path

import pytest
from pydantic import ValidationError

from math_engine.exec_core.contracts import Mode, StopCode
from math_engine.host_verification_models import HostKernelVerificationReceipt
from scripts.host_nanoda_verify import (
    HostVerificationVerdict,
    verify_certified_scratch_bundle,
    write_host_verification_receipt,
)
from scripts.host_stmt_ref import HostVerificationError
from tests.host_rederive_fixtures import (
    init_live_campaign,
    populate_certified_scratch,
    synthetic_ndjson,
    wire_synthetic_host_kernel,
)

_REPO_ROOT = Path(__file__).resolve().parent.parent


def test_host_receipt_schema_v2_description_and_v1_refusal(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    desc = HostKernelVerificationReceipt.model_fields["proof_blob_sha256"].description
    assert desc is not None
    assert "state.json" in desc and "does not mean the host compiled the export" in desc

    exp_b, ref_b, core_b = synthetic_ndjson(cite_excluded=False)
    wire_synthetic_host_kernel(monkeypatch, tmp_path, stmt_ref_bytes=ref_b, core_ref_bytes=core_b)
    _, live, spec, _ = init_live_campaign(tmp_path / "v1_refuse", slug="v1_refuse")
    proof_sha = populate_certified_scratch(
        live,
        spec=spec,
        export_bytes=exp_b,
        final_mode=Mode.COMPLETE,
        final_activity="ADVERSARIAL_AUDIT",
        final_stop_code=StopCode.GOAL_VERIFIED,
        final_audit_passed=True,
    )
    verdict = verify_certified_scratch_bundle(
        scratch_dir=live,
        live_campaign_dir=live,
        repo_root=_REPO_ROOT,
        nanoda_checker=lambda *_a, **_kw: "no typechecker errors",
        statement_exporter=lambda **_kw: tmp_path / "stmt_ref.ndjson",
        core_exporter=lambda **_kw: tmp_path / "core_ref.ndjson",
        expected_core_ref_sha256=hashlib.sha256(core_b).hexdigest(),
    )
    receipt_path = write_host_verification_receipt(live, verdict)
    raw = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert raw["schema_version"] == 2 and raw["proof_blob_sha256"] == proof_sha

    v1_payload = {k: v for k, v in raw.items() if k != "proof_blob_sha256"}
    v1_payload["schema_version"] = 1
    with pytest.raises(ValidationError):
        HostKernelVerificationReceipt.model_validate(v1_payload)


def test_producer_fails_closed_on_missing_malformed_wrong_blob_on_lean_only(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    exp_b, ref_b, core_b = synthetic_ndjson(cite_excluded=False)
    wire_synthetic_host_kernel(monkeypatch, tmp_path, stmt_ref_bytes=ref_b, core_ref_bytes=core_b)
    _, live, spec, _ = init_live_campaign(tmp_path / "prod_fail", slug="prod_fail")
    scratch = tmp_path / "scratch_prod"
    shutil.copytree(live, scratch)
    proof_sha = populate_certified_scratch(
        scratch,
        spec=spec,
        export_bytes=exp_b,
        final_mode=Mode.PAUSED,
        final_activity="ADVERSARIAL_AUDIT",
        final_stop_code=StopCode.PAUSED_AWAITING_PROPOSAL,
        final_audit_passed=False,
    )
    stmt_ref = tmp_path / "stmt_ref.ndjson"
    core_ref = tmp_path / "core_ref.ndjson"
    core_sha = hashlib.sha256(core_b).hexdigest()

    def _run_verify() -> HostVerificationVerdict:
        return verify_certified_scratch_bundle(
            scratch_dir=scratch,
            live_campaign_dir=live,
            repo_root=_REPO_ROOT,
            nanoda_checker=lambda *_a, **_kw: "no typechecker errors",
            statement_exporter=lambda **_kw: stmt_ref,
            core_exporter=lambda **_kw: core_ref,
            expected_core_ref_sha256=core_sha,
        )

    orig_state = (scratch / "state.json").read_text(encoding="utf-8")
    blob_path = scratch / "sealed_artifacts" / f"{proof_sha}.blob"
    orig_blob = blob_path.read_bytes()

    st = json.loads(orig_state)
    st["sealed_artifact_sha256"] = None
    (scratch / "state.json").write_text(json.dumps(st), encoding="utf-8")
    with pytest.raises(HostVerificationError, match="missing valid 64-hex sealed_artifact_sha256"):
        _run_verify()

    st["sealed_artifact_sha256"] = "not-a-hex-digest"
    (scratch / "state.json").write_text(json.dumps(st), encoding="utf-8")
    with pytest.raises(HostVerificationError, match="missing valid 64-hex sealed_artifact_sha256"):
        _run_verify()

    for bad_rel in ("sealed_artifacts/other.blob", None, "sealed_artifacts/../escape.blob"):
        st_rel = json.loads(orig_state)
        if bad_rel is None:
            st_rel.pop("sealed_blob_rel_path", None)
        else:
            st_rel["sealed_blob_rel_path"] = bad_rel
        (scratch / "state.json").write_text(json.dumps(st_rel), encoding="utf-8")
        with pytest.raises(HostVerificationError, match="sealed_blob_rel_path must equal"):
            _run_verify()

    (scratch / "state.json").write_text(orig_state, encoding="utf-8")
    blob_path.write_text("-- tampered proof text\n", encoding="utf-8")
    with pytest.raises(HostVerificationError, match="Sealed proof blob SHA-256 mismatch"):
        _run_verify()

    other_blob = tmp_path / "other.blob"
    other_blob.write_bytes(orig_blob)
    blob_path.unlink()
    blob_path.symlink_to(other_blob)
    with pytest.raises(HostVerificationError, match="Expected regular file"):
        _run_verify()
    blob_path.unlink()

    bad_utf8 = b"\xff\xfe\x00\x80"
    bad_utf8_sha = hashlib.sha256(bad_utf8).hexdigest()
    (scratch / "sealed_artifacts" / f"{bad_utf8_sha}.blob").write_bytes(bad_utf8)
    st_bad = json.loads(orig_state)
    st_bad["sealed_artifact_sha256"] = bad_utf8_sha
    st_bad["sealed_blob_rel_path"] = f"sealed_artifacts/{bad_utf8_sha}.blob"
    (scratch / "state.json").write_text(json.dumps(st_bad), encoding="utf-8")
    with pytest.raises(HostVerificationError, match="not valid UTF-8"):
        _run_verify()
    (scratch / "sealed_artifacts" / f"{bad_utf8_sha}.blob").unlink()

    (scratch / "state.json").write_text(orig_state, encoding="utf-8")
    blob_path.write_bytes(orig_blob)

    with pytest.raises(HostVerificationError, match="without valid 64-hex proof_blob_sha256"):
        write_host_verification_receipt(
            live,
            HostVerificationVerdict(
                verified=True, claimed_certified=True, detail="ok", proof_blob_sha256=None
            ),
        )

    wit_scratch = tmp_path / "wit_scratch"
    wit_scratch.mkdir()
    (wit_scratch / "state.json").write_text(
        json.dumps(
            {
                "mode": Mode.COMPLETE.value,
                "sealed_artifact_sha256": "b" * 64,
                "dual_kernel_receipt": None,
            }
        ),
        encoding="utf-8",
    )
    delegated = verify_certified_scratch_bundle(
        scratch_dir=wit_scratch,
        live_campaign_dir=live,
        repo_root=_REPO_ROOT,
        allow_witness_delegation=True,
    )
    assert delegated.verified is False and delegated.detail == "exact_witness_route_delegated"
