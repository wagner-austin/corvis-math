from __future__ import annotations

import hashlib
import io
import json
import tarfile
from functools import partial
from pathlib import Path

import pytest

from math_engine.adapters.export_rehydrate import load_export_manifest_bundle
from scripts import container_rehydrate, host_verify_campaign
from scripts.host_nanoda_verify import verify_certified_scratch_bundle
from tests.host_rederive_fixtures import (
    IMAGE_DIGEST,
    init_live_campaign,
    populate_certified_scratch,
    synthetic_ndjson,
    wire_synthetic_host_kernel,
)


def test_host_verify_command_replays_and_cleans_up_on_failure(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    export, reference, core = synthetic_ndjson()
    wire_synthetic_host_kernel(
        monkeypatch, tmp_path, stmt_ref_bytes=reference, core_ref_bytes=core,
    )
    monkeypatch.setattr(
        host_verify_campaign, "verify_certified_scratch_bundle",
        partial(verify_certified_scratch_bundle,
                expected_core_ref_sha256=hashlib.sha256(core).hexdigest()),
    )
    repo, live, spec, _ = init_live_campaign(tmp_path)
    proof_sha = populate_certified_scratch(live, spec=spec, export_bytes=export)
    manifest = repo / "receipts" / "export_manifests.json"
    manifest.parent.mkdir()
    manifest.write_text("{}")
    export_path = live / "second_kernel_artifacts" / "_TargetExport.ndjson"
    export_path.unlink()
    monkeypatch.setattr(host_verify_campaign, "REPO_ROOT", repo)
    calls: list[str] = []

    def rehydrate(**kwargs: object) -> int:
        assert container_rehydrate.is_host_lock_held_by_launcher(live)
        assert kwargs["image"] == IMAGE_DIGEST
        assert kwargs["rehydrate_export"] is True
        assert kwargs["pull_receipts"] is True
        assert kwargs["writable_subdir"] == f"campaigns/{spec.slug}"
        assert kwargs["receipt_paths"] == ("receipts/export_manifests.json",)
        calls.append(str(kwargs["inner_cmd"]))
        export_path.write_bytes(export)
        return 0

    monkeypatch.setattr(host_verify_campaign, "run_in_container", rehydrate)
    args = ["--campaign", f"campaigns/{spec.slug}", "--target-id", f"campaign:{spec.slug}",
            "--image-digest", IMAGE_DIGEST]
    assert host_verify_campaign.main(args) == 0
    assert capsys.readouterr().out.startswith("HOST_VERIFY_OK ")
    assert len(calls) == 1
    assert not export_path.exists()
    assert not container_rehydrate.is_host_lock_held_by_launcher(live)
    receipt = live / "host_kernel_verification.json"
    saved = receipt.read_bytes()
    parsed = json.loads(saved)
    assert parsed["verified"] is True
    assert parsed["proof_blob_sha256"] == proof_sha

    def failed_rehydrate(**kwargs: object) -> int:
        rehydrate(**kwargs)
        return 1

    monkeypatch.setattr(host_verify_campaign, "run_in_container", failed_rehydrate)
    assert host_verify_campaign.main(args) == 2
    assert "Rehydrate failed" in capsys.readouterr().err
    assert not export_path.exists()
    assert receipt.read_bytes() == saved
    monkeypatch.setattr(host_verify_campaign, "run_in_container", rehydrate)
    (live / "sealed_artifacts" / f"{proof_sha}.blob").write_text("forged")
    assert host_verify_campaign.main(args) == 2
    assert "HOST_VERIFY_REFUSED" in capsys.readouterr().err
    assert not export_path.exists()
    assert receipt.read_bytes() == saved

    for extra in (["--target-id", "campaign:other"], ["--image-digest", "latest"],
                  ["--manifest", "../escape"], ["--manifest", "missing.json"]):
        count = len(calls)
        assert host_verify_campaign.main([*args, *extra]) == 2
        assert "HOST_VERIFY_REFUSED" in capsys.readouterr().err
        assert len(calls) == count


def test_rehydrate_export_commit_preserves_every_other_file(tmp_path: Path) -> None:
    live = tmp_path / "campaigns" / "fixture"
    live.mkdir(parents=True)
    payload = b'{"meta":{"format":{"version":"3.1.0"}}}\n'
    digest = hashlib.sha256(payload).hexdigest()
    state = live / "state.json"
    state.write_text(json.dumps({"dual_kernel_receipt": {
        "retained_artifact_dir": "second_kernel_artifacts", "export_ndjson_sha256": digest,
    }}))
    relative, expected = container_rehydrate.read_expected_rehydrate_target(live)
    assert relative == "second_kernel_artifacts/_TargetExport.ndjson"
    assert expected == digest
    baseline = container_rehydrate.snapshot_regular_file_hashes(live)
    saved_state = state.read_bytes()

    def archive(export_bytes: bytes, extra: bool = False) -> bytes:
        buffer = io.BytesIO()
        members = [(relative, export_bytes)]
        if extra:
            members.append(("extra.json", b"{}"))
        with tarfile.open(fileobj=buffer, mode="w") as stream:
            for name, content in members:
                info = tarfile.TarInfo(f"campaigns/fixture/{name}")
                info.size = len(content)
                stream.addfile(info, io.BytesIO(content))
        return buffer.getvalue()

    def commit(data: bytes) -> Path:
        return container_rehydrate.extract_rehydrate_tar_and_commit(
            data, live_campaign_dir=live, owned_subdir="campaigns/fixture",
            baseline_hashes=baseline, export_rel=relative, expected_sha256=digest,
        )

    committed = commit(archive(payload))
    assert committed.read_bytes() == payload
    for data, message in ((archive(b"wrong"), "SHA-256 mismatch"),
                          (archive(payload, True), "disallowed extra file")):
        with pytest.raises(ValueError, match=message):
            commit(data)
        assert committed.read_bytes() == payload
        assert state.read_bytes() == saved_state
        assert not (live / "extra.json").exists()
    with container_rehydrate.campaign_host_lock_scope(live):
        assert container_rehydrate.is_host_lock_held_by_launcher(live)
        with (
            pytest.raises(container_rehydrate.ScratchIsolationError, match="already running"),
            container_rehydrate.campaign_host_lock_scope(live),
        ):
            pytest.fail("concurrent writer acquired the campaign lock")
    assert not container_rehydrate.is_host_lock_held_by_launcher(live)


def test_checked_in_export_manifests_bundle_loads_and_matches_seal() -> None:
    repo_root = Path(__file__).resolve().parent.parent
    manifest_path = repo_root / "receipts" / "export_manifests.json"
    bundle = load_export_manifest_bundle(manifest_path)
    assert len(bundle.entries) > 0
    for entry in bundle.entries:
        assert (repo_root / entry.target_dir_rel).is_dir()
