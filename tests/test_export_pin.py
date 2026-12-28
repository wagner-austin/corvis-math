"""`math-engine export pin`: the sealed manifest names the image a replay runs under, or refuses."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from math_engine.adapters.export_rehydrate import (
    ExportManifestBundle,
    ExportManifestEntry,
    compute_export_manifest_sha256,
)
from math_engine.cli import main as cli_main

PIN = "sha256:" + "6b" * 32
OTHER = "sha256:" + "b7" * 32


def _entry(target_id: str, target_dir_rel: str, pin: str = PIN) -> ExportManifestEntry:
    return ExportManifestEntry(
        target_id=target_id,
        kind="campaign",
        target_dir_rel=target_dir_rel,
        export_rel_path=f"{target_dir_rel}/second_kernel_artifacts/_TargetExport.ndjson",
        export_ndjson_sha256="a" * 64,
        export_bytes=12,
        pinned_image_digest=pin,
    )


def _sealed(path: Path, *entries: ExportManifestEntry, pin: str = PIN) -> Path:
    unsealed = ExportManifestBundle(
        pinned_image_digest=pin, entries=entries, manifest_sha256="0" * 64
    )
    sealed = unsealed.model_copy(
        update={"manifest_sha256": compute_export_manifest_sha256(unsealed)}
    )
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(sealed.model_dump_json(indent=2) + "\n", encoding="utf-8")
    return path


def _pin(
    manifest: Path, target_id: str, capsys: pytest.CaptureFixture[str]
) -> tuple[int, str, str]:
    rc = cli_main(["export", "pin", "--manifest", str(manifest), "--target-id", target_id])
    out = capsys.readouterr()
    return rc, out.out, out.err


def test_pin_prints_the_bundle_image_and_the_entry_directory(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    manifest = _sealed(
        tmp_path / "m.json",
        _entry("campaign:a", "campaigns/a"),
        _entry("campaign:b", "campaigns/b"),
    )
    assert _pin(manifest, "campaign:b", capsys) == (0, f"EXPORT_PIN {PIN} campaigns/b\n", "")


def test_pin_refuses_every_manifest_that_names_no_single_image(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    good = _sealed(tmp_path / "good.json", _entry("campaign:a", "campaigns/a"))
    tampered = tmp_path / "tampered.json"
    raw = json.loads(good.read_text(encoding="utf-8"))
    raw["entries"][0]["target_dir_rel"] = "campaigns/elsewhere"
    tampered.write_text(json.dumps(raw), encoding="utf-8")
    malformed = tmp_path / "malformed.json"
    malformed.write_text('{"entries": []}', encoding="utf-8")
    twice = _sealed(
        tmp_path / "twice.json",
        _entry("campaign:a", "campaigns/a"),
        _entry("campaign:a", "campaigns/a2"),
    )
    split = _sealed(
        tmp_path / "split.json", _entry("campaign:a", "campaigns/a", pin=OTHER)
    )
    not_an_id = _sealed(
        tmp_path / "not_an_id.json",
        _entry("campaign:a", "campaigns/a", pin="sha256:test"),
        pin="sha256:test",
    )
    for manifest, target, detail in (
        (good, "campaign:absent", "not found"),
        (tampered, "campaign:a", "SHA-256 mismatch"),
        (malformed, "campaign:a", "validation error"),
        (twice, "campaign:a", "names 2 entries"),
        (split, "campaign:a", f"image pin {OTHER} != bundle pin {PIN}"),
        (not_an_id, "campaign:a", "image_digest"),
    ):
        rc, out, err = _pin(manifest, target, capsys)
        assert (rc, out) == (2, ""), manifest.name
        assert err.startswith(f"EXPORT_PIN_REFUSED target={target} manifest={manifest} "), err
        assert detail in err and err.count("\n") == 1, err
