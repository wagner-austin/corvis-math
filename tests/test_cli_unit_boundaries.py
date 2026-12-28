"""Unit boundary tests for CLI remote/batch/phase5/phase5c/workspace dispatch."""

from __future__ import annotations

import argparse
from pathlib import Path

import pytest

import math_engine.cli as cli_mod
import math_engine.cli_phase5 as cli_phase5_mod
import math_engine.cli_workspace as cli_workspace_mod
from math_engine.adapters.export_rehydrate import ExportPin, ExportRehydrateRefusalError
from math_engine.cli import main as cli_main
from math_engine.encoders.models import RoutePolicyDispatchError
from math_engine.solvers.registration import SolverRegistry

HEX64_A = "a" * 64
HEAD_SHA = "1" * 40


def test_cli_remote_phase5_phase5c_and_workspace_boundaries(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """CLI remote, refusal, and phase5/5c/workspace dispatch boundaries."""
    captured_cmd: list[list[str]] = []

    def _fake_launcher(cmd: list[str], **_kw: object) -> tuple[int, str, str, bool, bool, str]:
        captured_cmd.append(list(cmd))
        return 0, "", "", False, True, "ok"

    monkeypatch.setattr(cli_mod, "run_remote_launcher_bounded", _fake_launcher)
    payload_p = tmp_path / "payload.json"
    payload_p.write_text("{}", encoding="utf-8")
    rc_rem = cli_main(
        [
            "solve",
            "--host",
            "worker-a",
            "--solver",
            "exact_rational_lp_cert",
            "--problem-key",
            "p1",
            "--payload",
            str(payload_p),
            "--work-dir",
            "work/p1",
            "--out",
            "work/p1/res.json",
            "--run-id",
            "r1",
            "--head-sha",
            HEAD_SHA,
        ]
    )
    assert rc_rem == 0 and len(captured_cmd) == 1

    prep_argv = [
        "prepare",
        "--queue",
        str(payload_p),
        "--capture",
        str(payload_p),
        "--out-dir",
        str(tmp_path / "prep"),
        "--head-sha",
        HEAD_SHA,
    ]
    monkeypatch.setattr(
        cli_mod,
        "dispatch_prepare_command",
        lambda _args: (_ for _ in ()).throw(RoutePolicyDispatchError("bad route")),
    )
    rc_route_err = cli_main(prep_argv)
    assert rc_route_err == 2 and "ROUTE_DISPATCH_REFUSED" in capsys.readouterr().err

    monkeypatch.setattr(cli_mod, "dispatch_prepare_command", lambda _args: 0)
    assert cli_main(prep_argv) == 0

    rc_pin_bad = cli_main(["export", "pin", "--manifest", str(payload_p), "--target-id", "t1"])
    assert rc_pin_bad == 2 and "EXPORT_PIN_REFUSED" in capsys.readouterr().err

    monkeypatch.setattr(
        cli_phase5_mod,
        "export_pin",
        lambda _m, _t: ExportPin(image_digest=f"sha256:{HEX64_A}", target_dir_rel="campaigns/x"),
    )
    assert cli_main(["export", "pin", "--manifest", str(payload_p), "--target-id", "t1"]) == 0
    assert "EXPORT_PIN " in capsys.readouterr().out

    monkeypatch.setattr(
        cli_phase5_mod,
        "rehydrate_manifest_bundle",
        lambda *_a, **_kw: (_ for _ in ()).throw(
            ExportRehydrateRefusalError(
                "DESTINATION_UNWRITABLE",
                target_id="t1",
                destination=tmp_path,
                detail="bad",
                action="fix",
            )
        ),
    )
    assert (
        cli_main(
            [
                "export",
                "rehydrate",
                "--manifest",
                str(payload_p),
                "--repo-root",
                str(tmp_path),
                "--lean-base-dir",
                str(tmp_path),
            ]
        )
        == 2
    )
    assert "EXPORT_REHYDRATE_REFUSED" in capsys.readouterr().err

    monkeypatch.setattr(
        cli_phase5_mod,
        "rehydrate_manifest_bundle",
        lambda *_a, **_kw: (
            argparse.Namespace(
                target_id="t1",
                exact_match=False,
                bundle_verified=False,
                actual_sha256=None,
            ),
        ),
    )
    rc_rehyd = cli_main(
        [
            "export",
            "rehydrate",
            "--manifest",
            str(payload_p),
            "--repo-root",
            str(tmp_path),
            "--lean-base-dir",
            str(tmp_path),
        ]
    )
    assert rc_rehyd == 1

    monkeypatch.setattr(cli_workspace_mod, "dispatch_replay_command", lambda _a, **_kw: 0)
    assert (
        cli_workspace_mod.dispatch_workspace_command(
            argparse.Namespace(group="replay"), solver_registry=SolverRegistry()
        )
        == 0
    )
