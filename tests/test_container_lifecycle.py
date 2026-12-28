"""Tests for inner-container timeout and transport/cleanup boundaries in run_in_container.py."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

from scripts import run_in_container

PRESENT_IMAGE = "sha256:" + "a" * 64


def test_validate_timeout_seconds_rejects_invalid_values() -> None:
    for bad in (0, -1, True, False):
        with pytest.raises(ValueError, match="Invalid timeout_seconds"):
            run_in_container.validate_timeout_seconds(bad)
    assert run_in_container.validate_timeout_seconds(1) == 1
    assert run_in_container.validate_timeout_seconds(300) == 300


def test_build_remote_docker_command_places_timeout_inside_container() -> None:
    cmd = run_in_container.build_remote_docker_command(
        container_name="erdos-run-1",
        image_ref=PRESENT_IMAGE,
        inner_cmd="echo hello",
        cpus="4",
        memory="8g",
        pids_limit=256,
        timeout_seconds=45,
        remote_root="$HOME/erdos-pilot-runs/run-1",
        host="worker-a",
        cidfile_path="$HOME/erdos-pilot-runs/run-1/container.cid",
    )
    assert "docker run --rm --init --name erdos-run-1" in cmd
    assert '--cidfile "$HOME/erdos-pilot-runs/run-1/container.cid"' in cmd
    assert "--network=none --read-only" in cmd
    assert "--cap-drop=ALL --security-opt=no-new-privileges" in cmd
    assert f"{PRESENT_IMAGE} timeout --kill-after=5 45 bash -lc 'echo hello'" in cmd


def test_run_docker_cmd_local_remote_transport_error_and_finally_cleanup(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    seen: list[list[str]] = []

    def _fake_run(cmd: list[str], **_kw: object) -> subprocess.CompletedProcess[str]:
        seen.append(cmd)
        return subprocess.CompletedProcess(cmd, 0, "", "")

    monkeypatch.setattr(subprocess, "run", _fake_run)
    completed: list[int] = []
    rc = run_in_container.run_docker_cmd(
        cmd=["docker", "run", "--rm"],
        host="local",
        container_name="erdos-loc",
        on_completed=completed.append,
    )
    assert rc == 0 and completed == [0]
    assert len(seen) == 1

    # Remote run with successful on_completed (or none) cleans up remote staging dirs.
    seen.clear()
    completed.clear()
    rc = run_in_container.run_docker_cmd(
        cmd=["ssh", "worker-a", "docker run"],
        host="worker-a",
        container_name="erdos-ok",
        on_completed=completed.append,
        remote_cleanup='"/tmp/r0"',
    )
    assert rc == 0 and completed == [0]
    assert any(c[0] == "ssh" and 'rm -rf "/tmp/r0"' in c[-1] for c in seen)

    # Remote exit 255 raises ContainerTransportError and preserves remote staging dirs.
    seen.clear()

    def _fake_ssh_255(cmd: list[str], **_kw: object) -> subprocess.CompletedProcess[str]:
        seen.append(cmd)
        return subprocess.CompletedProcess(cmd, 255, "", "connection lost")

    monkeypatch.setattr(subprocess, "run", _fake_ssh_255)
    capsys.readouterr()
    with pytest.raises(run_in_container.ContainerTransportError, match="rc=255"):
        run_in_container.run_docker_cmd(
            cmd=["ssh", "worker-a", "docker run"],
            host="worker-a",
            container_name="erdos-rem",
            remote_cleanup='"/tmp/r1"',
        )
    assert not any("rm -rf" in c[-1] for c in seen)
    err_255 = capsys.readouterr().err
    assert "worker-a" in err_255 and '"/tmp/r1"' in err_255

    # When copying results fails (on_completed raises), preserve remote dir and print host/path.
    seen.clear()
    monkeypatch.setattr(subprocess, "run", _fake_run)

    def _boom(_rc: int) -> None:
        raise RuntimeError("pull failed")

    with pytest.raises(RuntimeError, match="pull failed"):
        run_in_container.run_docker_cmd(
            cmd=["ssh", "worker-a", "docker run"],
            host="worker-a",
            container_name="erdos-rem2",
            on_completed=_boom,
            remote_cleanup='"/tmp/r2"',
        )
    assert not any("rm -rf" in c[-1] for c in seen)
    err_copy = capsys.readouterr().err
    assert "worker-a" in err_copy and '"/tmp/r2"' in err_copy


def test_main_maps_transport_error_to_transport_failed_exit(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    def _raise_transport(**_kw: object) -> int:
        raise run_in_container.ContainerTransportError("ssh down")

    monkeypatch.setattr(run_in_container, "run_in_container", _raise_transport)
    monkeypatch.setattr(sys, "argv", ["run_in_container.py", "--host", "worker-a", "echo ok"])
    assert run_in_container.main() == run_in_container.TRANSPORT_FAILED_EXIT == 125
    assert "ssh down" in capsys.readouterr().err
    assert Path(run_in_container.__file__).is_file()
