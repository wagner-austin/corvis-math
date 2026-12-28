"""Container transport: run_in_container policies, tree sync, receipts closure and pull-back."""

from __future__ import annotations

import hashlib
import io
import json
import socket
import subprocess
import sys
import tarfile
from pathlib import Path

import pytest

from scripts import (
    container_transport,
    host_verify_campaign,
    run_in_container,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
OPT_LEAN = Path("/opt/erdos-lean")
PRESENT_IMAGE = "sha256:" + "e" * 64


def _is_image_preflight(cmd: list[str]) -> bool:
    """Whether a command is the launcher's check that the run's image is on a remote host."""
    return cmd[0] == "ssh" and cmd[-1].startswith("docker image inspect")


def _is_remote_cleanup(cmd: list[str]) -> bool:
    """Whether a command is the launcher's remote staging-dir cleanup call."""
    return cmd[0] == "ssh" and cmd[-1].startswith("rm -rf ")


class _FakeExecPopen:
    """Subprocess Popen double supporting both `tar` streaming and supervised execution."""

    def __init__(
        self,
        cmd: list[str],
        *,
        rc: int = 0,
        raise_timeout: bool = False,
        seen: list[list[str]] | None = None,
    ) -> None:
        self.cmd = cmd
        self.stdout = io.BytesIO(b"")
        self.stdin = io.BytesIO()
        self._rc = rc
        self._raise_timeout = raise_timeout
        self._timed_out = False
        self._done = False
        if seen is not None:
            seen.append(cmd)

    def wait(self, timeout: float | None = None) -> int:
        if self._raise_timeout and timeout is not None and not self._timed_out:
            self._timed_out = True
            raise subprocess.TimeoutExpired(self.cmd, timeout)
        self._done = True
        return self._rc

    def poll(self) -> int | None:
        return self._rc if self._done else None

    def terminate(self) -> None:
        self._done = True

    def kill(self) -> None:
        self._done = True


def test_run_in_container_policies_mounts_and_errors(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("CORVIS_MATH_DOCKER_HOSTS", "worker-a,worker-b,worker-c")
    assert run_in_container.validate_docker_host("worker-a") == "worker-a"
    assert run_in_container.validate_docker_host("worker-b") == "worker-b"
    assert run_in_container.validate_docker_host("worker-c") == "worker-c"
    assert run_in_container.validate_docker_host("local") == "local"
    for bad_host in ("host-x", "unknown-host", "host-y", "host-z"):
        with pytest.raises(ValueError, match="allowed execution host"):
            run_in_container.validate_docker_host(bad_host)

    def _forbid_subproc(*_args: object, **_kwargs: object) -> object:
        raise AssertionError("subprocess must not start for refused host")

    with monkeypatch.context() as mp:
        mp.setattr(subprocess, "run", _forbid_subproc)
        mp.setattr(subprocess, "Popen", _forbid_subproc)
        with pytest.raises(ValueError, match="allowed execution host"):
            run_in_container.run_in_container(host="disallowed-host", inner_cmd="true")
        with pytest.raises(ValueError, match="allowed execution host"):
            host_verify_campaign.verify_campaign_on_host(
                host="disallowed-host",
                campaign_rel="campaigns/c1",
                target_id="campaign:c1",
                image_digest=PRESENT_IMAGE,
                repo_root=tmp_path,
            )
    assert run_in_container.validate_local_runtime_host("worker-a.local") == "worker-a"
    for bad_rt in ("host-x", "unknown-host", "host-y", ""):
        with pytest.raises(ValueError):
            run_in_container.validate_local_runtime_host(bad_rt)
    monkeypatch.setenv("ERDOS_HOST_NAME", "worker-a")
    monkeypatch.setattr(socket, "gethostname", lambda: "host-x")
    with pytest.raises(ValueError):
        run_in_container.validate_local_runtime_host()
    for bad_cpu, bad_mem, bad_pids in (
        ("0", "4g", 64),
        ("nan", "4g", 64),
        ("abc", "4g", 64),
        ("2", "0g", 64),
        ("2", "4g", 0),
    ):
        with pytest.raises(ValueError):
            run_in_container.validate_resource_budgets(
                cpus=bad_cpu, memory=bad_mem, pids_limit=bad_pids
            )
    monkeypatch.setattr(socket, "gethostname", lambda: "worker-a")

    # Reject invalid run_id (shell metacharacters)
    assert run_in_container.validate_run_id("run-abc_123") == "run-abc_123"
    for bad_id in ("", "a;id", "$(whoami)", "../x"):
        with pytest.raises(ValueError):
            run_in_container.validate_run_id(bad_id)

    # Reject disallowed writable_subdir paths (., src, audit, campaigns root, traversal, symlinks)
    fake_repo = tmp_path / "repo"
    sub = fake_repo / "campaigns" / "c1"
    sub.mkdir(parents=True)
    (fake_repo / "src").mkdir()
    (fake_repo / "audit").mkdir()
    (fake_repo / "receipts").mkdir()
    (sub / "Statement.lean").write_text("def P : Prop := True\n", encoding="utf-8")
    (sub / "Definitions.lean").write_text("def D : Prop := True\n", encoding="utf-8")
    (sub / "spec.json").write_text(
        json.dumps({"statement_relative_paths": ["Definitions.lean", "Statement.lean"]}),
        encoding="utf-8",
    )
    sym_stmt_dir = fake_repo / "campaigns" / "sym_stmt"
    sym_stmt_dir.mkdir()
    (sym_stmt_dir / "Statement.lean").symlink_to(sub / "Statement.lean")
    sym_bad = fake_repo / "campaigns" / "sym_src"
    sym_bad.symlink_to(fake_repo / "src")
    monkeypatch.setattr(run_in_container, "REPO_ROOT", fake_repo)

    assert run_in_container.validate_writable_subdir("receipts", fake_repo) == "receipts"
    assert (
        run_in_container.validate_writable_subdir("campaigns/c1/explore/r1", fake_repo)
        == "campaigns/c1/explore/r1"
    )
    assert (
        run_in_container.validate_writable_subdir("campaigns/c1/solve/lp", fake_repo)
        == "campaigns/c1/solve/lp"
    )
    with pytest.raises(ValueError, match=r"requires --rehydrate-export"):
        run_in_container.validate_writable_subdir("campaigns/prescreen/r1", fake_repo)
    assert (
        run_in_container.validate_writable_subdir(
            "campaigns/c1", fake_repo, rehydrate_export=True
        )
        == "campaigns/c1"
    )
    with pytest.raises(ValueError, match=r"requires --rehydrate-export"):
        run_in_container.validate_writable_subdir("campaigns/c1", fake_repo)
    with pytest.raises(ValueError):
        run_in_container.run_in_container(
            host="local",
            inner_cmd="echo no",
            writable_subdir="campaigns/sym_stmt",
            rehydrate_export=True,
            run_id="t0",
        )
    # Fail closed on malformed spec.json or missing declared closure file
    bad_spec_dir = fake_repo / "campaigns" / "bad_spec"
    bad_spec_dir.mkdir()
    (bad_spec_dir / "spec.json").write_text('{"statement_relative_paths": "bad"}', encoding="utf-8")
    with pytest.raises(ValueError):
        run_in_container._collect_ro_statement_files(bad_spec_dir)
    (bad_spec_dir / "spec.json").write_text(
        '{"statement_relative_paths": ["Missing.lean"]}', encoding="utf-8"
    )
    with pytest.raises(ValueError):
        run_in_container._collect_ro_statement_files(bad_spec_dir)
    for bad_sub in (
        ".",
        "src",
        "audit",
        "audit/phase1",
        "campaigns",
        "campaigns/c1",
        "campaigns/c1/proposals",
        "../escape",
        "/etc",
        "campaigns/c1;id",
        "campaigns/sym_src/explore/r1",
    ):
        with pytest.raises(ValueError):
            run_in_container.validate_writable_subdir(bad_sub, fake_repo)

    seen_cmds: list[list[str]] = []
    orig_subprocess_run = subprocess.run
    orig_subprocess_popen = subprocess.Popen

    def _fake_run(cmd: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        seen_cmds.append(cmd)
        if cmd[:3] == ["docker", "image", "inspect"]:
            return subprocess.CompletedProcess(cmd, 0, "sha256:" + "a" * 64 + "\n", "")
        if _is_remote_cleanup(cmd):
            return subprocess.CompletedProcess(cmd, 0, "", "")
        return subprocess.CompletedProcess(cmd, 0, "", "")

    monkeypatch.setattr(subprocess, "run", _fake_run)
    monkeypatch.setattr(
        subprocess, "Popen", lambda cmd, **_k: _FakeExecPopen(cmd, seen=seen_cmds)
    )
    with pytest.raises(ValueError, match="--pull-receipts requires"):
        run_in_container.run_in_container(
            host="local", inner_cmd="echo no", pull_receipts=True, run_id="t0b"
        )
    rc = run_in_container.run_in_container(
        host="local",
        inner_cmd="echo ok",
        writable_subdir="campaigns/c1/solve/s1",
        run_id="t1",
    )
    assert rc == 0
    cmd0 = " ".join(next(c for c in seen_cmds if c[:2] == ["docker", "run"]))
    assert "--user" in cmd0
    assert "--network=none" in cmd0
    assert "--cap-drop=ALL" in cmd0
    assert "--security-opt=no-new-privileges" in cmd0
    assert "io.corvis.fleet.probe=session" in cmd0
    assert f"sha256:{'a' * 64}" in cmd0
    assert f"{fake_repo}:/workspace:ro" in cmd0
    assert f"{sub / 'solve' / 's1'}:/workspace/campaigns/c1/solve/s1:rw" in cmd0
    assert run_in_container._collect_ro_statement_files(sub) == (
        "spec.json",
        "Definitions.lean",
        "Statement.lean",
    )

    # Rootless local Docker omits --user so container uid 0 maps to host execdocker owner
    seen_cmds.clear()

    def _rootless_run(cmd: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        seen_cmds.append(cmd)
        if cmd[:2] == ["docker", "info"]:
            return subprocess.CompletedProcess(cmd, 0, "[name=seccomp name=rootless]\n", "")
        if cmd[:3] == ["docker", "image", "inspect"]:
            return subprocess.CompletedProcess(cmd, 0, "sha256:" + "b" * 64 + "\n", "")
        return subprocess.CompletedProcess(cmd, 0, "", "")

    monkeypatch.setattr(subprocess, "run", _rootless_run)
    assert run_in_container.run_in_container(host="local", inner_cmd="echo ok", run_id="t1r") == 0
    rootless_cmd = " ".join(next(c for c in seen_cmds if c[:2] == ["docker", "run"]))
    assert "--user" not in rootless_cmd
    assert "--network=none" in rootless_cmd
    assert f"sha256:{'b' * 64}" in rootless_cmd

    # Real GNU tar excludes campaigns/*/second_kernel_artifacts/*.ndjson and receipts/ by default
    (sub / "second_kernel_artifacts").mkdir(parents=True, exist_ok=True)
    (sub / "second_kernel_artifacts" / "_TargetExport.ndjson").write_text("big\n", encoding="utf-8")
    (fake_repo / "receipts" / "bench.json").write_text("{}\n", encoding="utf-8")
    (fake_repo / "audit").mkdir(exist_ok=True)
    (fake_repo / "audit" / "review.md").write_text("reserved\n", encoding="utf-8")
    monkeypatch.setattr(subprocess, "Popen", orig_subprocess_popen)
    tar_default = orig_subprocess_run(
        container_transport.build_remote_tar_cmd(fake_repo, include_receipts=False),
        capture_output=True,
        check=True,
    ).stdout
    with tarfile.open(fileobj=io.BytesIO(tar_default), mode="r:") as tf_def:
        names_def = set(tf_def.getnames())
    assert not any(n.endswith(".ndjson") for n in names_def)
    assert not any(n.startswith("./audit") for n in names_def)
    assert not any(n.startswith("./receipts") or n == "receipts" for n in names_def)
    assert "./campaigns/c1/Statement.lean" in names_def

    tar_with_rcpts = orig_subprocess_run(
        container_transport.build_remote_tar_cmd(fake_repo, include_receipts=True),
        capture_output=True,
        check=True,
    ).stdout
    with tarfile.open(fileobj=io.BytesIO(tar_with_rcpts), mode="r:") as tf_rcp:
        names_rcp = set(tf_rcp.getnames())
    assert not any(n.endswith(".ndjson") for n in names_rcp)
    assert "./receipts/bench.json" in names_rcp
    monkeypatch.setattr(
        subprocess, "Popen", lambda cmd, **_k: _FakeExecPopen(cmd, seen=seen_cmds)
    )

    # Missing/invalid local image digest must fail closed (never fall back to mutable tag)
    def _missing_img_run(cmd: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        return subprocess.CompletedProcess(cmd, 1, "", "No such image")

    monkeypatch.setattr(subprocess, "run", _missing_img_run)
    with pytest.raises(run_in_container.ImageUnavailableError, match="ERDOS_IMAGE_UNAVAILABLE"):
        run_in_container.run_in_container(host="local", inner_cmd="echo x", run_id="t1m")

    # Local timeout path -> inner `timeout --kill-after=5` returns exit 124
    def _timeout_run(cmd: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        if cmd[:3] == ["docker", "image", "inspect"]:
            return subprocess.CompletedProcess(cmd, 0, "sha256:" + "c" * 64 + "\n", "")
        if cmd[:2] == ["docker", "run"]:
            assert "timeout" in cmd and "--kill-after=5" in cmd
            return subprocess.CompletedProcess(cmd, 124, "", "")
        return subprocess.CompletedProcess(cmd, 0, "", "")

    monkeypatch.setattr(subprocess, "run", _timeout_run)
    assert run_in_container.run_in_container(host="local", inner_cmd="sleep 9", run_id="t2") == 124

    # Remote mode: POSIX shlex.quote, pinned digest, inner timeout, and scoped atomic pull-back
    tar_buf = io.BytesIO()
    with tarfile.open(fileobj=tar_buf, mode="w") as tf:
        payload = b'{"sentinel":"worktree-ok"}\n'
        info = tarfile.TarInfo(name="campaigns/c1/solve/s1/out_receipt.json")
        info.size = len(payload)
        tf.addfile(info, io.BytesIO(payload))
    valid_tar_bytes = tar_buf.getvalue()

    def _remote_run(cmd: list[str], **kwargs: object) -> subprocess.CompletedProcess[object]:
        seen_cmds.append(cmd)
        if cmd[0] == "ssh" and cmd[-1].startswith("docker image inspect"):
            return subprocess.CompletedProcess(cmd, 0, "sha256:" + "d" * 64 + "\n", "")
        if _is_remote_cleanup(cmd):
            return subprocess.CompletedProcess(cmd, 0, "", "")
        if kwargs.get("capture_output"):
            return subprocess.CompletedProcess(cmd, 0, valid_tar_bytes, b"")
        return subprocess.CompletedProcess(cmd, 0, "", "")

    monkeypatch.setattr(
        subprocess, "Popen", lambda cmd, **_k: _FakeExecPopen(cmd, seen=seen_cmds)
    )
    monkeypatch.setattr(subprocess, "run", _remote_run)
    seen_cmds.clear()
    rc_rem = run_in_container.run_in_container(
        host="worker-a",
        inner_cmd="echo $(id) `uname`",
        writable_subdir="campaigns/c1/solve/s1",
        pull_receipts=True,
        run_id="t3",
    )
    assert rc_rem == 0
    docker_ssh = next(" ".join(c) for c in seen_cmds if any("docker run" in part for part in c))
    assert "--cap-drop=ALL" in docker_ssh
    assert "--security-opt=no-new-privileges" in docker_ssh
    assert "'echo $(id) `uname`'" in docker_ssh
    assert f"sha256:{'d' * 64}" in docker_ssh
    assert "timeout --kill-after=5 300 bash -lc" in docker_ssh
    assert (sub / "solve" / "s1" / "out_receipt.json").read_text(
        encoding="utf-8"
    ) == '{"sentinel":"worktree-ok"}\n'
    assert (sub / "Statement.lean").read_text(encoding="utf-8") == "def P : Prop := True\n"
    assert (sub / "second_kernel_artifacts" / "_TargetExport.ndjson").read_text(
        encoding="utf-8"
    ) == "big\n"

    # Reject unsafe tar members (traversal, symlink, outside owned subdir)
    bad_members = (
        ("../escape.txt", False),
        ("campaigns/other/x.txt", False),
        ("campaigns/c1/link", True),
    )
    for bad_name, is_sym in bad_members:
        bad_buf = io.BytesIO()
        with tarfile.open(fileobj=bad_buf, mode="w") as tf:
            info = tarfile.TarInfo(name=bad_name)
            if is_sym:
                info.type = tarfile.SYMTYPE
                info.linkname = "/etc/passwd"
                tf.addfile(info)
            else:
                info.size = 1
                tf.addfile(info, io.BytesIO(b"x"))
        with pytest.raises(ValueError):
            container_transport.extract_scoped_tar_bytes(
                bad_buf.getvalue(),
                repo_root=fake_repo,
                owned_subdir="campaigns/c1",
                ro_protected_files=frozenset({"Statement.lean"}),
            )

    # Detached-worktree sentinel check: REPO_ROOT resolves dynamically to the script's checkout
    assert Path(run_in_container.__file__).resolve().parent.parent == REPO_ROOT

    # ro_input_dir validation (rejects missing/symlink, accepts real dir on local + remote)
    ro_in = tmp_path / "ext_input"
    ro_in.mkdir()
    (ro_in / "bundle_index.json").write_text("[]", encoding="utf-8")
    with pytest.raises(ValueError, match="non-symlink directory"):
        run_in_container.run_in_container(
            host="local", inner_cmd="echo x", ro_input_dir=tmp_path / "missing_dir", run_id="t4"
        )
    monkeypatch.setattr(subprocess, "run", _fake_run)
    assert (
        run_in_container.run_in_container(
            host="local", inner_cmd="echo x", ro_input_dir=ro_in, run_id="t5"
        )
        == 0
    )
    monkeypatch.setattr(subprocess, "run", _remote_run)
    assert (
        run_in_container.run_in_container(
            host="worker-a", inner_cmd="echo x", ro_input_dir=ro_in, run_id="t6"
        )
        == 0
    )

    # Actual read-only mount enforcement inside live container (/workspace/src must reject writes)
    if OPT_LEAN.is_dir():
        with pytest.raises(OSError):
            (REPO_ROOT / "src" / "_ro_probe.tmp").write_text("x", encoding="utf-8")


def test_run_in_container_pull_on_failure_scope_and_retention(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("CORVIS_MATH_DOCKER_HOSTS", "worker-a")
    fake_repo = tmp_path / "repo"
    (fake_repo / "campaigns" / "c1" / "explore" / "r1").mkdir(parents=True)
    monkeypatch.setattr(run_in_container, "REPO_ROOT", fake_repo)

    # Refused for receipts root, other receipt subdirs, and non-explore/solve paths
    for bad_sub in ("receipts", "receipts/other", "campaigns/c1/solve/lp/extra"):
        with pytest.raises(ValueError, match="--pull-on-failure is restricted"):
            run_in_container.run_in_container(
                host="worker-a",
                inner_cmd="false",
                writable_subdir=bad_sub,
                pull_receipts=True,
                pull_on_failure=True,
            )
    for denied_sub in (
        "campaigns/c1", "campaigns/c1/explore", "campaigns/c1/solve", "campaigns/c1/screen/lp",
    ):
        with pytest.raises(ValueError, match="denied"):
            run_in_container.run_in_container(
                host="worker-a",
                inner_cmd="false",
                writable_subdir=denied_sub,
                pull_receipts=True,
                pull_on_failure=True,
            )

    # Allowed for campaigns/c1/explore/r1: pulls receipt even on exit 7 and returns 7
    tar_buf = io.BytesIO()
    with tarfile.open(fileobj=tar_buf, mode="w") as tf:
        payload = b'{"status":"failed","exit_code":7}\n'
        info = tarfile.TarInfo("campaigns/c1/explore/r1/explore_receipt.json")
        info.size = len(payload)
        tf.addfile(info, io.BytesIO(payload))
    tar_bytes = tar_buf.getvalue()

    docker_rc = 7

    def _fake_ssh(cmd: list[str], **_k: object) -> subprocess.CompletedProcess[object]:
        if _is_image_preflight(cmd):
            return subprocess.CompletedProcess(cmd, 0, PRESENT_IMAGE + "\n", "")
        if _is_remote_cleanup(cmd):
            return subprocess.CompletedProcess(cmd, 0, "", "")
        if len(cmd) >= 3 and "docker run" in cmd[-1]:
            return subprocess.CompletedProcess(cmd, docker_rc, "", "")
        if len(cmd) >= 3 and "tar -cf -" in cmd[-1]:
            return subprocess.CompletedProcess(cmd, 0, tar_bytes, b"")
        return subprocess.CompletedProcess(cmd, 0, "", "")

    monkeypatch.setattr(subprocess, "Popen", lambda cmd, **_k: _FakeExecPopen(cmd))
    monkeypatch.setattr(subprocess, "run", _fake_ssh)
    rc = run_in_container.run_in_container(
        host="worker-a",
        inner_cmd="exit 7",
        writable_subdir="campaigns/c1/explore/r1",
        pull_receipts=True,
        pull_on_failure=True,
        run_id="testpull",
    )
    assert rc == 7
    pulled = fake_repo / "campaigns" / "c1" / "explore" / "r1" / "explore_receipt.json"
    assert pulled.is_file() and '"exit_code":7' in pulled.read_text(encoding="utf-8")

    (fake_repo / "receipts" / "e2b_preflight").mkdir(parents=True, exist_ok=True)
    with pytest.raises(ValueError, match="restricted to campaigns"):
        run_in_container.run_in_container(
            host="worker-a",
            inner_cmd="exit 2",
            writable_subdir="receipts/e2b_preflight",
            pull_receipts=True,
            pull_on_failure=True,
            run_id="testpullpf",
        )


def _closure_repo(tmp_path: Path) -> Path:
    repo = tmp_path / "repo"
    lock_dir = repo / "receipts" / "batch" / "locks" / "p1"
    lock_dir.mkdir(parents=True)
    (lock_dir / "lock.json").write_text("{}\n", encoding="utf-8")
    (lock_dir / "Statement.lean").write_text("def P : Prop := True\n", encoding="utf-8")
    (repo / "receipts" / "other.json").write_text("not declared\n", encoding="utf-8")
    (repo / "campaigns" / "c1").mkdir(parents=True)
    return repo.resolve()


def test_receipt_closure_is_declared_hash_verified_and_bounded(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    repo = _closure_repo(tmp_path)
    deps = ("receipts/batch/locks/p1", "receipts/batch/locks/p1/lock.json")
    manifest = container_transport.receipt_closure_manifest(repo, deps)
    rows = [line.split("  ") for line in manifest.splitlines()]
    assert [path for _, path in rows] == [
        "receipts/batch/locks/p1/Statement.lean", "receipts/batch/locks/p1/lock.json",
    ]
    assert rows[1][0] == hashlib.sha256(b"{}\n").hexdigest()

    # Real tar and sha256sum, exactly as the remote host runs them.
    tar_cmd, check = container_transport.closure_tar_and_check(repo, manifest)
    remote = tmp_path / "remote"
    remote.mkdir()
    packed = subprocess.run(tar_cmd, capture_output=True, check=True).stdout
    subprocess.run(["tar", "-C", str(remote), "-xf", "-"], input=packed, check=True)
    assert sorted(p.name for p in remote.rglob("*") if p.is_file()) == ["Statement.lean",
                                                                        "lock.json"]
    assert subprocess.run(["bash", "-c", check], cwd=remote, check=False).returncode == 0
    (remote / "receipts/batch/locks/p1/lock.json").write_text("{\"tampered\": 1}\n")
    assert subprocess.run(
        ["bash", "-c", check], cwd=remote, capture_output=True, check=False,
    ).returncode != 0

    (repo / "receipts" / "link.json").symlink_to(repo / "receipts" / "other.json")
    # Links to directories, as the declared root or inside it, refuse instead of vanishing.
    (repo / "receipts" / "empty").mkdir()
    (repo / "receipts" / "dir_link").symlink_to(repo / "receipts" / "empty")
    (repo / "receipts" / "holder").mkdir()
    (repo / "receipts" / "holder" / "inner_link").symlink_to(repo / "receipts" / "batch")
    (repo / "receipts" / "dangling").symlink_to(repo / "receipts" / "nowhere")
    for bad in ("/etc/passwd", "campaigns/c1", "receipts/../campaigns", "receipts/missing",
                "receipts/link.json", "receipts/dir_link", "receipts/holder",
                "receipts/dangling", "receipts/dir_link/x.json"):
        with pytest.raises(ValueError):
            container_transport.receipt_closure_manifest(repo, (bad,))
    for name in ("new\nline.json", "back\\slash.json", "tab\t.json"):
        (repo / "receipts" / name).write_text("{}\n", encoding="utf-8")
        with pytest.raises(ValueError, match="not manifest-safe"):
            container_transport.receipt_closure_manifest(repo, (f"receipts/{name}",))

    # Oversize is refused from stat alone: no declared file is read.
    hashed: list[Path] = []

    def _spy_hash(path: Path, size: int) -> str:
        hashed.append(path)
        return "0" * 64

    monkeypatch.setattr(container_transport, "_sha256_of_exact_size", _spy_hash)
    monkeypatch.setattr(container_transport, "MAX_RECEIPT_CLOSURE_BYTES", 4)
    with pytest.raises(ValueError, match="exceeds 4 bytes"):
        container_transport.receipt_closure_manifest(repo, deps)
    assert hashed == []
    monkeypatch.undo()

    # A file that grows or shrinks after admission is refused, never hashed at a new size.
    lock = repo / "receipts/batch/locks/p1/lock.json"
    for admitted in (len(b"{}\n") - 1, len(b"{}\n") + 1):
        with pytest.raises(ValueError, match="changed size"):
            container_transport._sha256_of_exact_size(lock, admitted)


def test_receipt_closure_names_with_spaces_round_trip(tmp_path: Path) -> None:
    repo = _closure_repo(tmp_path)
    spaced = repo / "receipts" / "two  spaces.json"
    spaced.write_text("[]\n", encoding="utf-8")
    manifest = container_transport.receipt_closure_manifest(repo, ("receipts/two  spaces.json",))
    tar_cmd, check = container_transport.closure_tar_and_check(repo, manifest)
    remote = tmp_path / "remote"
    remote.mkdir()
    packed = subprocess.run(tar_cmd, capture_output=True, check=True).stdout
    subprocess.run(["tar", "-C", str(remote), "-xf", "-"], input=packed, check=True)
    assert (remote / "receipts" / "two  spaces.json").read_bytes() == b"[]\n"
    assert subprocess.run(["bash", "-c", check], cwd=remote, check=False).returncode == 0


def test_remote_run_syncs_only_the_verified_closure(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("CORVIS_MATH_DOCKER_HOSTS", "worker-a")
    repo = _closure_repo(tmp_path)
    monkeypatch.setattr(run_in_container, "REPO_ROOT", repo)
    pushed: list[list[str]] = []
    ssh_cmds: list[str] = []

    def _fake_popen(cmd: list[str], **_k: object) -> _FakeExecPopen:
        if cmd[0] == "tar":
            pushed.append(cmd)
        else:
            ssh_cmds.append(cmd[-1])
        return _FakeExecPopen(cmd)

    def _fake_run(cmd: list[str], **_k: object) -> subprocess.CompletedProcess[str]:
        if _is_image_preflight(cmd):
            return subprocess.CompletedProcess(cmd, 0, PRESENT_IMAGE + "\n", "")
        ssh_cmds.append(cmd[-1])
        if _is_remote_cleanup(cmd):
            return subprocess.CompletedProcess(cmd, 0, "", "")
        return subprocess.CompletedProcess(cmd, 0, "", "")

    monkeypatch.setattr(subprocess, "Popen", _fake_popen)
    monkeypatch.setattr(subprocess, "run", _fake_run)
    assert run_in_container.run_in_container(
        host="worker-a", inner_cmd="true", receipt_paths=("receipts/batch/locks/p1",),
        run_id="closure",
    ) == 0
    assert "--exclude=./receipts" in pushed[0]
    assert pushed[1][-2:] == ["receipts/batch/locks/p1/Statement.lean",
                              "receipts/batch/locks/p1/lock.json"]
    assert "sha256sum --strict --quiet -c -" in ssh_cmds[1]

    def _failing_ssh(cmd: list[str], **_k: object) -> subprocess.CompletedProcess[str]:
        if _is_image_preflight(cmd):
            return subprocess.CompletedProcess(cmd, 0, PRESENT_IMAGE + "\n", "")
        ssh_cmds.append(cmd[-1])
        rc = 1 if "sha256sum" in cmd[-1] else 0
        return subprocess.CompletedProcess(cmd, rc, "", "")

    monkeypatch.setattr(subprocess, "run", _failing_ssh)
    ssh_cmds.clear()
    with pytest.raises(RuntimeError, match="Sync to worker-a failed"):
        run_in_container.run_in_container(
            host="worker-a", inner_cmd="true", receipt_paths=("receipts/batch/locks/p1",),
            run_id="closure-bad",
        )
    assert ssh_cmds[-1].startswith("rm -rf ") and not any("docker run" in c for c in ssh_cmds)
    with pytest.raises(ValueError, match="missing"):
        run_in_container.run_in_container(
            host="worker-a", inner_cmd="true", receipt_paths=("receipts/absent",),
        )


def test_a_replay_runs_exactly_the_image_id_its_receipt_pins(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    """--image-digest runs that image id or refuses; it never falls back to the current tag."""
    pinned = "sha256:" + "6" * 64
    other = "sha256:" + "7" * 64
    fake_repo = tmp_path / "repo"
    (fake_repo / "campaigns" / "c1").mkdir(parents=True)
    monkeypatch.setenv("CORVIS_MATH_DOCKER_HOSTS", "worker-a")
    monkeypatch.setattr(run_in_container, "REPO_ROOT", fake_repo)
    monkeypatch.setattr(socket, "gethostname", lambda: "worker-a")

    tag = run_in_container.IMAGE_TAG
    assert run_in_container.validate_image(tag) == tag
    assert run_in_container.validate_image(pinned) == pinned
    for bad in ("erdos-pilot-verifier:v4.33.1", "sha256:abc", "latest", pinned + " "):
        with pytest.raises(run_in_container.ImageInvalidError, match="ERDOS_IMAGE_INVALID"):
            run_in_container.run_in_container(host="local", inner_cmd="true", image=bad)

    def _daemon(holds: str, *, patch_popen: bool = True) -> list[list[str]]:
        """A Docker host holding only `holds`, local or over ssh; returns the commands run."""
        seen: list[list[str]] = []

        def _run(cmd: list[str], **_k: object) -> subprocess.CompletedProcess[str]:
            seen.append(cmd)
            if _is_remote_cleanup(cmd):
                return subprocess.CompletedProcess(cmd, 0, "", "")
            inspected = cmd[3] if cmd[:3] == ["docker", "image", "inspect"] else (
                cmd[-1].split()[3] if _is_image_preflight(cmd) else None
            )
            if inspected is None:
                return subprocess.CompletedProcess(cmd, 0, "", "")
            if inspected == holds:
                return subprocess.CompletedProcess(cmd, 0, holds + "\n", "")
            return subprocess.CompletedProcess(cmd, 1, "", f"No such image: {inspected}")

        monkeypatch.setattr(subprocess, "run", _run)
        if patch_popen:
            monkeypatch.setattr(
                subprocess, "Popen", lambda cmd, **_k: _FakeExecPopen(cmd, seen=seen)
            )
        return seen

    # Local: the pinned id is inspected, run, and exported as the executing identity.
    seen = _daemon(pinned)
    assert run_in_container.run_in_container(
        host="local", inner_cmd="true", image=pinned,
        writable_subdir="campaigns/c1/solve/s1", run_id="p1",
    ) == 0
    assert ["docker", "image", "inspect", pinned, "--format", "{{.Id}}"] in seen
    run_cmd = next(c for c in seen if c[:2] == ["docker", "run"])
    assert run_cmd[run_cmd.index("-w") + 2] == pinned
    assert f"ERDOS_IMAGE_DIGEST={pinned}" in run_cmd
    sub = fake_repo / "campaigns" / "c1" / "solve" / "s1"
    assert f"{sub}:/workspace/campaigns/c1/solve/s1:rw" in run_cmd

    # Local and remote: an image the host lacks is refused by name and nothing runs or is sent.
    class _NoPush:
        def __init__(self, *_a: object, **_k: object) -> None:
            raise AssertionError("nothing is sent to a host lacking the image")

    monkeypatch.setattr(subprocess, "Popen", _NoPush)
    for host, where in (("local", "the local Docker daemon"), ("worker-a", "worker-a")):
        seen = _daemon(other, patch_popen=False)
        refusal = f"ERDOS_IMAGE_UNAVAILABLE: {pinned} is not on {where} "
        with pytest.raises(run_in_container.ImageUnavailableError, match=refusal):
            run_in_container.run_in_container(
                host=host, inner_cmd="true", image=pinned, run_id="p2"
            )
        assert not any(c[:2] == ["docker", "run"] or "docker run" in c[-1] for c in seen)

    # Remote: the run inspects and runs the pinned id, exporting what the host resolved.
    seen = _daemon(pinned)
    assert run_in_container.run_in_container(
        host="worker-a", inner_cmd="true", image=pinned,
        writable_subdir="campaigns/c1/solve/s1", run_id="p3",
    ) == 0
    assert seen[0] == ["ssh", "worker-a", f"docker image inspect {pinned} --format '{{{{.Id}}}}'"]
    remote = next(c[-1] for c in seen if "docker run" in c[-1])
    assert f"-e ERDOS_IMAGE_DIGEST={pinned}" in remote
    assert f"-w /workspace {pinned} timeout --kill-after=5 300 bash -lc true" in remote
    assert '/campaigns/c1/solve/s1:/workspace/campaigns/c1/solve/s1:rw"' in remote

    # A daemon that answers another id for the pinned one is refused, never run under it.
    def _wrong_id(cmd: list[str], **_k: object) -> subprocess.CompletedProcess[str]:
        return subprocess.CompletedProcess(cmd, 0, other + "\n", "")

    monkeypatch.setattr(subprocess, "run", _wrong_id)
    with pytest.raises(run_in_container.ImageUnavailableError, match="nothing ran"):
        run_in_container.run_in_container(host="local", inner_cmd="true", image=pinned)

    # The command line passes --image-digest through and otherwise runs the pinned tag.
    called: list[str] = []

    def _record(**kwargs: object) -> int:
        image = kwargs["image"]
        assert isinstance(image, str)
        called.append(image)
        return 0

    monkeypatch.setattr(run_in_container, "run_in_container", _record)
    for argv, image in (
        (["--image-digest", pinned, "true"], pinned),
        (["true"], run_in_container.IMAGE_TAG),
    ):
        monkeypatch.setattr(sys, "argv", ["run_in_container.py", *argv])
        assert run_in_container.main() == 0
        assert called[-1] == image
    capsys.readouterr()

    # A malformed id is a usage error naming ERDOS_IMAGE_INVALID; nothing is called.
    malformed = ["run_in_container.py", "--image-digest", "sha256:abc", "true"]
    monkeypatch.setattr(sys, "argv", malformed)
    with pytest.raises(SystemExit) as usage:
        run_in_container.main()
    assert usage.value.code == 2 and len(called) == 2
    assert "argument --image-digest: ERDOS_IMAGE_INVALID: 'sha256:abc'" in capsys.readouterr().err

    # An image the host lacks is one stderr refusal and its own exit status, not a traceback.
    def _absent(**_kwargs: object) -> int:
        raise run_in_container.ImageUnavailableError(f"ERDOS_IMAGE_UNAVAILABLE: {pinned} absent")

    monkeypatch.setattr(run_in_container, "run_in_container", _absent)
    monkeypatch.setattr(sys, "argv", ["run_in_container.py", "--image-digest", pinned, "true"])
    assert run_in_container.main() == run_in_container.IMAGE_UNAVAILABLE_EXIT == 3
    assert capsys.readouterr() == ("", f"ERDOS_IMAGE_UNAVAILABLE: {pinned} absent\n")


def test_graph_tags_are_allowed() -> None:
    pinned = "sha256:" + "a" * 64
    assert set(run_in_container.GRAPH_TOOL_IMAGE_TAGS) == {"lrat", "leansms", "flag"}
    for tag in run_in_container.GRAPH_TOOL_IMAGE_TAGS.values():
        assert run_in_container.validate_image(tag) == tag
    assert run_in_container.validate_image(pinned) == pinned
    with pytest.raises(run_in_container.ImageInvalidError, match="ERDOS_IMAGE_INVALID"):
        run_in_container.validate_image("erdos-pilot-verifier:latest")
