"""Strict boundary and dispatch tests for `scripts/host_launcher.py`."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
from pathlib import Path

import pytest

from scripts import host_launcher, host_prepare, run_in_container

HEAD_SHA = "a" * 40


def test_host_prepare_capture_and_launcher(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    _init_git_repo(repo)
    cache = tmp_path / "cache"
    cache.mkdir()
    queue = tmp_path / "queue.json"
    queue.write_text("{}")
    urls: list[str] = []

    def fetch(
        *, venue_id: str, url: str, cache_dir: Path, timeout: float = 20.0,
    ) -> tuple[dict[str, object], bytes]:
        urls.append(url)
        body = url.encode()
        digest = hashlib.sha256(body).hexdigest()
        filename = f"{venue_id}_{digest[:16]}.raw"
        (cache_dir / filename).write_bytes(body)
        return {"url": url, "status_code": 200, "body_file": filename,
                "body_sha256": digest, "retrieved_utc": "2026-12-15T00:00:00Z"}, body

    monkeypatch.setattr(host_prepare, "fetch_to_cache", fetch)
    commands: list[list[str]] = []

    def run(cmd: list[str], *, check: bool) -> subprocess.CompletedProcess[str]:
        commands.append(cmd)
        stage = Path(cmd[cmd.index("--ro-input-dir") + 1])
        bundle = json.loads((stage / "capture/bundle.json").read_text())
        assert bundle["selections"][0]["declaration"] == "erdos_85"
        assert bundle["upstream_revision"] == HEAD_SHA
        return subprocess.CompletedProcess(cmd, 0)

    monkeypatch.setattr(host_prepare, "resolve_git_provenance", lambda _: (HEAD_SHA, False, None))
    monkeypatch.setattr(subprocess, "run", run)
    assert host_prepare.launch_prepare(
        queue_path=queue, keys=("erdos:85",), revision=HEAD_SHA, run_id="source-run",
        cache_dir=cache, repo_root=repo,
    ) == 0
    assert urls == [
        f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{HEAD_SHA}/"
        "FormalConjectures/ErdosProblems/85.lean", "https://www.erdosproblems.com/85",
    ]
    assert "python3 -m math_engine prepare" in commands[0][-1]
    assert "--out-dir /workspace/campaigns/source-preparation/source-run/result" in commands[0][-1]
    assert "--pull-receipts" in commands[0]
    existing = repo / "campaigns/source-preparation/source-run"
    existing.mkdir(parents=True)
    (existing / "sentinel").write_bytes(b"preserved")
    with pytest.raises(FileExistsError):
        host_prepare.launch_prepare(
            queue_path=queue, keys=("erdos:85",), revision=HEAD_SHA, run_id="source-run",
            cache_dir=cache, repo_root=repo,
        )
    assert (existing / "sentinel").read_bytes() == b"preserved"
    with pytest.raises(ValueError, match="budget"):
        host_prepare.launch_prepare(
            queue_path=queue, keys=("erdos:85",), revision=HEAD_SHA, run_id="other",
            cache_dir=cache, timeout_seconds=float("nan"), repo_root=repo,
        )
    for keys, revision, declarations in (
        (("erdos:85",), "main", {}), ((), HEAD_SHA, {}),
        (("erdos:85", "erdos:85"), HEAD_SHA, {}), (("../85",), HEAD_SHA, {}),
        (("erdos:85",), HEAD_SHA, {"erdos:86": "erdos_86"}),
    ):
        with pytest.raises(ValueError):
            host_prepare.capture_selected_sources(
                queue_path=queue, keys=keys, revision=revision, cache_dir=cache,
                declarations=declarations,
            )


def _init_git_repo(repo: Path) -> str:
    env = {
        **os.environ,
        "GIT_AUTHOR_NAME": "Test",
        "GIT_AUTHOR_EMAIL": "t@example.test",
        "GIT_COMMITTER_NAME": "Test",
        "GIT_COMMITTER_EMAIL": "t@example.test",
    }
    subprocess.run(["git", "-C", str(repo), "init", "-b", "main"], check=True, env=env)
    (repo / "README.md").write_text("clean\n", encoding="utf-8")
    subprocess.run(["git", "-C", str(repo), "add", "README.md"], check=True, env=env)
    subprocess.run(["git", "-C", str(repo), "commit", "-m", "init"], check=True, env=env)
    return subprocess.run(
        ["git", "-C", str(repo), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()


def test_host_launcher_sanitize_and_git_provenance(tmp_path: Path) -> None:
    assert host_launcher.sanitize_key_segment("erdos-84") == "erdos-84"
    for bad in ("", ".", "..", "../escape", "bad/slash", "has space"):
        with pytest.raises(ValueError, match="Unsafe problem/campaign key"):
            host_launcher.sanitize_key_segment(bad)

    repo = tmp_path / "repo"
    repo.mkdir()
    head = _init_git_repo(repo)
    sha, dirty, diff_sha = host_launcher.resolve_git_provenance(repo)
    assert sha == head and not dirty and diff_sha is None

    (repo / "README.md").write_text("modified\n", encoding="utf-8")
    sha2, dirty2, diff_sha2 = host_launcher.resolve_git_provenance(repo)
    assert sha2 == head and dirty2 and diff_sha2 is not None and len(diff_sha2) == 64

    not_git = tmp_path / "nogit"
    not_git.mkdir()
    with pytest.raises(RuntimeError, match="Unable to resolve 40-hex git HEAD"):
        host_launcher.resolve_git_provenance(not_git)


def test_host_launcher_solve_screen_explore_solvers_dispatch(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    head = _init_git_repo(repo)
    runner = tmp_path / "run_in_container.py"
    runner.write_text("# stub\n", encoding="utf-8")

    payload = tmp_path / "payload.json"
    payload.write_text('{"x": 1}\n', encoding="utf-8")
    script = tmp_path / "probe.py"
    script.write_text("print('ok')\n", encoding="utf-8")
    in_dir = tmp_path / "inputs"
    in_dir.mkdir()
    (in_dir / "data.txt").write_text("42\n", encoding="utf-8")

    captured: list[list[str]] = []

    def _fake_run(cmd: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        captured.append(list(cmd))
        # Verify staged --ro-input-dir exists during invocation
        if "--ro-input-dir" in cmd:
            ro_dir = Path(cmd[cmd.index("--ro-input-dir") + 1])
            assert ro_dir.is_dir()
        return subprocess.CompletedProcess(cmd, 0, "", "")

    monkeypatch.setattr(subprocess, "run", _fake_run)

    # solve with explicit head_sha
    rc_solve = host_launcher.launch_solve(
        host="worker-a",
        solver="exact_rational_lp_cert",
        problem_key="erdos:84",
        payload_path=payload,
        head_sha=HEAD_SHA,
        repo_root=repo,
        runner_script=runner,
    )
    assert rc_solve == 0
    assert "python3 -m math_engine solve" in captured[-1][-1]
    assert "--verify-replay" not in captured[-1][-1]
    assert "--writable-subdir" in captured[-1]
    assert "campaigns/erdos-84/solve/exact_rational_lp_cert" in captured[-1]
    # Default solve dir keeps rejected/inconclusive results; a custom WORK_DIR does not.
    assert "--pull-on-failure" in captured[-1]
    assert "--receipt-path" not in captured[-1]
    # Receipts the payload names are declared as the run's read-only closure, nothing else.
    payload_deps = tmp_path / "payload_deps.json"
    payload_deps.write_text(json.dumps({
        "lock_path": "/workspace/receipts/batch/locks/p1/lock.json",
        "nested": [{"root": "/workspace/receipts/batch/locks/p1"}, 3, None],
        "source": "theorem t : True := by trivial -- /workspace/receipts/not-a-path",
        "elsewhere": "/workspace/campaigns/c1/spec.json",
    }), encoding="utf-8")
    host_launcher.launch_solve(
        host="worker-a", solver="lean4_repair_loop", problem_key="erdos:84",
        payload_path=payload_deps, head_sha=HEAD_SHA, repo_root=repo, runner_script=runner,
    )
    declared = [captured[-1][i + 1] for i, a in enumerate(captured[-1]) if a == "--receipt-path"]
    assert declared == ["receipts/batch/locks/p1", "receipts/batch/locks/p1/lock.json"]
    host_launcher.launch_solve(
        host="worker-a", solver="exact_rational_lp_cert", problem_key="erdos:84",
        payload_path=payload, head_sha=HEAD_SHA, work_dir_rel="receipts/custom-solve",
        repo_root=repo, runner_script=runner,
    )
    assert "--pull-on-failure" not in captured[-1]
    assert "receipts/custom-solve" in captured[-1]

    with pytest.raises(ValueError, match="40-hex"):
        host_launcher.launch_solve(
            host="worker-a",
            solver="exact_rational_lp_cert",
            problem_key="erdos:84",
            payload_path=payload,
            head_sha="short",
            repo_root=repo,
            runner_script=runner,
        )

    # explore with inputs + script_args + git provenance (use real git via monkeypatch bypass)
    monkeypatch.setattr(
        host_launcher,
        "resolve_git_provenance",
        lambda _r: (head, True, "b" * 64),
    )
    rc_exp = host_launcher.launch_explore(
        host="worker-c",
        script_path=script,
        problem_key="erdos-84",
        run_id="exp-test",
        input_dir=in_dir,
        script_args=("--k-max", "10"),
        repo_root=repo,
        runner_script=runner,
    )
    assert rc_exp == 0
    assert "python3 -m math_engine explore run" in captured[-1][-1]
    assert "--input-dir /input/inputs" in captured[-1][-1]
    assert "--git-dirty --git-dirty-diff-sha256" in captured[-1][-1]
    assert "-- --k-max 10" in captured[-1][-1]
    assert "campaigns/erdos-84/explore/exp-test" in captured[-1]
    assert "--pull-on-failure" in captured[-1]

    # Host-side refusal when run_id directory already exists (immutable)
    existing_exp = repo / "campaigns" / "erdos-84" / "explore" / "exp-existing"
    existing_exp.mkdir(parents=True)
    (existing_exp / "explore_receipt.json").write_text("{}\n", encoding="utf-8")
    with pytest.raises(FileExistsError, match="immutable"):
        host_launcher.launch_explore(
            host="worker-c",
            script_path=script,
            problem_key="erdos-84",
            run_id="exp-existing",
            repo_root=repo,
            runner_script=runner,
        )

    # solvers
    rc_solvers = host_launcher.launch_solvers(
        host="worker-a",
        solver_id="exact_rational_lp_cert",
        as_json=True,
        runner_script=runner,
    )
    assert rc_solvers == 0
    assert (
        "python3 -m math_engine solvers --solver exact_rational_lp_cert --json" in captured[-1][-1]
    )

    # Symlink rejection for regular file & input dir
    sym_file = tmp_path / "sym.json"
    sym_file.symlink_to(payload)
    with pytest.raises(ValueError, match="non-symlink file"):
        host_launcher.launch_solve(
            host="worker-a",
            solver="exact_rational_lp_cert",
            problem_key="erdos-84",
            payload_path=sym_file,
            head_sha=HEAD_SHA,
            repo_root=repo,
            runner_script=runner,
        )
    bad_dir = tmp_path / "bad_inputs"
    bad_dir.mkdir()
    (bad_dir / "link.txt").symlink_to(payload)
    with pytest.raises(ValueError, match="symlinks"):
        host_launcher.launch_explore(
            host="worker-a",
            script_path=script,
            problem_key="erdos-84",
            input_dir=bad_dir,
            repo_root=repo,
            runner_script=runner,
        )
    with pytest.raises(ValueError, match="non-symlink directory"):
        host_launcher.launch_explore(
            host="worker-a",
            script_path=script,
            problem_key="erdos-84",
            input_dir=tmp_path / "missing_dir",
            repo_root=repo,
            runner_script=runner,
        )

    # CLI main() dispatch across all 4 subcommands
    monkeypatch.setattr(host_launcher, "REPO_ROOT", repo)
    monkeypatch.setattr(host_launcher, "RUNNER_SCRIPT", runner)
    assert (
        host_launcher.main(
            [
                "solve",
                "--solver",
                "exact_rational_lp_cert",
                "--key",
                "erdos-84",
                "--payload",
                str(payload),
            ]
        )
        == 0
    )
    assert host_launcher.main(
        ["explore", "--script", str(script), "--key", "erdos-84", "--args=--fail"]
    ) == 0
    assert "-- --fail" in captured[-1][-1]
    assert host_launcher.main(
        ["explore", "--script", str(script), "--key", "erdos-84", "--args=--n 5"]
    ) == 0
    assert host_launcher.main(["solvers", "--json"]) == 0


def test_explore_uses_the_named_image(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    head = _init_git_repo(repo)
    runner = tmp_path / "run_in_container.py"
    runner.write_text("# stub\n", encoding="utf-8")
    script = tmp_path / "probe.py"
    script.write_text("print('ok')\n", encoding="utf-8")
    captured: list[list[str]] = []

    def _fake_run(cmd: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
        captured.append(list(cmd))
        return subprocess.CompletedProcess(cmd, 0, "", "")

    monkeypatch.setattr(subprocess, "run", _fake_run)
    monkeypatch.setattr(host_launcher, "resolve_git_provenance", lambda _r: (head, False, None))
    lrat_tag = run_in_container.GRAPH_TOOL_IMAGE_TAGS["lrat"]

    assert host_launcher.launch_explore(
        host="local",
        script_path=script,
        problem_key="graph-tools-lrat",
        run_id="r1",
        image=lrat_tag,
        repo_root=repo,
        runner_script=runner,
    ) == 0
    idx = captured[-1].index("--image-digest")
    assert captured[-1][idx + 1] == lrat_tag

    assert host_launcher.launch_explore(
        host="local",
        script_path=script,
        problem_key="graph-tools-lrat",
        run_id="r2",
        repo_root=repo,
        runner_script=runner,
    ) == 0
    idx2 = captured[-1].index("--image-digest")
    assert captured[-1][idx2 + 1] == run_in_container.IMAGE_TAG

    monkeypatch.setattr(host_launcher, "REPO_ROOT", repo)
    monkeypatch.setattr(host_launcher, "RUNNER_SCRIPT", runner)
    assert host_launcher.main(
        ["explore", "--script", str(script), "--key", "graph-tools-lrat", "--tool-image", "lrat"]
    ) == 0
    idx3 = captured[-1].index("--image-digest")
    assert captured[-1][idx3 + 1] == lrat_tag
