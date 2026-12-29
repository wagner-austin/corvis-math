"""Standalone Makefile, check, publish, instructions, and pre-push hook boundary tests."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from scripts.check_hygiene import check_agent_instructions, render_agent_instructions

REPO_ROOT = Path(__file__).resolve().parent.parent
IMAGE_DIGEST = "sha256:" + "a" * 64
READ_BY_MAKE = (
    "HOST",
    "CPUS",
    "MEMORY",
    "CHECK_CPUS",
    "CHECK_MEMORY",
    "CHECK_XDIST_WORKERS",
    "CHECK_CGROUP_PARENT",
    "CHECK_CONTAINER_NAME",
    "PYTEST_MARK_EXPR",
    "PYTEST_EXTRA_ARGS",
    "RUN_LINT_TYPECHECK",
    "HYGIENE_FLAGS",
    "GNUMAKEFLAGS",
)

# Stand-in for python3, docker, ssh, and gh; logs invocations and simulates targeted failures.
STAND_IN = """#!{python}
import json, os, sys
from pathlib import Path

name = Path(sys.argv[0]).name
calls_path = Path({calls!r})
with calls_path.open("a", encoding="utf-8") as handle:
    handle.write(json.dumps([name, *sys.argv[1:]]) + "\\n")

if name == "docker" and sys.argv[1:3] == ["image", "inspect"]:
    if os.environ.get("STAND_IN_MISSING_IMAGE") == "1":
        raise SystemExit(1)
    print({digest!r})
    raise SystemExit(0)

if name == "docker" and sys.argv[1:2] == ["ps"]:
    ps_mode = os.environ.get("STAND_IN_DOCKER_PS", "empty")
    if ps_mode == "error":
        sys.stderr.write("docker ps failed\\n")
        raise SystemExit(17)
    if ps_mode == "sticky":
        print("stuck-container-id")
        raise SystemExit(0)
    raise SystemExit(0)

if name == "docker" and sys.argv[1:2] == ["rm"]:
    if os.environ.get("STAND_IN_DOCKER_RM_FAIL") == "1":
        sys.stderr.write("docker rm failed\\n")
        raise SystemExit(23)
    raise SystemExit(0)

if name == "gh" and sys.argv[1:3] == ["run", "list"]:
    mode = os.environ.get("STAND_IN_GH_MODE", "pass")
    if mode == "fail-list":
        sys.stderr.write("gh auth failed\\n")
        raise SystemExit(1)
    if mode == "empty-list":
        print("")
        raise SystemExit(0)
    print("987654321")
    raise SystemExit(0)

if name == "gh" and sys.argv[1:3] == ["run", "watch"]:
    mode = os.environ.get("STAND_IN_GH_MODE", "pass")
    raise SystemExit(0 if mode == "pass" else 1)

fail_token = os.environ.get("STAND_IN_FAILS", "")
if fail_token and (fail_token == name or fail_token in sys.argv[1:]):
    raise SystemExit(1)
raise SystemExit(0)
"""


class Bench:
    """Isolated copy of Makefile + scripts/run_in_container.py with recorded stand-in tools."""

    def __init__(self, root: Path) -> None:
        self.calls_path = root / "calls.jsonl"
        self.bin = root / "bin"
        self.bin.mkdir()
        for name in ("python3", "docker", "ssh", "gh"):
            program = self.bin / name
            program.write_text(
                STAND_IN.format(
                    python=sys.executable,
                    calls=str(self.calls_path),
                    digest=IMAGE_DIGEST,
                ),
                encoding="utf-8",
            )
            program.chmod(0o755)
        self.repo = root / "repo"
        (self.repo / "scripts").mkdir(parents=True)
        for name in ("Makefile", "scripts/run_in_container.py"):
            shutil.copyfile(REPO_ROOT / name, self.repo / name)
        self.git("init", "--quiet", "-b", "main")
        self.git("add", ".")
        self.git("commit", "--quiet", "--message", "initial tree")

    def git(self, *args: str) -> str:
        identity = ("-c", "user.name=bench", "-c", "user.email=bench@example.invalid")
        proc = subprocess.run(
            ["git", *identity, *args],
            cwd=self.repo,
            capture_output=True,
            text=True,
            check=True,
        )
        return proc.stdout.strip()

    def make(self, *args: str, env: dict[str, str]) -> subprocess.CompletedProcess[str]:
        kept = {
            key: value
            for key, value in os.environ.items()
            if key not in READ_BY_MAKE and not key.startswith("MAKE")
        }
        path = f"{self.bin}{os.pathsep}{os.environ['PATH']}"
        return subprocess.run(
            ["make", "--no-print-directory", "-C", str(self.repo), *args],
            capture_output=True,
            text=True,
            check=False,
            env={**kept, "PATH": path, **env},
        )

    def calls(self) -> list[list[str]]:
        if not self.calls_path.exists():
            return []
        return [json.loads(line) for line in self.calls_path.read_text("utf-8").splitlines()]


@pytest.fixture
def bench(tmp_path: Path) -> Bench:
    return Bench(tmp_path)


def _option(call: list[str], name: str) -> str:
    assert call.count(name) == 1
    return call[call.index(name) + 1]


def test_make_check_runs_hygiene_and_bounded_docker_with_standard_tools(bench: Bench) -> None:
    done = bench.make(
        "check",
        "CHECK_CGROUP_PARENT=corvis-gh-jobs.slice",
        "CHECK_CONTAINER_NAME=ci-test-1",
        "PYTEST_EXTRA_ARGS=--durations=20",
        env={},
    )
    assert done.returncode == 0, done.stderr
    assert "=== ALL CHECKS PASSED ===" in done.stdout
    calls = bench.calls()
    hygiene, inspect_call, docker_run, ps_check1, ps_check2 = calls
    assert hygiene == ["python3", "scripts/check_hygiene.py"]
    assert inspect_call[:3] == ["docker", "image", "inspect"]
    assert docker_run[:2] == ["docker", "run"]
    assert "--network=none" in docker_run
    assert "--read-only" in docker_run
    assert "--cap-drop=ALL" in docker_run
    assert "--cgroup-parent=corvis-gh-jobs.slice" in docker_run
    assert _option(docker_run, "--name") == "ci-test-1"
    assert _option(docker_run, "--cpus") == "6"
    assert _option(docker_run, "--memory") == "8g"
    assert _option(docker_run, "--memory-swap") == "8g"
    assert "PYTEST_XDIST_AUTO_NUM_WORKERS=4" in docker_run
    assert "io.corvis.fleet.probe=session" in docker_run
    assert "io.corvis.gh-runner=corvis-math" in docker_run
    assert IMAGE_DIGEST in docker_run
    inner_cmd = docker_run[-1]
    assert "CHECK_IMAGE_DIGEST" in inner_cmd
    assert "uv sync --locked --check --no-install-project" in inner_cmd
    assert "ruff check src scripts tests" in inner_cmd
    assert "mypy src scripts tests" in inner_cmd
    assert "pytest -n auto -o" in inner_cmd
    assert "--timeout=" not in inner_cmd
    assert "--durations=20" in inner_cmd
    assert 'coverage report --include="src/erdos_verifier/*" --show-missing --fail-under=90' in (
        inner_cmd
    )
    assert "scripts/host_verify_campaign.py" in inner_cmd
    assert "--fail-under=80" in inner_cmd
    assert "PYTEST_MARK_EXPR=not lean" in docker_run
    assert ps_check1 == ["docker", "ps", "-aq", "--filter", "name=^/ci-test-1$"]
    assert ps_check2 == ["docker", "ps", "-aq", "--filter", "name=^/ci-test-1$"]


def test_make_check_supports_lean_smoke_without_lint_or_coverage(bench: Bench) -> None:
    smoke = bench.make(
        "check",
        "CHECK_CPUS=4",
        "CHECK_MEMORY=8g",
        "CHECK_XDIST_WORKERS=1",
        "CHECK_CGROUP_PARENT=corvis-gh-jobs.slice",
        "CHECK_CONTAINER_NAME=ci-lean-1",
        "RUN_LINT_TYPECHECK=0",
        "PYTEST_MARK_EXPR=lean",
        env={},
    )
    assert smoke.returncode == 0, smoke.stderr
    calls = bench.calls()
    assert not any(c[0] == "python3" for c in calls)
    inspect_call, docker_run, ps_check1, ps_check2 = calls
    assert inspect_call[:3] == ["docker", "image", "inspect"]
    assert _option(docker_run, "--cpus") == "4"
    assert _option(docker_run, "--memory") == "8g"
    assert "PYTEST_XDIST_AUTO_NUM_WORKERS=1" in docker_run
    assert "RUN_LINT_TYPECHECK=0" in docker_run
    assert "PYTEST_MARK_EXPR=lean" in docker_run
    assert 'mark_args=(-m "$PYTEST_MARK_EXPR")' in docker_run[-1]
    assert ps_check1 == ["docker", "ps", "-aq", "--filter", "name=^/ci-lean-1$"]
    assert ps_check2 == ["docker", "ps", "-aq", "--filter", "name=^/ci-lean-1$"]


def test_github_workflows_run_on_github_hosted_ubuntu_latest() -> None:
    check_text = (REPO_ROOT / ".github" / "workflows" / "check.yml").read_text(encoding="utf-8")
    assert "contents: read" in check_text
    assert "runs-on: ubuntu-latest" in check_text
    assert "self-hosted" not in check_text
    assert "make check-local" in check_text
    assert "actions/checkout@" in check_text

    smoke_text = (REPO_ROOT / ".github" / "workflows" / "lean-smoke.yml").read_text(
        encoding="utf-8"
    )
    assert "contents: read" in smoke_text
    assert "runs-on: ubuntu-latest" in smoke_text
    assert "self-hosted" not in smoke_text
    assert "paths:" in smoke_text
    assert "src/erdos_verifier/**" in smoke_text
    assert "lean/**" in smoke_text
    assert "**/*.lean" in smoke_text
    assert "tests/test_lean_dual_kernel_smoke.py" in smoke_text
    assert "actions/checkout@" in smoke_text


def test_make_check_fails_closed_when_cleanup_fails_or_container_persists(bench: Bench) -> None:
    ps_err = bench.make("check", env={"STAND_IN_DOCKER_PS": "error"})
    assert ps_err.returncode != 0
    assert "ALL CHECKS PASSED" not in ps_err.stdout

    sticky = bench.make("check", env={"STAND_IN_DOCKER_PS": "sticky"})
    assert sticky.returncode != 0
    assert "CHECK_CLEANUP_FAILED" in sticky.stderr
    assert "ALL CHECKS PASSED" not in sticky.stdout

    rm_fail = bench.make(
        "check", env={"STAND_IN_DOCKER_PS": "sticky", "STAND_IN_DOCKER_RM_FAIL": "1"}
    )
    assert rm_fail.returncode != 0
    assert "ALL CHECKS PASSED" not in rm_fail.stdout


def test_make_check_fails_closed_when_image_missing_or_step_fails(bench: Bench) -> None:
    missing = bench.make("check", env={"STAND_IN_MISSING_IMAGE": "1"})
    assert missing.returncode == 2
    assert "ERDOS_IMAGE_UNAVAILABLE" in missing.stderr
    assert "ALL CHECKS PASSED" not in missing.stdout
    assert not any(c[:2] == ["docker", "run"] for c in bench.calls())

    for fail_token in ("scripts/check_hygiene.py", "run"):
        bench.calls_path.unlink(missing_ok=True)
        failed = bench.make("check", env={"STAND_IN_FAILS": fail_token})
        assert failed.returncode == 2
        assert "ALL CHECKS PASSED" not in failed.stdout


@pytest.mark.parametrize("target", ["check", "check-local", "publish", "worktree-publish"])
@pytest.mark.parametrize(
    ("typed", "inherited"),
    [
        (("-i",), {}),
        (("-j8", "-k", "--ignore-errors"), {}),
        (("-t",), {}),
        (("-n",), {}),
        ((), {"MAKEFLAGS": "i"}),
        ((), {"MAKEFLAGS": "-j8 -i"}),
        ((), {"MAKEFLAGS": "t"}),
        ((), {"MAKEFLAGS": "n"}),
        ((), {"GNUMAKEFLAGS": "-i"}),
    ],
)
def test_flags_that_end_green_without_a_verdict_are_refused(
    bench: Bench, target: str, typed: tuple[str, ...], inherited: dict[str, str]
) -> None:
    refused = bench.make(*typed, target, env=inherited)
    assert refused.returncode == 2
    assert "MAKE_FLAGS_REFUSED" in refused.stderr
    assert "ALL CHECKS PASSED" not in refused.stdout
    assert bench.calls() == []


def test_other_flags_leave_check_as_it_is(bench: Bench) -> None:
    done = bench.make("-k", "-j8", "--output-sync=target", "check", env={})
    assert done.returncode == 0, done.stderr
    assert any(c[:2] == ["docker", "run"] for c in bench.calls())


def test_the_other_workloads_keep_the_host_they_are_given(bench: Bench) -> None:
    for typed, host in (((), "local"), (("HOST=worker-b",), "worker-b")):
        done = bench.make("check-lean-shared", *typed, env={})
        assert done.returncode == 0, done.stderr
        assert _option(bench.calls()[-1], "--host") == host


def test_make_hooks_configures_githooks_path(bench: Bench) -> None:
    done = bench.make("hooks", env={})
    assert done.returncode == 0, done.stderr
    assert bench.git("config", "--get", "core.hooksPath") == ".githooks"


def test_repository_text_guard_renders_agents_md_standalone(tmp_path: Path) -> None:
    (tmp_path / "CLAUDE.md").write_text("# Demo\n\nRule one.\n", encoding="utf-8")
    render_agent_instructions(tmp_path)
    assert check_agent_instructions(tmp_path) == []
    agents = (tmp_path / "AGENTS.md").read_text(encoding="utf-8")
    assert "Rule one." in agents
    (tmp_path / "CLAUDE.md").write_text("# Demo\n\nRule two.\n", encoding="utf-8")
    assert check_agent_instructions(tmp_path) == [
        "agent-instructions-differ:AGENTS.md!=CLAUDE.md: make instructions"
    ]
    render_agent_instructions(tmp_path)
    assert check_agent_instructions(tmp_path) == []


def test_no_internal_check_or_publish_references_remain() -> None:
    forbidden = (
        "MAKETOOLS_RESOLVE",
        "fleet-grant",
        "check-fleet",
        "hub-pushed-fleet-check",
        "push-staging",
        "run_check_shards",
        "check_suite_parts",
        "check_shard_policy",
        "measure_check_costs",
        "record_check_costs",
    )
    targets = [
        REPO_ROOT / "Makefile",
        REPO_ROOT / ".githooks" / "pre-push",
        REPO_ROOT / ".github" / "workflows" / "check.yml",
        REPO_ROOT / ".github" / "workflows" / "lean-smoke.yml",
        *sorted((REPO_ROOT / "scripts").glob("*.py")),
    ]
    for path in targets:
        text = path.read_text(encoding="utf-8")
        for token in forbidden:
            assert token not in text, f"Forbidden internal check/publish token {token!r} in {path}"


GH_PRE_PUSH_STUB = """#!{python}
import json, sys
from pathlib import Path

mode = Path({mode_file!r}).read_text(encoding="utf-8").strip()
args = sys.argv[1:]
with Path({calls_log!r}).open("a", encoding="utf-8") as handle:
    handle.write(json.dumps(args) + "\\n")

if args[:2] == ["run", "list"]:
    sha = args[args.index("--commit") + 1] if "--commit" in args else ""
    if mode == "gh-error":
        sys.stderr.write("HTTP 500\\n")
        raise SystemExit(1)
    if mode == "bad-json":
        print("not-json{{")
        raise SystemExit(0)
    if mode == "non-list":
        print('{{"status": "completed"}}')
        raise SystemExit(0)
    if mode == "red":
        print(
            json.dumps(
                [
                    {{
                        "workflowName": "Check",
                        "headSha": sha,
                        "status": "completed",
                        "conclusion": "failure",
                    }}
                ]
            )
        )
        raise SystemExit(0)
    if mode == "in-progress":
        print(
            json.dumps(
                [
                    {{
                        "workflowName": "Check",
                        "headSha": sha,
                        "status": "in_progress",
                        "conclusion": None,
                    }}
                ]
            )
        )
        raise SystemExit(0)
    if mode == "wrong-sha":
        print(
            json.dumps(
                [
                    {{
                        "workflowName": "Check",
                        "headSha": "f" * 40,
                        "status": "completed",
                        "conclusion": "success",
                    }}
                ]
            )
        )
        raise SystemExit(0)
    if mode == "wrong-workflow":
        print(
            json.dumps(
                [
                    {{
                        "workflowName": "Other",
                        "headSha": sha,
                        "status": "completed",
                        "conclusion": "success",
                    }}
                ]
            )
        )
        raise SystemExit(0)
    if mode == "lean-red":
        print(
            json.dumps(
                [
                    {{
                        "workflowName": "Check",
                        "headSha": sha,
                        "status": "completed",
                        "conclusion": "success",
                    }},
                    {{
                        "workflowName": "Lean Smoke",
                        "headSha": sha,
                        "status": "completed",
                        "conclusion": "failure",
                    }},
                ]
            )
        )
        raise SystemExit(0)
    if mode == "pass-watch":
        if "--jq" in args:
            print("555111")
        else:
            print(
                json.dumps(
                    [
                        {{
                            "workflowName": "Check",
                            "headSha": sha,
                            "status": "completed",
                            "conclusion": "success",
                        }}
                    ]
                )
            )
        raise SystemExit(0)
    if mode == "fail-watch":
        if "--jq" in args:
            print("555111")
        else:
            print(
                json.dumps(
                    [
                        {{
                            "workflowName": "Check",
                            "headSha": sha,
                            "status": "completed",
                            "conclusion": "failure",
                        }}
                    ]
                )
            )
        raise SystemExit(0)
    print(
        json.dumps(
            [
                {{
                    "workflowName": "Check",
                    "headSha": sha,
                    "status": "completed",
                    "conclusion": "success",
                }}
            ]
        )
    )
    raise SystemExit(0)

if args[:2] == ["run", "watch"]:
    raise SystemExit(0 if mode == "pass-watch" else 1)

raise SystemExit(2)
"""


class PrePushBench:
    """Real git repository, bare scratch remote, and detached worktree."""

    def __init__(self, root: Path) -> None:
        self.root = root
        self.remote = root / "remote.git"
        self.repo = root / "corvis-math"
        self.worktree = root / "corvis-math-wt"
        self.bin = root / "bin"
        self.bin.mkdir()
        self.calls_path = root / "gh_calls.jsonl"
        self.mode_file = root / "gh_mode.txt"
        self.mode_file.write_text("red\n", encoding="utf-8")

        gh_path = self.bin / "gh"
        gh_path.write_text(
            GH_PRE_PUSH_STUB.format(
                python=sys.executable,
                mode_file=str(self.mode_file),
                calls_log=str(self.calls_path),
            ),
            encoding="utf-8",
        )
        gh_path.chmod(0o755)

        self._git(root, "init", "--quiet", "--bare", "-b", "main", str(self.remote))
        self.repo.mkdir()
        self._git(self.repo, "init", "--quiet", "-b", "main")
        self._git(self.repo, "remote", "add", "origin", str(self.remote))
        (self.repo / ".githooks").mkdir()
        hook_dst = self.repo / ".githooks" / "pre-push"
        shutil.copyfile(REPO_ROOT / ".githooks" / "pre-push", hook_dst)
        hook_dst.chmod(0o755)
        (self.repo / "scripts").mkdir()
        for name in ("Makefile", "scripts/run_in_container.py"):
            shutil.copyfile(REPO_ROOT / name, self.repo / name)
        self._git(self.repo, "add", ".")
        self._git(self.repo, "commit", "--quiet", "-m", "initial commit")
        self._git(self.repo, "push", "--quiet", "origin", "main")
        self._git(self.repo, "config", "core.hooksPath", ".githooks")
        self._git(
            self.repo, "worktree", "add", "--quiet", "--detach", str(self.worktree), "main"
        )

    def _git(self, cwd: Path, *args: str) -> str:
        identity = ("-c", "user.name=bench", "-c", "user.email=bench@example.invalid")
        proc = subprocess.run(
            ["git", *identity, *args],
            cwd=cwd,
            capture_output=True,
            text=True,
            check=True,
        )
        return proc.stdout.strip()

    def commit_change(self, tree: Path, name: str, content: str) -> str:
        (tree / name).write_text(content, encoding="utf-8")
        self._git(tree, "add", name)
        self._git(tree, "commit", "--quiet", "-m", f"update {name}")
        return self._git(tree, "rev-parse", "HEAD")

    def remote_tip(self, ref: str = "refs/heads/main") -> str:
        return self._git(self.remote, "rev-parse", ref)

    def remote_has_ref(self, ref: str) -> bool:
        return (
            subprocess.run(
                ["git", "show-ref", "--verify", ref],
                cwd=self.remote,
                capture_output=True,
                check=False,
            ).returncode
            == 0
        )

    def push(
        self, tree: Path, refspec: str, *, include_gh: bool = True
    ) -> subprocess.CompletedProcess[str]:
        env = dict(os.environ)
        if include_gh:
            env["PATH"] = f"{self.bin}{os.pathsep}{env['PATH']}"
        else:
            no_gh_bin = self.root / "no_gh_bin"
            no_gh_bin.mkdir(exist_ok=True)
            for tool in ("git", "python3", "sh", "bash", "env"):
                found = shutil.which(tool)
                if found:
                    link = no_gh_bin / tool
                    if not link.exists():
                        link.symlink_to(found)
            env["PATH"] = str(no_gh_bin)
        return subprocess.run(
            ["git", "push", "origin", refspec],
            cwd=tree,
            capture_output=True,
            text=True,
            check=False,
            env=env,
        )


@pytest.mark.parametrize("tree_kind", ["main", "detached"])
@pytest.mark.parametrize(
    "bad_mode",
    [
        "red",
        "in-progress",
        "wrong-sha",
        "wrong-workflow",
        "lean-red",
        "gh-error",
        "bad-json",
        "non-list",
    ],
)
def test_pre_push_hook_refuses_unverified_main_and_allows_exact_green_sha(
    tmp_path: Path, tree_kind: str, bad_mode: str
) -> None:
    bench = PrePushBench(tmp_path)
    tree = bench.repo if tree_kind == "main" else bench.worktree
    base = bench.remote_tip()
    tip = bench.commit_change(tree, f"{tree_kind}_{bad_mode}.txt", "changed\n")

    bench.mode_file.write_text(f"{bad_mode}\n", encoding="utf-8")
    refused = bench.push(tree, "HEAD:refs/heads/main")
    assert refused.returncode != 0
    assert "CORVIS_MATH_PRE_PUSH_REFUSED" in refused.stderr
    assert bench.remote_tip() == base

    bench.mode_file.write_text("pass\n", encoding="utf-8")
    allowed = bench.push(tree, "HEAD:refs/heads/main")
    assert allowed.returncode == 0, allowed.stderr
    assert bench.remote_tip() == tip


def test_pre_push_hook_enforces_ci_check_binding_and_forbids_foreign_branches(
    tmp_path: Path,
) -> None:
    bench = PrePushBench(tmp_path)
    tip = bench.commit_change(bench.worktree, "branch.txt", "branch\n")

    foreign = bench.push(bench.worktree, "HEAD:refs/heads/feature-x")
    assert foreign.returncode != 0
    assert "CORVIS_MATH_PRE_PUSH_REFUSED" in foreign.stderr
    assert not bench.remote_has_ref("refs/heads/feature-x")

    wrong_ci_ref = f"refs/heads/ci-check/{'0' * 40}"
    wrong_ci = bench.push(bench.worktree, f"HEAD:{wrong_ci_ref}")
    assert wrong_ci.returncode != 0
    assert "CORVIS_MATH_PRE_PUSH_REFUSED" in wrong_ci.stderr
    assert not bench.remote_has_ref(wrong_ci_ref)

    bad_ci_name = bench.push(bench.worktree, "HEAD:refs/heads/ci-check/not-a-sha")
    assert bad_ci_name.returncode != 0
    assert "CORVIS_MATH_PRE_PUSH_REFUSED" in bad_ci_name.stderr

    exact_ci_ref = f"refs/heads/ci-check/{tip}"
    staged = bench.push(bench.worktree, f"HEAD:{exact_ci_ref}")
    assert staged.returncode == 0, staged.stderr
    assert bench.remote_tip(exact_ci_ref) == tip

    pr_ref = "refs/heads/pr/example"
    pr_pushed = bench.push(bench.worktree, f"HEAD:{pr_ref}")
    assert pr_pushed.returncode == 0, pr_pushed.stderr
    assert bench.remote_tip(pr_ref) == tip

    pr_deleted = bench.push(bench.worktree, f":{pr_ref}")
    assert pr_deleted.returncode == 0, pr_deleted.stderr
    assert not bench.remote_has_ref(pr_ref)

    deleted = bench.push(bench.worktree, f":{exact_ci_ref}")
    assert deleted.returncode == 0, deleted.stderr
    assert not bench.remote_has_ref(exact_ci_ref)

    delete_main = bench.push(bench.worktree, ":refs/heads/main")
    assert delete_main.returncode != 0
    assert "CORVIS_MATH_PRE_PUSH_REFUSED" in delete_main.stderr


def test_pre_push_hook_fails_closed_when_gh_missing(tmp_path: Path) -> None:
    bench = PrePushBench(tmp_path)
    base = bench.remote_tip()
    bench.commit_change(bench.worktree, "no_gh.txt", "changed\n")
    refused = bench.push(bench.worktree, "HEAD:refs/heads/main", include_gh=False)
    assert refused.returncode != 0
    assert "CORVIS_MATH_PRE_PUSH_REFUSED" in refused.stderr
    assert bench.remote_tip() == base


def test_make_publish_pushes_on_green_stops_on_red_and_always_deletes_ci_check_ref(
    tmp_path: Path,
) -> None:
    bench = PrePushBench(tmp_path)
    base = bench.remote_tip()
    tip = bench.commit_change(bench.worktree, "pub.txt", "changed\n")
    ci_ref = f"refs/heads/ci-check/{tip}"
    env = {
        **os.environ,
        "PATH": f"{bench.bin}{os.pathsep}{os.environ['PATH']}",
    }

    # Uncommitted file refuses publish immediately.
    (bench.worktree / "dirty.txt").write_text("dirty\n", encoding="utf-8")
    dirty = subprocess.run(
        ["make", "--no-print-directory", "-C", str(bench.worktree), "publish"],
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )
    assert dirty.returncode == 2
    assert "PUBLISH_UNCOMMITTED" in dirty.stderr
    (bench.worktree / "dirty.txt").unlink()

    # Red check stops publish to main AND deletes ci-check/<sha>.
    bench.mode_file.write_text("fail-watch\n", encoding="utf-8")
    red = subprocess.run(
        ["make", "--no-print-directory", "-C", str(bench.worktree), "publish"],
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )
    assert red.returncode != 0
    assert bench.remote_tip() == base
    assert not bench.remote_has_ref(ci_ref)

    # Green check pushes to main AND deletes ci-check/<sha>.
    bench.mode_file.write_text("pass-watch\n", encoding="utf-8")
    green = subprocess.run(
        ["make", "--no-print-directory", "-C", str(bench.worktree), "publish"],
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )
    assert green.returncode == 0, green.stderr
    assert bench.remote_tip() == tip
    assert not bench.remote_has_ref(ci_ref)
