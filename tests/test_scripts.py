"""Strict boundary and real-tool tests for delivered scripts/ (enforcing >=80% branch coverage)."""

from __future__ import annotations

import http.server
import json
import os
import subprocess
import threading
from pathlib import Path

import pytest

from scripts import (
    check_hygiene,
    host_catalog_fetch,
    verify_shared_lean,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_check_hygiene_fail_closed_artifacts_and_instructions(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    clean_root = tmp_path / "clean"
    clean_root.mkdir()
    assert check_hygiene.check_tracked_artifacts(clean_root, require_git=False) == []
    missing_git = check_hygiene.check_tracked_artifacts(clean_root, require_git=True)
    assert len(missing_git) == 1 and "git-missing" in missing_git[0]

    git_root = tmp_path / "repo"
    git_root.mkdir()
    env = {
        **os.environ,
        "GIT_AUTHOR_NAME": "Test",
        "GIT_AUTHOR_EMAIL": "t@example.test",
        "GIT_COMMITTER_NAME": "Test",
        "GIT_COMMITTER_EMAIL": "t@example.test",
    }
    subprocess.run(["git", "-C", str(git_root), "init", "-b", "main"], check=True, env=env)
    (git_root / "a.txt").write_text("clean\n", encoding="utf-8")
    subprocess.run(["git", "-C", str(git_root), "add", "a.txt"], check=True, env=env)
    subprocess.run(["git", "-C", str(git_root), "commit", "-m", "init"], check=True, env=env)
    assert check_hygiene.check_tracked_artifacts(git_root, max_bytes=1024) == []

    (git_root / "big_TargetExport.ndjson").write_bytes(b"x" * 2048)
    subprocess.run(
        ["git", "-C", str(git_root), "add", "big_TargetExport.ndjson"], check=True, env=env
    )
    art_hits = check_hygiene.check_tracked_artifacts(git_root, max_bytes=1024)
    assert any(h.startswith("tracked-export-ndjson:") for h in art_hits)
    assert any(h.startswith("tracked-oversize:") for h in art_hits)

    orig_git_run = subprocess.run

    def _fail_git_bytes(*_a: object, **_k: object) -> subprocess.CompletedProcess[bytes]:
        return subprocess.CompletedProcess(["git"], 128, b"", b"fatal: corrupt")

    monkeypatch.setattr(subprocess, "run", _fail_git_bytes)
    assert any(
        h.startswith("git-ls-files-error:128:")
        for h in check_hygiene.check_tracked_artifacts(git_root)
    )
    monkeypatch.setattr(subprocess, "run", orig_git_run)

    assert check_hygiene.check_agent_instructions(clean_root) == [
        "agent-instructions-missing:CLAUDE.md"
    ]
    with pytest.raises(FileNotFoundError):
        check_hygiene.render_agent_instructions(clean_root)

    (clean_root / "CLAUDE.md").write_text("# Clean\n", encoding="utf-8")
    assert check_hygiene.check_agent_instructions(clean_root) == [
        "agent-instructions-missing:AGENTS.md"
    ]
    assert check_hygiene.main(["--repo-root", str(clean_root), "--render-agents"]) == 0
    assert check_hygiene.check_agent_instructions(clean_root) == []

    (clean_root / "AGENTS.md").write_text("malformed\n", encoding="utf-8")
    assert check_hygiene.check_agent_instructions(clean_root) == [
        "agent-instructions-block-malformed:AGENTS.md"
    ]
    check_hygiene.render_agent_instructions(clean_root)
    (clean_root / "CLAUDE.md").write_text("# Changed\n", encoding="utf-8")
    assert check_hygiene.check_agent_instructions(clean_root) == [
        "agent-instructions-differ:AGENTS.md!=CLAUDE.md: make instructions"
    ]
    check_hygiene.render_agent_instructions(clean_root)
    assert check_hygiene.check_agent_instructions(clean_root) == []

    monkeypatch.setattr(check_hygiene, "REPO_ROOT", clean_root)
    assert check_hygiene.main() == 1
    capsys.readouterr()
    assert check_hygiene.main(["--allow-missing-git"]) == 0
    assert "tree-only" in capsys.readouterr().out

    wt_root = tmp_path / "wt_linked"
    wt_root.mkdir()
    (wt_root / ".git").write_text(f"gitdir: {git_root / '.git'}\n", encoding="utf-8")
    (wt_root / "CLAUDE.md").write_text("# Wt\n", encoding="utf-8")
    check_hygiene.render_agent_instructions(wt_root)
    monkeypatch.setattr(check_hygiene, "REPO_ROOT", wt_root)
    assert check_hygiene.main(["--allow-missing-git"]) == 1

    monkeypatch.setattr(check_hygiene, "REPO_ROOT", clean_root)
    monkeypatch.setattr(check_hygiene, "check_tracked_artifacts", lambda _r, **_k: [])
    assert check_hygiene.main() == 0




def test_host_catalog_fetch_local_http_and_cli(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    class _CatHandler(http.server.BaseHTTPRequestHandler):
        def do_GET(self) -> None:
            if self.path == "/tree":
                payload = json.dumps(
                    {"tree": [{"path": "FormalConjectures/Arxiv/A.lean"}]}
                ).encode("utf-8")
                self.send_response(200)
                self.end_headers()
                self.wfile.write(payload)
            elif self.path == "/palomar":
                payload = json.dumps({"schema_version": 1, "entries": [], "next": None}).encode(
                    "utf-8"
                )
                self.send_response(200)
                self.end_headers()
                self.wfile.write(payload)
            elif self.path == "/err":
                self.send_response(429)
                self.end_headers()
                self.wfile.write(b"rate limited")
            else:
                self.send_response(200)
                self.end_headers()
                self.wfile.write(b"<html>ok</html>")

        def log_message(self, format: str, *args: object) -> None:
            return None

    server = http.server.HTTPServer(("127.0.0.1", 0), _CatHandler)
    port = server.server_address[1]
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    base = f"http://127.0.0.1:{port}"
    try:
        cache = tmp_path / "cat_cache"
        ok_meta, ok_bytes = host_catalog_fetch.fetch_to_cache(
            venue_id="ok", url=f"{base}/erdos", cache_dir=cache
        )
        assert ok_meta["status_code"] == 200
        assert ok_bytes == b"<html>ok</html>"
        err_meta, _ = host_catalog_fetch.fetch_to_cache(
            venue_id="test", url=f"{base}/err", cache_dir=cache
        )
        assert err_meta["status_code"] == 429
        down_meta, _ = host_catalog_fetch.fetch_to_cache(
            venue_id="down", url="http://127.0.0.1:1/x", cache_dir=cache, timeout=1.0
        )
        assert down_meta["status_code"] == 0
    finally:
        server.shutdown()
        server.server_close()


def test_verify_shared_lean_help_and_makefile_targets(tmp_path: Path) -> None:
    """Exercise verify_shared_lean --help and Makefile prove/worktree/instructions targets."""
    with pytest.raises(SystemExit) as exc_info:
        verify_shared_lean.main(["--help"])
    assert exc_info.value.code == 0

    def _run_make(
        *args: str, env_override: dict[str, str] | None = None
    ) -> subprocess.CompletedProcess[str]:
        env = dict(os.environ)
        if env_override:
            env.update(env_override)
        return subprocess.run(
            ["make", "--no-print-directory", "-C", str(REPO_ROOT), *args],
            capture_output=True,
            text=True,
            check=False,
            env=env,
        )

    for target in ("prove", "campaign", "prescreen", "benchmark-retrieval"):
        removed = _run_make(target)
        assert removed.returncode == 2
        assert f"No rule to make target '{target}'" in removed.stderr

    # Standalone worktree-* fail closed on missing LABEL and dry-run delegates to git worktree.
    wt_no_label = _run_make("worktree-new")
    assert wt_no_label.returncode == 2
    assert "WORKTREE_LABEL_REQUIRED" in wt_no_label.stderr

    wt_rem_no_label = _run_make("worktree-remove")
    assert wt_rem_no_label.returncode == 2
    assert "WORKTREE_LABEL_REQUIRED" in wt_rem_no_label.stderr

    dry_new = _run_make("-n", "worktree-new", "LABEL=demo-wt")
    assert dry_new.returncode == 0
    assert "git worktree add --detach" in dry_new.stdout

    dry_rem = _run_make("-n", "worktree-remove", "LABEL=demo-wt")
    assert dry_rem.returncode == 0
    assert "git worktree remove" in dry_rem.stdout

    # Standalone make instructions dry-runs scripts/check_hygiene.py --render-agents.
    dry_inst = _run_make("-n", "instructions")
    assert dry_inst.returncode == 0
    assert "scripts/check_hygiene.py --render-agents" in dry_inst.stdout
    assert tmp_path.is_dir()
