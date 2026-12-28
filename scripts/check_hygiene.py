from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
MAX_TRACKED_FILE_BYTES = 2 * 1024 * 1024
RULES_FILE = "CLAUDE.md"
INSTRUCTIONS_FILE = "AGENTS.md"
BLOCK_OPEN = "<!-- enforced:repo-claude-rules -->"
BLOCK_CLOSE = "<!-- /enforced:repo-claude-rules -->"
BLOCK_NOTICE = (
    "_Rendered from `CLAUDE.md` by `make instructions`; `make check` fails on any edit made here, "
    "so change the code and render again._"
)
_GRAPH_TOOL_ALLOWED_PLACES = frozenset({"fleet", "hpc3"})
_PRIVATE_KEY_RE = re.compile(
    r"(?i)(?:^|_)(?:host|hostname|node|slurm|job|account|user|cwd|path|dir)(?:$|_)"
)
_PRIVATE_TEXT_RE = re.compile(
    r"(?i)(/(?:home|users|pub|srv|root|tmp|opt|var)/|\bslurm\b|\bjob_id\b|\bsbatch\b|\baccount\b|@[A-Za-z0-9.-]+)"
)


def check_tracked_artifacts(
    root: Path,
    *,
    max_bytes: int = MAX_TRACKED_FILE_BYTES,
    require_git: bool = True,
) -> list[str]:
    if not (root / ".git").exists():
        return ["git-missing:.git directory not found"] if require_git else []
    ls = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z"],
        capture_output=True,
        check=False,
    )
    if ls.returncode != 0:
        err = ls.stderr.decode("utf-8", errors="replace").strip()
        return [f"git-ls-files-error:{ls.returncode}:{err}"]
    violations: list[str] = []
    for raw_entry in ls.stdout.split(b"\x00"):
        if not raw_entry:
            continue
        rel_str = raw_entry.decode("utf-8", errors="replace")
        if rel_str.endswith("_TargetExport.ndjson"):
            violations.append(f"tracked-export-ndjson:{rel_str}")
        target = root / rel_str
        if not target.is_file():
            continue
        size = target.stat().st_size
        if size > max_bytes:
            violations.append(f"tracked-oversize:{rel_str}:{size}>{max_bytes}")
    return violations


def _agent_block_body(text: str) -> str | None:
    lines = text.split("\n")
    if lines.count(BLOCK_OPEN) != 1 or lines.count(BLOCK_CLOSE) != 1:
        return None
    block = lines[lines.index(BLOCK_OPEN) + 1 : lines.index(BLOCK_CLOSE)]
    return "\n".join(block[2:]) if block[1:2] == [""] else None


def render_agent_instructions(root: Path) -> None:
    rules_path = root / RULES_FILE
    instructions_path = root / INSTRUCTIONS_FILE
    if not rules_path.is_file():
        raise FileNotFoundError(f"Missing {rules_path}")
    rules_text = rules_path.read_text(encoding="utf-8").rstrip("\n")
    rendered_block = f"{BLOCK_OPEN}\n{BLOCK_NOTICE}\n\n{rules_text}\n{BLOCK_CLOSE}"
    if instructions_path.is_file():
        existing = instructions_path.read_text(encoding="utf-8")
        lines = existing.split("\n")
        if lines.count(BLOCK_OPEN) == 1 and lines.count(BLOCK_CLOSE) == 1:
            start = lines.index(BLOCK_OPEN)
            end = lines.index(BLOCK_CLOSE)
            updated = "\n".join([*lines[:start], rendered_block, *lines[end + 1 :]])
            if not updated.endswith("\n"):
                updated += "\n"
            instructions_path.write_text(updated, encoding="utf-8")
            return
    header = (
        "# AGENTS.md\n\n"
        "These are the rules of CLAUDE.md, for every harness. "
        "Edit CLAUDE.md, then run `make instructions`.\n\n"
    )
    instructions_path.write_text(f"{header}{rendered_block}\n", encoding="utf-8")


def check_agent_instructions(root: Path) -> list[str]:
    texts: dict[str, str] = {}
    for name in (RULES_FILE, INSTRUCTIONS_FILE):
        path = root / name
        if not path.is_file():
            return [f"agent-instructions-missing:{name}"]
        texts[name] = path.read_text(encoding="utf-8")
    body = _agent_block_body(texts[INSTRUCTIONS_FILE])
    if body is None:
        return [f"agent-instructions-block-malformed:{INSTRUCTIONS_FILE}"]
    if body.rstrip("\n") != texts[RULES_FILE].rstrip("\n"):
        return [f"agent-instructions-differ:{INSTRUCTIONS_FILE}!={RULES_FILE}: make instructions"]
    return []


def _scan_private_keys(obj: object, rel: str, violations: list[str]) -> None:
    if isinstance(obj, dict):
        for key, value in obj.items():
            if isinstance(key, str) and _PRIVATE_KEY_RE.search(key):
                violations.append(f"graph-tool-receipt-private-key:{rel}:{key}")
            _scan_private_keys(value, rel, violations)
    elif isinstance(obj, list):
        for item in obj:
            _scan_private_keys(item, rel, violations)


def check_graph_tool_receipts(root: Path) -> list[str]:
    receipts_dir = root / "receipts" / "graph_tools"
    if not receipts_dir.is_dir():
        return []
    violations: list[str] = []
    for path in sorted(receipts_dir.glob("*.json")):
        rel = path.relative_to(root).as_posix()
        raw = path.read_text(encoding="utf-8")
        if _PRIVATE_TEXT_RE.search(raw):
            violations.append(f"graph-tool-receipt-private-text:{rel}")
        try:
            data = json.loads(raw)
        except json.JSONDecodeError as exc:
            violations.append(f"graph-tool-receipt-invalid-json:{rel}:{exc.msg}")
            continue
        if not isinstance(data, dict):
            violations.append(f"graph-tool-receipt-not-object:{rel}")
            continue
        if data.get("place") not in _GRAPH_TOOL_ALLOWED_PLACES:
            violations.append(f"graph-tool-receipt-bad-place:{rel}")
        _scan_private_keys(data, rel, violations)
    return violations


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Fail-closed repository hygiene gate.")
    parser.add_argument(
        "--allow-missing-git",
        action="store_true",
        help="Allow missing .git metadata only for exported trees.",
    )
    parser.add_argument(
        "--render-agents",
        action="store_true",
        help="Render CLAUDE.md into the enforced block of AGENTS.md and exit.",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=REPO_ROOT,
        help="Repository root directory (defaults to corvis-math checkout).",
    )
    args = parser.parse_args(argv if argv is not None else [])
    root: Path = args.repo_root
    if args.render_agents:
        render_agent_instructions(root)
        return 0
    has_git = (root / ".git").exists()
    violations = (
        check_tracked_artifacts(root, require_git=not args.allow_missing_git)
        + check_agent_instructions(root)
        + check_graph_tool_receipts(root)
    )
    if violations:
        lines = "\n".join(f"  - {v}" for v in violations)
        sys.stderr.write(f"HYGIENE_CHECK_FAILED:\n{lines}\n")
        return 1
    if not has_git and args.allow_missing_git:
        sys.stdout.write("HYGIENE_CHECK_OK (tree-only; no .git metadata)\n")
    else:
        sys.stdout.write("HYGIENE_CHECK_OK\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
