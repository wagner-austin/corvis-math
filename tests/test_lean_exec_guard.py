"""Short proof-trust test blocking direct `lean`/`lake`/`lean-repl` execution outside owners."""

from __future__ import annotations

import ast
import re
from pathlib import Path
from typing import Final

REPO_ROOT: Final[Path] = Path(__file__).resolve().parent.parent

ALLOWED_DIRECT_LEAN_EXEC_FILES: Final[frozenset[str]] = frozenset(
    {
        "src/erdos_verifier/lean_owned_templates.py",
        "src/erdos_verifier/lean_gate_cache.py",
        "scripts/verify_shared_lean.py",
        "scripts/graph_tools_lrat.py",
        "scripts/graph_tools_leansms.py",
        "scripts/graph_tools_flag.py",
    }
)

ALLOWED_PROSE_OR_KEY_CONSTANTS: Final[dict[str, frozenset[str]]] = {
    "src/erdos_verifier/ndjson_parse.py": frozenset({"lean"}),
    "src/erdos_verifier/runner.py": frozenset({"lean"}),
    "src/math_engine/campaign_outcome_evidence.py": frozenset(
        {"lean verification receipt recording forbidden_constants_checked"}
    ),
    "src/math_engine/cli.py": frozenset({"lean"}),
    "src/math_engine/cli_phase5.py": frozenset({"lean"}),
    "src/math_engine/cli_phase5b.py": frozenset({"lean"}),
    "src/math_engine/encoders/env_closure.py": frozenset({"lean"}),
    "src/math_engine/encoders/formal_conjectures_lock.py": frozenset({"lean"}),
    "src/math_engine/model_whole_proof_parse.py": frozenset(
        {"lean", "; expected 'lean' or 'lean4'"}
    ),
    "src/math_engine/solvers/lean_diagnostics.py": frozenset(
        {
            "lean --json exited ",
            "Unexpected non-object lean --json entry on line ",
            "Missing required severity/data fields in lean --json entry on line ",
            "Malformed/truncated lean --json output on line ",
        }
    ),
    "src/math_engine/solvers/lean_repair.py": frozenset({"lean"}),
    "src/math_engine/solvers/sat_lrat_lean.py": frozenset({"lean"}),
    "src/math_engine/solvers/sat_lrat_models.py": frozenset({"lean"}),
    "src/math_engine/solvers/sat_lrat_parse.py": frozenset({"lean"}),
    "scripts/host_campaign.py": frozenset(
        {
            "PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=src python3 -m math_engine "
            "lean benchmark-retrieval --manifest /workspace/"
        }
    ),
    "scripts/host_lean_driver.py": frozenset(
        {
            "set -euo pipefail; mkdir -p /tmp/s; cp -r /stmt_in/. /tmp/s/; "
            'LP="/tmp/s:/opt/erdos-lean/.lake/build/lib/lean"; '
            "for p in /opt/erdos-lean/.lake/packages/*/.lake/build/lib/lean; do "
            '[ -d "$p" ] && LP="$LP:$p"; done; '
            'export LEAN_PATH="$LP" PYTHONPATH="/tmp/s/_driver"; '
        }
    ),
    "scripts/host_prepare.py": frozenset({"lean"}),
    "scripts/host_stmt_ref.py": frozenset(
        {
            "lean",
            "*/.lake/build/lib/lean",
            'set -euo pipefail; LP="/opt/erdos-lean/.lake/build/lib/lean"; '
            'for p in /opt/erdos-lean/.lake/packages/*/.lake/build/lib/lean; do '
            '[ -d "$p" ] && LP="$LP:$p"; done; '
            'LEAN_PATH="$LP" lean4export Init -- ',
        }
    ),
}

OWNED_TEMPLATES_PATH: Final[str] = "src/erdos_verifier/lean_owned_templates.py"
FORBIDDEN_OWNED_TEMPLATE_PARAMS: Final[frozenset[str]] = frozenset(
    {"source", "lean_source", "lean_text", "proof_source", "raw_source"}
)
_FORBIDDEN_PROGRAMS: Final[frozenset[str]] = frozenset({"lean", "lake", "lean-repl"})
_TOKEN_SPLIT_RE: Final[re.Pattern[str]] = re.compile(r"(?<!`)`(?!`)|[\s;\"'|&()<>]+")


def _docstring_node_ids(tree: ast.AST) -> set[int]:
    ids: set[int] = set()
    for node in ast.walk(tree):
        if (
            isinstance(node, ast.Module | ast.ClassDef | ast.FunctionDef | ast.AsyncFunctionDef)
            and node.body
            and isinstance(node.body[0], ast.Expr)
            and isinstance(node.body[0].value, ast.Constant)
            and isinstance(node.body[0].value.value, str)
        ):
            ids.add(id(node.body[0].value))
    return ids


def _program_name_in_constant(value: str) -> str | None:
    for token in _TOKEN_SPLIT_RE.split(value):
        if not token:
            continue
        base = token.rsplit("/", 1)[-1].rsplit("\\", 1)[-1]
        if base in _FORBIDDEN_PROGRAMS:
            return base
    return None


def _check_owned_templates_params(tree: ast.AST) -> list[str]:
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef | ast.AsyncFunctionDef):
            all_args = [*node.args.posonlyargs, *node.args.args, *node.args.kwonlyargs]
            for arg in all_args:
                if arg.arg in FORBIDDEN_OWNED_TEMPLATE_PARAMS:
                    violations.append(f"owned-template-source-param:{node.name}:{arg.arg}")
    return violations


def _scan_direct_lean_sites(root: Path) -> list[str]:
    violations: list[str] = []
    for folder in ("src", "scripts"):
        base = root / folder
        if not base.is_dir():
            continue
        for py_path in sorted(base.rglob("*.py")):
            rel = py_path.relative_to(root).as_posix()
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=rel)
            if rel == OWNED_TEMPLATES_PATH:
                violations.extend(_check_owned_templates_params(tree))
            if rel in ALLOWED_DIRECT_LEAN_EXEC_FILES:
                continue
            doc_ids = _docstring_node_ids(tree)
            allowed_vals = ALLOWED_PROSE_OR_KEY_CONSTANTS.get(rel, frozenset())
            for node in ast.walk(tree):
                if (
                    isinstance(node, ast.Constant)
                    and isinstance(node.value, str)
                    and id(node) not in doc_ids
                    and node.value not in allowed_vals
                ):
                    prog = _program_name_in_constant(node.value)
                    if prog is not None:
                        violations.append(
                            f"direct-lean-exec:{rel}:{node.lineno}:{prog}:{node.value!r}"
                        )
    return violations


def test_direct_lean_execution_sites_restricted_to_owners(tmp_path: Path) -> None:
    assert _scan_direct_lean_sites(REPO_ROOT) == []

    bad_dir = tmp_path / "src" / "math_engine"
    bad_dir.mkdir(parents=True)
    (bad_dir / "rogue.py").write_text(
        'import subprocess\nsubprocess.run(["lean", "Proof.lean"], check=False)\n',
        encoding="utf-8",
    )
    hits = _scan_direct_lean_sites(tmp_path)
    assert len(hits) == 1 and "rogue.py" in hits[0]
