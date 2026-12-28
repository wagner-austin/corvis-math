from __future__ import annotations

import json
from pathlib import Path

import pytest
from pydantic import ValidationError

from math_engine.graph_tools_receipt import (
    GraphToolReceipt,
    ToolStep,
    parse_print_axioms,
    result_kind_of,
)
from scripts import check_hygiene

REPO_ROOT = Path(__file__).resolve().parent.parent
COMMIT_40 = "6b1b7ded2d3c36a3f04a07611fb59752097e384e"
TREE_40 = "8e42cb47110924a831f7ea1821328269249ed6ed"
DIGEST = "sha256:" + "a" * 64


def _valid_receipt_dict() -> dict[str, object]:
    return {
        "tool": "lrat_catcher",
        "place": "fleet",
        "upstream_commit": COMMIT_40,
        "upstream_tree": TREE_40,
        "spdx_license": "MIT",
        "lean_version": "leanprover/lean4:v4.37.0",
        "image_digest": DIGEST,
        "image_size_bytes": 23000000000,
        "wall_ms": 7300.0,
        "peak_memory_mb": 1600.0,
        "steps": [
            {
                "name": "murty_simon_n5_rup",
                "exit_code": 0,
                "wall_ms": 7300.0,
                "peak_memory_mb": 1600.0,
                "axioms": ["propext", "Classical.choice", "Quot.sound"],
                "expected": "accepted",
                "result_kind": "kernel proof",
            },
            {
                "name": "murty_simon_n5_damaged",
                "exit_code": 1,
                "wall_ms": 900.0,
                "peak_memory_mb": 400.0,
                "axioms": None,
                "expected": "refused",
                "result_kind": "search result",
            },
        ],
    }


def test_only_standard_axioms_make_a_proof() -> None:
    std = ("propext", "Classical.choice", "Quot.sound")
    assert result_kind_of(exit_code=0, axioms=std) == "kernel proof"
    assert result_kind_of(exit_code=0, axioms=()) == "kernel proof"
    assert result_kind_of(exit_code=0, axioms=(*std, "Lean.ofReduceBool")) == "search result"
    assert result_kind_of(exit_code=0, axioms=None) == "search result"
    assert result_kind_of(exit_code=1, axioms=std) == "search result"


def test_kind_cannot_be_claimed() -> None:
    with pytest.raises(ValidationError, match="result_kind"):
        ToolStep(
            name="murty_simon_n5_native",
            exit_code=0,
            wall_ms=100.0,
            peak_memory_mb=128.0,
            axioms=("propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool"),
            expected="accepted",
            result_kind="kernel proof",
        )
    with pytest.raises(ValidationError, match="Invalid Lean axiom"):
        ToolStep(
            name="bad_axiom_chars",
            exit_code=0,
            wall_ms=10.0,
            peak_memory_mb=10.0,
            axioms=("bad axiom!",),
            expected="accepted",
            result_kind="search result",
        )
    with pytest.raises(ValidationError, match="accepted step"):
        ToolStep(
            name="failed_accepted",
            exit_code=1,
            wall_ms=10.0,
            peak_memory_mb=10.0,
            axioms=None,
            expected="accepted",
            result_kind="search result",
        )


def test_damaged_must_be_refused() -> None:
    with pytest.raises(ValidationError, match="refused step"):
        ToolStep(
            name="murty_simon_n5_damaged",
            exit_code=0,
            wall_ms=100.0,
            peak_memory_mb=128.0,
            axioms=(),
            expected="refused",
            result_kind="kernel proof",
        )


def test_parse_print_axioms() -> None:
    out1 = "'murty_simon_n5' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    assert parse_print_axioms(out1, "murty_simon_n5") == (
        "propext",
        "Classical.choice",
        "Quot.sound",
    )
    out2 = "'empty_thm' does not depend on any axioms\n"
    assert parse_print_axioms(out2, "empty_thm") == ()
    out3 = "'blank_list' depends on axioms: []\n"
    assert parse_print_axioms(out3, "blank_list") == ()
    assert parse_print_axioms("no axiom line here", "missing") is None


def test_hygiene_refuses_private_graph_tool_receipt(tmp_path: Path) -> None:
    (tmp_path / "CLAUDE.md").write_text("# Rules\n", encoding="utf-8")
    check_hygiene.render_agent_instructions(tmp_path)
    rdir = tmp_path / "receipts" / "graph_tools"
    rdir.mkdir(parents=True)
    good = rdir / "lrat_catcher-fleet.json"
    good.write_text(json.dumps(_valid_receipt_dict(), indent=2) + "\n", encoding="utf-8")
    assert check_hygiene.main(["--allow-missing-git", "--repo-root", str(tmp_path)]) == 0

    planted_cases: list[dict[str, object]] = []
    for extra in (
        {"host": "worker-node-1"},
        {"slurm_job_id": "60946449"},
        {"account": "user_acct"},
        {"log_path": "/home/alice/run.log"},
    ):
        case = dict(_valid_receipt_dict())
        case.update(extra)
        planted_cases.append(case)
    bad_place = dict(_valid_receipt_dict())
    bad_place["place"] = "local-box"
    planted_cases.append(bad_place)
    bad_lean = dict(_valid_receipt_dict())
    bad_lean["lean_version"] = "/opt/elan/lean"
    planted_cases.append(bad_lean)

    for case in planted_cases:
        good.write_text(json.dumps(case, indent=2) + "\n", encoding="utf-8")
        assert check_hygiene.main(["--allow-missing-git", "--repo-root", str(tmp_path)]) == 1


def test_forged_committed_receipt_is_refused(tmp_path: Path) -> None:
    forged = _valid_receipt_dict()
    forged["steps"] = [
        {
            "name": "murty_simon_n5_native",
            "exit_code": 0,
            "wall_ms": 100.0,
            "peak_memory_mb": 200.0,
            "axioms": ["propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool"],
            "expected": "accepted",
            "result_kind": "kernel proof",
        }
    ]
    receipt_file = tmp_path / "forged.json"
    receipt_file.write_text(json.dumps(forged, indent=2) + "\n", encoding="utf-8")
    with pytest.raises(ValidationError, match="result_kind"):
        GraphToolReceipt.model_validate_json(receipt_file.read_text(encoding="utf-8"))


def test_committed_receipts_verify() -> None:
    rdir = REPO_ROOT / "receipts" / "graph_tools"
    if not rdir.is_dir():
        return
    assert check_hygiene.check_graph_tool_receipts(REPO_ROOT) == []
    for path in sorted(rdir.glob("*.json")):
        receipt = GraphToolReceipt.model_validate_json(path.read_text(encoding="utf-8"))
        assert receipt.place in {"fleet", "hpc3"}
