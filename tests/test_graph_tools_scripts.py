from __future__ import annotations

import json
from pathlib import Path

import pytest

from math_engine.graph_tools_receipt import GraphToolReceipt
from scripts import graph_tools_lrat

COMMIT_40 = "6b1b7ded2d3c36a3f04a07611fb59752097e384e"
TREE_40 = "8e42cb47110924a831f7ea1821328269249ed6ed"
DIGEST = "sha256:" + "b" * 64


def test_damage_changes_the_file() -> None:
    lines = [f"{i} 0\n" for i in range(1, 11)]
    src = "".join(lines)
    damaged = graph_tools_lrat.damage_lrat_text(src)
    damaged_lines = damaged.splitlines(keepends=True)
    assert len(damaged_lines) == len(lines) - 3
    assert damaged_lines == lines[:3] + lines[6:]

    dag_lines = [
        "3 1 0 1 2 0\n",
        "4 -1 0 3 1 0\n",
        "5 2 0 4 2 0\n",
        "6 3 0 1 2 0\n",
        "6 d 1 0\n",
        "7 4 0 6 1 0\n",
        "8 0 5 4 3 0\n",
    ]
    dag_damaged = graph_tools_lrat.damage_lrat_text("".join(dag_lines)).splitlines(keepends=True)
    assert len(dag_damaged) == len(dag_lines) - 3
    assert "6 3 0 1 2 0\n" in dag_damaged
    assert "6 d 1 0\n" in dag_damaged
    assert "7 4 0 6 1 0\n" in dag_damaged

    with pytest.raises(ValueError, match="cannot drop"):
        graph_tools_lrat.damage_lrat_text("1 0\n2 0\n3 0\n")


def test_lrat_script_cli_and_refusals(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    ex_root = tmp_path / "examples"
    for folder, cnf_name in (
        ("murty_simon_n5", "murty_simon_extended.cnf"),
        ("turan_n7_c4_m13", "turan_extended.cnf"),
    ):
        d = ex_root / folder
        d.mkdir(parents=True)
        (d / cnf_name).write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="utf-8")
        (d / "proof_sms.lrat").write_text(
            "".join(f"{i} 0 1 2 0\n" for i in range(3, 10)),
            encoding="utf-8",
        )

    version_file = tmp_path / "version.json"
    version_file.write_text(
        json.dumps(
            {
                "tool": "lrat_catcher",
                "upstream_commit": COMMIT_40,
                "upstream_tree": TREE_40,
                "spdx_license": "MIT",
                "lean_version": "leanprover/lean4:v4.37.0",
                "size_bytes": 123456,
            }
        ),
        encoding="utf-8",
    )

    def _ok_runner(lean_file: Path, _work_dir: Path) -> graph_tools_lrat.LeanRunOutput:
        text = lean_file.read_text(encoding="utf-8")
        if "_damaged" in lean_file.name:
            return graph_tools_lrat.LeanRunOutput(
                exit_code=1,
                stdout="",
                stderr=(
                    "error: lrat_reflect +rup: step 7 of the certificate "
                    "uses the hint 4, which is not an earlier clause id"
                ),
                wall_ms=12.0,
                peak_memory_mb=64.0,
            )
        name = text.splitlines()[-1].split()[-1]
        return graph_tools_lrat.LeanRunOutput(
            exit_code=0,
            stdout=f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
            stderr="",
            wall_ms=42.0,
            peak_memory_mb=128.0,
        )

    monkeypatch.setattr(graph_tools_lrat, "run_lean_437", _ok_runner)
    out_json = tmp_path / "out.json"
    rc = graph_tools_lrat.main(
        [
            "--examples-root",
            str(ex_root),
            "--version-file",
            str(version_file),
            "--place",
            "fleet",
            "--image-digest",
            DIGEST,
            "--image-size-bytes",
            "23000000000",
            "--out",
            str(out_json),
        ]
    )
    assert rc == 0
    stdout = capsys.readouterr().out.strip()
    assert stdout.startswith("GRAPH_TOOL_RESULT ")
    receipt = GraphToolReceipt.model_validate_json(stdout.removeprefix("GRAPH_TOOL_RESULT "))
    assert len(receipt.steps) == 4
    assert [s.result_kind for s in receipt.steps] == [
        "kernel proof",
        "search result",
        "kernel proof",
        "search result",
    ]
    assert GraphToolReceipt.model_validate_json(out_json.read_text(encoding="utf-8")) == receipt

    monkeypatch.delenv("ERDOS_IMAGE_SIZE_BYTES", raising=False)
    rc_no_size = graph_tools_lrat.main(
        [
            "--from",
            str(ex_root / "murty_simon_n5"),
            "--version-file",
            str(version_file),
            "--image-digest",
            DIGEST,
        ]
    )
    assert rc_no_size == 1
    assert "image_size_bytes is required" in capsys.readouterr().err

    for bad_exit, bad_err in (
        (-9, ""),
        (1, "error: unknown module prefix 'LRATCatcher'"),
        (0, ""),
    ):
        def _bad_runner(
            lean_file: Path,
            _work_dir: Path,
            code: int = bad_exit,
            err_text: str = bad_err,
        ) -> graph_tools_lrat.LeanRunOutput:
            if "_damaged" in lean_file.name:
                return graph_tools_lrat.LeanRunOutput(
                    exit_code=code, stdout="", stderr=err_text, wall_ms=10.0, peak_memory_mb=32.0
                )
            name = lean_file.read_text(encoding="utf-8").splitlines()[-1].split()[-1]
            return graph_tools_lrat.LeanRunOutput(
                exit_code=0,
                stdout=f"'{name}' depends on axioms: [propext]\n",
                stderr="",
                wall_ms=10.0,
                peak_memory_mb=32.0,
            )

        monkeypatch.setattr(graph_tools_lrat, "run_lean_437", _bad_runner)
        rc_bad = graph_tools_lrat.main(
            [
                "--from",
                str(ex_root / "murty_simon_n5"),
                "--version-file",
                str(version_file),
                "--image-digest",
                DIGEST,
                "--image-size-bytes",
                "23000000000",
            ]
        )
        assert rc_bad == 1
        assert "not refused by lrat-catcher" in capsys.readouterr().err
