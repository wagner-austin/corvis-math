from __future__ import annotations

import json
from collections.abc import Sequence
from pathlib import Path

import pytest

from math_engine.graph_tools_receipt import GraphToolReceipt
from scripts import graph_tools_leansms as sms
from scripts.graph_tools_lrat import LeanRunOutput

DIGEST = "sha256:" + "b" * 64
AXIOMS = "propext, Classical.choice, Quot.sound, Lean.ofReduceBool"
BAD_PROOF = (
    "error: Tactic `native_decide` evaluated that the proposition\n"
    "  LRAT.checkProof lratProofParsed combinedCNF = true\nis false\n"
)
PRISTINE = "".join(f"{i} 0 1 2 0\n" for i in range(3, 10))


def test_generator_theorem_and_negative_receipt(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    root = tmp_path / "upstream"
    theorem = root / "LeanSMS/Theorems/MurtySimon5.lean"
    theorem.parent.mkdir(parents=True)
    theorem.write_text("-- upstream theorem unchanged\n")
    version_file = tmp_path / "version.json"
    metadata = {
        "tool": "leansms", "upstream_commit": "8fa708e4c8a00a8951dadc5c0f68863d057fcfab",
        "upstream_tree": "362320787de778bd273ae0973fe7f6bf3613aa80",
        "lean_version": "leanprover/lean4:v4.24.0-rc1", "spdx_license": "Apache-2.0",
    }
    version_file.write_text(json.dumps(metadata))
    monkeypatch.setattr(sms, "ROOT", root)
    monkeypatch.setattr(sms, "VERSION_FILE", version_file)
    calls: list[str] = []

    def runner(argv: Sequence[str], cwd: Path, name: str) -> LeanRunOutput:
        calls.append(name)
        certificates = cwd / "examples/murty_simon_n5"
        if name == "generate":
            assert argv == [str(root / ".lake/build/bin/murty-simon-generate"), "5"]
            assert not certificates.exists()
            certificates.mkdir(parents=True)
            for filename in ("murty_simon.cnf", "murty_simon_extended.cnf", "symmetry.json"):
                (certificates / filename).write_text("generated content\n")
            (certificates / "proof_sms.lrat").write_text(PRISTINE)
            return LeanRunOutput(0, "generated", "", 4, 10)
        assert argv[0] == str(sms.TOOLCHAIN / "lean")
        assert Path(argv[1]).read_text() == theorem.read_text() + f"\n#print axioms {sms.THEOREM}\n"
        if name == "theorem":
            assert (certificates / "proof_sms.lrat").read_text() == PRISTINE
            return LeanRunOutput(0, f"'{sms.THEOREM}' depends on axioms: [{AXIOMS}]", "", 5, 20)
        assert (certificates / "proof_sms.lrat").read_text() != PRISTINE
        return LeanRunOutput(1, BAD_PROOF, "", 6, 15)

    monkeypatch.setattr(sms, "run_command", runner)
    output = tmp_path / "result"
    args = ["--out-dir", str(output), "--image-digest", DIGEST,
            "--image-size-bytes", "30000000000"]
    assert sms.main(args) == 0
    line = capsys.readouterr().out.removeprefix("GRAPH_TOOL_RESULT ")
    receipt = GraphToolReceipt.model_validate_json(line)
    assert receipt == GraphToolReceipt.model_validate_json((output / "receipt.json").read_text())
    assert calls == ["generate", "theorem", "damaged"]
    assert receipt.wall_ms == 15 and receipt.peak_memory_mb == 20
    assert all(step.result_kind == "search result" for step in receipt.steps)
    assert receipt.steps[1].axioms is not None and "Lean.ofReduceBool" in receipt.steps[1].axioms
    assert (output / "certificates/proof_sms.lrat").read_text() == PRISTINE
    assert sms.main(args) == 1  # A prior run's files cannot be reused as fresh output.
    metadata["upstream_commit"] = "0" * 40
    version_file.write_text(json.dumps(metadata))
    assert sms.main([*args, "--out-dir", str(tmp_path / "changed-pin")]) == 1
    assert calls == ["generate", "theorem", "damaged"]


@pytest.mark.parametrize("exit_code,message,accepted", [
    (1, BAD_PROOF, True), (0, BAD_PROOF, False), (-9, BAD_PROOF, False),
    (1, "unknown module prefix 'LeanSMS'", False),
    (1, "Tactic `native_decide` failed: Could not evaluate decidable instance", False),
    (1, BAD_PROOF.replace("LRAT.checkProof lratProofParsed combinedCNF", "false"), False),
])
def test_only_checker_rejection_counts(exit_code: int, message: str, accepted: bool) -> None:
    assert sms.is_certificate_refusal(LeanRunOutput(exit_code, message, "", 1, 1)) is accepted


def test_missing_image_metadata_refuses_before_running(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("ERDOS_IMAGE_DIGEST", raising=False)
    monkeypatch.delenv("ERDOS_IMAGE_SIZE_BYTES", raising=False)
    assert sms.main([]) == 1
