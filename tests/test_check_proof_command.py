from __future__ import annotations

from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256, create_statement_lock
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from scripts import check_proof


def test_command_rejects_unbound_inputs_and_incomplete_verification(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    (tmp_path / "Statement.lean").write_text("def Target : Prop := True\n")
    proof = tmp_path / "Proof.lean"
    proof.write_text("import Statement\ntheorem target_proof : Target := trivial\n")
    lock = create_statement_lock(
        root_dir=tmp_path, problem_id="fixture", variant="unit",
        canonical_module="Statement", canonical_prop="Target",
        lean_toolchain="leanprover/lean4:v4.33.1", lake_manifest_sha256="a" * 64,
        relative_paths=("Statement.lean",),
        primary_source_url="https://example.invalid/fixture", primary_source_locator="fixture",
    )
    lock_file = tmp_path / "lock.json"
    lock_file.write_text(lock.model_dump_json())
    output = tmp_path / "checked"
    args = ["--project", str(tmp_path), "--lock-sha256", compute_sha256(lock_file),
            "--proof-sha256", compute_sha256(proof), "--out", str(output)]
    calls: list[object] = []

    def incomplete(**kwargs: object) -> SharedLeanVerificationReport:
        calls.append(kwargs)
        assert kwargs["lock"] == lock
        assert kwargs["sealed_proof_sha256"] == compute_sha256(proof)
        assert kwargs["forbidden_constants"] == ("Nat.add_comm",)
        return SharedLeanVerificationReport(
            problem_id="fixture", proof_module="Proof", proof_declaration="target_proof",
            canonical_prop="Target", lock_verified=True, static_findings=(),
            all_owned_expr_passed=True, stock_replay_passed=True, passed=True,
            stdout="untrusted success without second-kernel certificate", stderr="",
        )

    monkeypatch.setattr(check_proof, "verify_shared_lean_proof", incomplete)
    for extra in (["--seconds", "0"], ["--seconds", "601"], ["--seconds", "nan"],
                  ["--lock-sha256", "0" * 64]):
        with pytest.raises(SystemExit) as error:
            check_proof.main([*args, *extra])
        assert error.value.code == 2
        assert not calls and not output.exists()
    capsys.readouterr()
    assert check_proof.main([*args, "--exclude", "Nat.add_comm"]) == 1
    assert capsys.readouterr().out.strip() == "PROOF_REJECTED"
    report = SharedLeanVerificationReport.model_validate_json((output / "report.json").read_text())
    assert report.dual_kernel_receipt is None
    assert len(calls) == 1
