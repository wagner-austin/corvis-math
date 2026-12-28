from __future__ import annotations

from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256, create_statement_lock
from erdos_verifier.models import StatementLock
from math_engine.adapters import verify_shared_lean_proof
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from scripts.check_proof import main as check_proof

OPT_LEAN = Path("/opt/erdos-lean")


def _make_statement_and_lock(root: Path) -> tuple[Path, StatementLock]:
    stmt_root = root / "stmt"
    stmt_root.mkdir()
    (stmt_root / "Statement.lean").write_text(
        "def Target : Prop := ∀ n : Nat, n + 0 = n\n",
        encoding="utf-8",
    )
    lock = create_statement_lock(
        root_dir=stmt_root,
        problem_id="smoke_add_zero",
        variant="smoke",
        canonical_module="Statement",
        canonical_prop="Target",
        lean_toolchain=(OPT_LEAN / "lean-toolchain").read_text(encoding="utf-8").strip(),
        lake_manifest_sha256=compute_sha256(OPT_LEAN / "lake-manifest.json"),
        relative_paths=("Statement.lean",),
        primary_source_url="https://example.invalid/smoke",
        primary_source_locator="smoke:1",
    )
    return stmt_root, lock


@pytest.mark.lean
def test_valid_proof_passes_both_kernels(tmp_path: Path) -> None:
    stmt_root, lock = _make_statement_and_lock(tmp_path)
    proof = stmt_root / "ValidProof.lean"
    proof.write_text(
        "import Statement\ntheorem target_proof : Target := fun n => Nat.add_zero n\n",
        encoding="utf-8",
    )
    lock_file = stmt_root / "lock.json"
    lock_file.write_text(lock.model_dump_json())
    output = tmp_path / "checked"
    command = [
        "--project", str(stmt_root),
        "--lock-sha256", compute_sha256(lock_file),
        "--proof-sha256", compute_sha256(proof),
        "--proof", "ValidProof.lean", "--module", "ValidProof",
        "--out", str(output),
    ]
    with pytest.raises(SystemExit) as refused:
        check_proof([*command, "--lock-sha256", "0" * 64])
    assert refused.value.code == 2
    assert not output.exists()
    bad_output = tmp_path / "wrong-proof"
    assert check_proof([
        *command, "--proof-sha256", "0" * 64, "--out", str(bad_output),
    ]) == 1
    assert check_proof(command) == 0
    report = SharedLeanVerificationReport.model_validate_json(
        (output / "report.json").read_text()
    )
    assert tuple((output / "artifacts").glob("*.ndjson"))
    assert report.passed is True, report.stderr or report.failure_reason
    assert report.stock_replay_passed is True
    assert report.all_owned_expr_passed is True
    assert report.dual_kernel_receipt is not None
    assert report.dual_kernel_receipt.dual_kernel_certified is True
    assert report.dual_kernel_receipt.second_kernel_status == "PASS"


@pytest.mark.lean
def test_sorry_and_extra_axiom_are_refused(
    tmp_path: Path, capsys: pytest.CaptureFixture[str],
) -> None:
    stmt_root, lock = _make_statement_and_lock(tmp_path)
    lock_file = stmt_root / "lock.json"
    lock_file.write_text(lock.model_dump_json())
    cases = (
        (
            "SorryProof",
            "import Statement\ntheorem target_proof : Target := by sorry\n",
        ),
        (
            "AxiomProof",
            "import Statement\naxiom cheat : Target\ntheorem target_proof : Target := cheat\n",
        ),
    )
    for module_name, source in cases:
        proof = stmt_root / f"{module_name}.lean"
        proof.write_text(source, encoding="utf-8")
        output = tmp_path / module_name
        assert check_proof([
            "--project", str(stmt_root),
            "--lock-sha256", compute_sha256(lock_file),
            "--proof-sha256", compute_sha256(proof),
            "--proof", proof.name, "--module", module_name,
            "--out", str(output),
        ]) == 1
        assert capsys.readouterr().out.strip() == "PROOF_REJECTED"
        report = SharedLeanVerificationReport.model_validate_json(
            (output / "report.json").read_text()
        )
        assert report.passed is False, module_name
        assert report.dual_kernel_receipt is None, module_name


@pytest.mark.lean
def test_changed_statement_is_refused(tmp_path: Path) -> None:
    stmt_root, lock = _make_statement_and_lock(tmp_path)
    (stmt_root / "Statement.lean").write_text(
        "def Target : Prop := True\n",
        encoding="utf-8",
    )
    proof = tmp_path / "TamperedProof.lean"
    proof.write_text(
        "import Statement\ntheorem target_proof : Target := trivial\n",
        encoding="utf-8",
    )
    report = verify_shared_lean_proof(
        lock=lock,
        statement_root=stmt_root,
        proof_file=proof,
        proof_module="TamperedProof",
        proof_declaration="target_proof",
        lean_base_dir=OPT_LEAN,
    )
    assert report.passed is False
    assert report.failure_reason == "STATEMENT_LOCK_FAILED"
    assert report.dual_kernel_receipt is None
