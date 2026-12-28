"""Behavioral + real offline Lean/SAT/Z3/FLINT integration tests for verifiers & campaign_runner."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256, create_statement_lock
from erdos_verifier.models import StatementLock
from erdos_verifier.sat_verify import CommandResult
from math_engine.adapters import (
    ALL_OWNED_PASS_MARKER,
    SecondKernelRunner,
    check_ndjson_with_nanoda,
    run_nanoda_second_kernel,
    verify_shared_lean_proof,
)
from math_engine.brain import (
    SecondKernelStatus,
)

SHA_A = "a" * 64
OPT_LEAN = Path("/opt/erdos-lean")


def _make_fake_lean_base(tmp_path: Path) -> tuple[Path, str]:
    base = tmp_path / "lean_base"
    base.mkdir(parents=True, exist_ok=True)
    (base / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
    manifest = base / "lake-manifest.json"
    manifest.write_text('{"version": "1.1.0"}\n', encoding="utf-8")
    return base, compute_sha256(manifest)


def _make_lock_and_files(
    tmp_path: Path, base: Path, manifest_sha: str
) -> tuple[StatementLock, Path, Path]:
    stmt_root = tmp_path / "prob"
    stmt_root.mkdir(parents=True, exist_ok=True)
    stmt_file = stmt_root / "Statement.lean"
    stmt_file.write_text("def Target : Prop := True\n", encoding="utf-8")
    proof_file = stmt_root / "Proof.lean"
    proof_file.write_text(
        "import Statement\ntheorem target_proof : Target := trivial\n", encoding="utf-8"
    )
    lock = create_statement_lock(
        root_dir=stmt_root,
        problem_id="p_test",
        variant="main",
        canonical_module="Statement",
        canonical_prop="Target",
        lean_toolchain="leanprover/lean4:v4.33.1",
        lake_manifest_sha256=manifest_sha,
        relative_paths=("Statement.lean",),
        primary_source_url="https://example.test/p",
        primary_source_locator="Sec 1",
    )
    return lock, stmt_root, proof_file


def test_verify_shared_lean_proof_all_branches_mocked(tmp_path: Path) -> None:
    base, msha = _make_fake_lean_base(tmp_path)
    lock, stmt_root, proof_file = _make_lock_and_files(tmp_path, base, msha)

    # Base missing
    r_base = verify_shared_lean_proof(
        lock=lock,
        statement_root=stmt_root,
        proof_file=proof_file,
        proof_module="Proof",
        proof_declaration="target_proof",
        lean_base_dir=tmp_path / "missing_base",
    )
    assert not r_base.passed and r_base.failure_reason == "LEAN_BASE_MISSING"

    # Lock failure
    r_lock = verify_shared_lean_proof(
        lock=lock.model_copy(update={"lake_manifest_sha256": SHA_A}),
        statement_root=stmt_root,
        proof_file=proof_file,
        proof_module="Proof",
        proof_declaration="target_proof",
        lean_base_dir=base,
    )
    assert not r_lock.passed and r_lock.failure_reason == "STATEMENT_LOCK_FAILED"

    # Shadowed module
    r_shad = verify_shared_lean_proof(
        lock=lock,
        statement_root=stmt_root,
        proof_file=proof_file,
        proof_module="Statement",
        proof_declaration="target_proof",
        lean_base_dir=base,
    )
    assert not r_shad.passed and r_shad.failure_reason == "PROOF_SHADOWS_LOCKED_MODULE"

    # Missing proof file
    r_miss = verify_shared_lean_proof(
        lock=lock,
        statement_root=stmt_root,
        proof_file=stmt_root / "NoSuch.lean",
        proof_module="Proof",
        proof_declaration="target_proof",
        lean_base_dir=base,
    )
    assert not r_miss.passed and r_miss.failure_reason == "PROOF_FILE_MISSING"

    # Static audit failure (both text hygiene preflight and native frontend policy refusal)
    bad_proof = stmt_root / "BadProof.lean"
    bad_proof.write_text(
        "import Statement\ntheorem target_proof : Target := \u200btrivial\n", encoding="utf-8"
    )
    r_stat = verify_shared_lean_proof(
        lock=lock,
        statement_root=stmt_root,
        proof_file=bad_proof,
        proof_module="BadProof",
        proof_declaration="target_proof",
        lean_base_dir=base,
    )
    assert not r_stat.passed and r_stat.failure_reason == "STATIC_AUDIT_FAILED"

    sorry_proof = stmt_root / "SorryProof.lean"
    sorry_proof.write_text(
        "import Statement\ntheorem target_proof : Target := sorry\n", encoding="utf-8"
    )

    def _native_refuse_sorry(cmd: Sequence[str]) -> CommandResult:
        if any("SorryProof.lean" in a for a in cmd):
            from erdos_verifier.lean_frontend_models import FrontendResult

            res = FrontendResult(
                status="refused",
                options=None,
                command_heartbeats=(),
                diagnostics=(),
                findings=(("FORBIDDEN_SORRY", "sorry", 2, "Lean.Parser.Term.sorry"),),
                errors=(),
                command_ast_sha256=(),
                elapsed_seconds=0.01,
                stdout="",
                stderr="",
            )
            return CommandResult(1, res.model_dump_json(), "")
        return CommandResult(0, "", "")

    r_native_stat = verify_shared_lean_proof(
        lock=lock,
        statement_root=stmt_root,
        proof_file=sorry_proof,
        proof_module="SorryProof",
        proof_declaration="target_proof",
        lean_base_dir=base,
        run_cmd=_native_refuse_sorry,
    )
    assert not r_native_stat.passed and r_native_stat.failure_reason == "STATIC_AUDIT_FAILED"

    # Statement compile failed
    def _stmt_fail(_cmd: Sequence[str]) -> CommandResult:
        return CommandResult(1, "", "stmt err")

    assert (
        verify_shared_lean_proof(
            lock=lock,
            statement_root=stmt_root,
            proof_file=proof_file,
            proof_module="Proof",
            proof_declaration="target_proof",
            lean_base_dir=base,
            run_cmd=_stmt_fail,
        ).failure_reason
        == "STATEMENT_COMPILE_FAILED"
    )

    from erdos_verifier.lean_frontend_models import FrontendResult
    from math_engine.adapters.lean_verifier import frontend_refusal_findings

    assert frontend_refusal_findings("not json", "Statement.lean") == ()
    assert frontend_refusal_findings("{broken json", "Statement.lean") == ()
    non_refused = FrontendResult(
        status="invalid",
        options=None,
        command_heartbeats=(),
        diagnostics=(),
        findings=(),
        errors=("type error",),
        command_ast_sha256=(),
        elapsed_seconds=0.01,
        stdout="",
        stderr="",
    ).model_dump_json()
    assert frontend_refusal_findings(non_refused, "Statement.lean") == ()
    stmt_refused = FrontendResult(
        status="refused",
        options=None,
        command_heartbeats=(),
        diagnostics=(),
        findings=(("FORBIDDEN_AXIOM_DECL", "Lean.Parser.Command.axiom", 1, "axiom"),),
        errors=(),
        command_ast_sha256=(),
        elapsed_seconds=0.01,
        stdout="",
        stderr="",
    ).model_dump_json()
    stmt_ref_report = verify_shared_lean_proof(
        lock=lock,
        statement_root=stmt_root,
        proof_file=proof_file,
        proof_module="Proof",
        proof_declaration="target_proof",
        lean_base_dir=base,
        run_cmd=lambda _cmd: CommandResult(1, stmt_refused, ""),
    )
    assert stmt_ref_report.failure_reason == "STATIC_AUDIT_FAILED"
    assert stmt_ref_report.static_findings[0].rule == "FORBIDDEN_AXIOM_DECL"
    neg_lock = lock.model_copy(update={"canonical_prop": "¬ Target"})
    assert (
        verify_shared_lean_proof(
            lock=neg_lock,
            statement_root=stmt_root,
            proof_file=proof_file,
            proof_module="Proof",
            proof_declaration="target_proof",
            lean_base_dir=base,
            run_cmd=_stmt_fail,
        ).failure_reason
        == "STATEMENT_COMPILE_FAILED"
    )


def test_verify_shared_lean_proof_post_copy_hash_mismatch_refusals(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Post-copy SHA-256 checks refuse TOCTOU mutations on both statement and proof copies."""
    import shutil as _shutil

    base, msha = _make_fake_lean_base(tmp_path)
    lock, stmt_root, proof_file = _make_lock_and_files(tmp_path, base, msha)
    real_copy2 = _shutil.copy2

    def _tamper_stmt(src: Path, dst: Path) -> Path:
        real_copy2(src, dst)
        if dst.name == "Statement.lean":
            dst.write_text("-- tampered copy\n", encoding="utf-8")
        return dst

    monkeypatch.setattr(_shutil, "copy2", _tamper_stmt)
    rep_stmt = verify_shared_lean_proof(
        lock=lock,
        statement_root=stmt_root,
        proof_file=proof_file,
        proof_module="Proof",
        proof_declaration="target_proof",
        lean_base_dir=base,
        run_cmd=lambda _cmd: CommandResult(0, "", ""),
    )
    assert not rep_stmt.passed and rep_stmt.failure_reason == "STATEMENT_COPY_HASH_MISMATCH"

    def _tamper_proof(src: Path, dst: Path) -> Path:
        real_copy2(src, dst)
        if dst.name == "Proof.lean":
            dst.write_text("-- tampered proof copy\n", encoding="utf-8")
        return dst

    monkeypatch.setattr(_shutil, "copy2", _tamper_proof)
    rep_proof = verify_shared_lean_proof(
        lock=lock,
        statement_root=stmt_root,
        proof_file=proof_file,
        proof_module="Proof",
        proof_declaration="target_proof",
        lean_base_dir=base,
        run_cmd=lambda _cmd: CommandResult(0, "", ""),
    )
    assert not rep_proof.passed and rep_proof.failure_reason == "PROOF_COPY_HASH_MISMATCH"


def test_verify_shared_lean_proof_compile_audit_replay_and_second_kernel(tmp_path: Path) -> None:
    base, msha = _make_fake_lean_base(tmp_path)
    lock, stmt_root, proof_file = _make_lock_and_files(tmp_path, base, msha)
    sent = "SENTINEL_TEST_1234"
    ok_out = (
        f"{ALL_OWNED_PASS_MARKER}\n{sent}\n'_erdos_verifier_target' does not depend on any axioms\n"
    )

    def _run_seq(
        seq: list[CommandResult],
        second: SecondKernelStatus | None = None,
    ) -> tuple[bool, str | None, bool | None]:
        idx = 0

        def _cmd(_args: Sequence[str]) -> CommandResult:
            nonlocal idx
            res = seq[idx]
            idx += 1
            return res

        sk: SecondKernelRunner | None = None
        if second is not None:
            fixed = second

            def _sk(_m: str, _d: Path) -> tuple[SecondKernelStatus, str]:
                return (fixed, f"sk={fixed}")

            sk = _sk
        rep = verify_shared_lean_proof(
            lock=lock,
            statement_root=stmt_root,
            proof_file=proof_file,
            proof_module="Proof",
            proof_declaration="target_proof",
            lean_base_dir=base,
            run_cmd=_cmd,
            second_kernel_runner=sk,
            sentinel=sent,
        )
        cert = rep.dual_kernel_receipt.dual_kernel_certified if rep.dual_kernel_receipt else None
        return rep.passed, rep.failure_reason, cert

    ok = CommandResult(0, "", "")
    assert _run_seq([ok, CommandResult(1, "", "p err")], "UNSUPPORTED")[1] == "PROOF_COMPILE_FAILED"
    assert (
        _run_seq([ok, ok, CommandResult(1, "", "audit err")], "UNSUPPORTED")[1]
        == "ALL_OWNED_AUDIT_FAILED"
    )
    assert (
        _run_seq(
            [ok, ok, CommandResult(0, f"{ALL_OWNED_PASS_MARKER}\nno sentinel\n", ""), ok],
            "UNSUPPORTED",
        )[1]
        or ""
    ).startswith("AXIOM_PARSE_ERROR")
    disallowed = (
        f"{ALL_OWNED_PASS_MARKER}\n{sent}\n'_erdos_verifier_target' depends on axioms: [sorryAx]\n"
    )
    assert (
        _run_seq([ok, ok, CommandResult(0, disallowed, ""), ok], "UNSUPPORTED")[1]
        == "DISALLOWED_AXIOMS"
    )
    assert (
        _run_seq(
            [ok, ok, CommandResult(0, ok_out, ""), CommandResult(1, "", "replay err")],
            "UNSUPPORTED",
        )[1]
        == "STOCK_REPLAY_FAILED"
    )

    # Default second-kernel path: export compile failure -> INFRA_ERROR
    p_ef, r_ef, c_ef = _run_seq(
        [ok, ok, CommandResult(0, ok_out, ""), ok, CommandResult(1, "", "e")], None
    )
    assert not p_ef and r_ef == "SECOND_KERNEL_INFRA_ERROR" and c_ef is False
    # Explicit UNSUPPORTED -> single-kernel pass, dual_kernel_certified=False
    p_un, r_un, c_un = _run_seq([ok, ok, CommandResult(0, ok_out, ""), ok], "UNSUPPORTED")
    assert p_un and r_un is None and c_un is False
    # Explicit PASS -> dual_kernel_certified=True
    p_ok, r_ok, c_ok = _run_seq([ok, ok, CommandResult(0, ok_out, ""), ok], "PASS")
    assert p_ok and r_ok is None and c_ok is True
    # Explicit REJECT -> passed=False
    p_rej, r_rej, c_rej = _run_seq([ok, ok, CommandResult(0, ok_out, ""), ok], "REJECT")
    assert not p_rej and r_rej == "SECOND_KERNEL_REJECT" and c_rej is False

    # Unit-test all run_nanoda_second_kernel branches cleanly (returns SecondKernelOutcome)
    out_un = run_nanoda_second_kernel(
        target_module="M",
        target_decl="d",
        lean_path_value="",
        work_dir=tmp_path,
        run_cmd=lambda _c: ok,
        which_fn=lambda _b: None,
    )
    assert out_un.status == "UNSUPPORTED"
    out_to = run_nanoda_second_kernel(
        target_module="M",
        target_decl="d",
        lean_path_value="",
        work_dir=tmp_path,
        run_cmd=lambda _c: CommandResult(124, "", "timeout"),
        which_fn=lambda b: f"/nonexistent/{b}",
    )
    assert out_to.status == "TIMEOUT" and out_to.exporter_binary_sha256 is None
    out_inf = run_nanoda_second_kernel(
        target_module="M",
        target_decl="d",
        lean_path_value="",
        work_dir=tmp_path,
        run_cmd=lambda _c: CommandResult(1, "", "bad export"),
        which_fn=lambda b: f"/nonexistent/{b}",
    )
    assert out_inf.status == "INFRA_ERROR"
    out_nto = check_ndjson_with_nanoda(
        export_path=tmp_path / "missing_e.ndjson",
        work_dir=tmp_path,
        run_cmd=lambda _c: CommandResult(124, "", "timeout"),
    )
    assert out_nto.status == "TIMEOUT" and out_nto.export_ndjson_sha256 is None


def test_verify_shared_lean_proof_budget_limit_classification_and_summary(tmp_path: Path) -> None:
    """Exit 124 classifies frontend JSON heartbeats vs runner wall_clock and formats summary."""
    from erdos_verifier.lean_frontend_models import FrontendOptions, FrontendResult

    base, msha = _make_fake_lean_base(tmp_path)
    lock, stmt_root, proof_file = _make_lock_and_files(tmp_path, base, msha)

    hb_json = FrontendResult(
        status="out_of_budget",
        options=FrontendOptions(max_heartbeats=400000, async_elaboration=False, trust_level=0),
        command_heartbeats=(),
        diagnostics=(),
        findings=(),
        errors=("maxHeartbeats",),
        command_ast_sha256=(),
        elapsed_seconds=1.2,
        stdout="",
        stderr="",
        budget_limit_kind="heartbeats",
        budget_limit_heartbeats=400000,
    ).model_dump_json()

    r_stmt_hb = verify_shared_lean_proof(
        lock=lock,
        statement_root=stmt_root,
        proof_file=proof_file,
        proof_module="Proof",
        proof_declaration="target_proof",
        lean_base_dir=base,
        run_cmd=lambda _cmd: CommandResult(124, hb_json, ""),
    )
    assert r_stmt_hb.failure_reason == "STATEMENT_OUT_OF_BUDGET"
    assert r_stmt_hb.budget_limit_kind == "heartbeats"
    assert r_stmt_hb.budget_limit_heartbeats == 400000
    assert r_stmt_hb.failure_summary() == "STATEMENT_OUT_OF_BUDGET (heartbeats (400000))"

    def _proof_wall_timeout(cmd: Sequence[str]) -> CommandResult:
        if any("Proof.lean" in arg for arg in cmd):
            return CommandResult(124, "", "wall_clock budget expired after 42.500s")
        return CommandResult(0, "", "")

    r_proof_wc = verify_shared_lean_proof(
        lock=lock,
        statement_root=stmt_root,
        proof_file=proof_file,
        proof_module="Proof",
        proof_declaration="target_proof",
        lean_base_dir=base,
        run_cmd=_proof_wall_timeout,
    )
    assert r_proof_wc.failure_reason == "PROOF_OUT_OF_BUDGET"
    assert r_proof_wc.budget_limit_kind == "wall_clock"
    assert r_proof_wc.budget_limit_seconds == 42.5
    assert r_proof_wc.failure_summary() == "PROOF_OUT_OF_BUDGET (wall_clock (42.500s))"
    assert r_proof_wc.model_copy(
        update={"failure_reason": None, "budget_limit_kind": None, "budget_limit_seconds": None}
    ).failure_summary() == "unknown"
