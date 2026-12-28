"""Kernel-checked LRAT replay tests: parsing, Lean correspondence, 3-axiom dual-kernel, CLI."""

from __future__ import annotations

import hashlib
import sys
from collections.abc import Sequence
from pathlib import Path
from unittest.mock import patch

import pytest
from pydantic import ValidationError

from erdos_verifier.lean_audit import preflight_lean_source
from erdos_verifier.models import AxiomCheckResult
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.brain.state import DualKernelReceipt
from math_engine.solvers.contracts import (
    MonotonicBudget,
)
from math_engine.solvers.sat_drat import SatProblemSpec, format_dimacs_cnf
from math_engine.solvers.sat_lrat_lean import (
    _command_tool_name,
    verify_lrat_kernel_bundle,
)
from math_engine.solvers.sat_lrat_models import (
    SatLratKernelConfig,
    SatLratKernelReceipt,
)
from math_engine.solvers.sat_lrat_parse import (
    PROOF_MODULE,
    REQUIRED_KERNEL_LRAT_BINARIES,
    LratCompactedAction,
    MeasuredCommandResult,
    check_required_binaries,
    parse_and_compact_lrat,
    render_cnf_statement_lean,
    render_lrat_proof_lean,
    run_command_measured,
)

HEAD_SHA = "a" * 40
SHA_A = "1" * 64
SHA_B = "2" * 64
SHA_C = "3" * 64
SHA_D = "4" * 64
SHA_E = "5" * 64
SHA_F = "6" * 64
LEAN_BASE = Path("/opt/erdos-lean")


def _dual_receipt(*, certified: bool = True) -> DualKernelReceipt:
    return DualKernelReceipt(
        statement_sha256=SHA_A,
        lock_closure_sha256=SHA_B,
        proof_artifact_sha256=SHA_C,
        primary_lean_passed=certified,
        stock_replay_passed=certified,
        all_owned_expr_passed=certified,
        second_kernel_status="PASS" if certified else "REJECT",
        second_kernel_detail="nanoda_bin verified" if certified else "rejected",
        dual_kernel_certified=certified,
        retained_artifact_dir="second_kernel_lrat",
    )


def test_lrat_models_and_spec_validation() -> None:
    """Validate strict SatLratKernelConfig, SatLratKernelReceipt, and SatProblemSpec guards."""
    with pytest.raises(ValidationError, match="At most one of drat_proof_path"):
        SatLratKernelConfig(drat_proof_path="a.drat", lrat_proof_text="3 0 1 2 0\n")
    with pytest.raises(ValidationError, match="must not be blank"):
        SatLratKernelConfig(lrat_proof_text="   \n")
    with pytest.raises(ValidationError, match="only permitted when expected_mode"):
        SatProblemSpec(
            num_vars=1,
            base_clauses=((1,), (-1,)),
            symmetry_justification="none",
            encoding_bridge_note="test",
            expected_mode="unsat_drat",
            lrat_kernel=SatLratKernelConfig(),
        )

    # Partial DRAT metadata must fail closed; all-None or all-three-set succeed.
    with pytest.raises(ValidationError, match="must be all set or all None"):
        SatLratKernelReceipt(
            run_id="r1",
            head_sha=HEAD_SHA,
            problem_key="p:1",
            cnf_sha256=SHA_A,
            drat_sha256=SHA_B,
            drat_bytes=10,
            drat_trim_stdout_sha256=None,
            lrat_sha256=SHA_C,
            lrat_bytes=20,
            lrat_lines=1,
            lrat_actions=1,
            proof_strategy="rup_proof_term",
            lean_statement_sha256=SHA_D,
            lean_proof_sha256=SHA_E,
            lean_report_sha256=SHA_F,
            lean_elab_wall_ms=1.0,
            lean_elab_peak_rss_mb=10.0,
            leanchecker_wall_ms=1.0,
            lean4export_wall_ms=1.0,
            nanoda_wall_ms=1.0,
            nanoda_peak_rss_mb=10.0,
            axioms=("propext",),
            dual_kernel_certified=True,
            dual_kernel_receipt=_dual_receipt(certified=True),
            verified=True,
            detail="ok",
        )

    with pytest.raises(ValidationError, match="dual_kernel_certified=True"):
        SatLratKernelReceipt(
            run_id="r1",
            head_sha=HEAD_SHA,
            problem_key="p:1",
            cnf_sha256=SHA_A,
            lrat_sha256=SHA_C,
            lrat_bytes=20,
            lrat_lines=1,
            lrat_actions=1,
            proof_strategy="rup_proof_term",
            lean_statement_sha256=SHA_D,
            lean_proof_sha256=SHA_E,
            lean_report_sha256=SHA_F,
            lean_elab_wall_ms=1.0,
            lean_elab_peak_rss_mb=10.0,
            leanchecker_wall_ms=1.0,
            lean4export_wall_ms=1.0,
            nanoda_wall_ms=1.0,
            nanoda_peak_rss_mb=10.0,
            axioms=("propext",),
            dual_kernel_certified=False,
            dual_kernel_receipt=_dual_receipt(certified=False),
            verified=True,
            detail="bad",
        )

    with pytest.raises(ValidationError, match="disallowed axioms"):
        SatLratKernelReceipt(
            run_id="r1",
            head_sha=HEAD_SHA,
            problem_key="p:1",
            cnf_sha256=SHA_A,
            lrat_sha256=SHA_C,
            lrat_bytes=20,
            lrat_lines=1,
            lrat_actions=1,
            proof_strategy="rup_proof_term",
            lean_statement_sha256=SHA_D,
            lean_proof_sha256=SHA_E,
            lean_report_sha256=SHA_F,
            lean_elab_wall_ms=1.0,
            lean_elab_peak_rss_mb=10.0,
            leanchecker_wall_ms=1.0,
            lean4export_wall_ms=1.0,
            nanoda_wall_ms=1.0,
            nanoda_peak_rss_mb=10.0,
            axioms=("propext", "Lean.ofReduceBool"),
            dual_kernel_certified=True,
            dual_kernel_receipt=_dual_receipt(certified=True),
            verified=True,
            detail="bad",
        )

    unverified = SatLratKernelReceipt(
        run_id="r1",
        head_sha=HEAD_SHA,
        problem_key="p:1",
        cnf_sha256=SHA_A,
        lrat_sha256=SHA_C,
        lrat_bytes=20,
        lrat_lines=1,
        lrat_actions=1,
        proof_strategy="rup_proof_term",
        lean_statement_sha256=SHA_D,
        lean_proof_sha256=SHA_E,
        lean_report_sha256=SHA_F,
        lean_elab_wall_ms=1.0,
        lean_elab_peak_rss_mb=10.0,
        leanchecker_wall_ms=1.0,
        lean4export_wall_ms=1.0,
        nanoda_wall_ms=1.0,
        nanoda_peak_rss_mb=10.0,
        axioms=(),
        dual_kernel_certified=False,
        dual_kernel_receipt=_dual_receipt(certified=False),
        verified=False,
        detail="unverified",
    )
    assert not unverified.verified


def test_handwritten_cnf_statement_correspondence_and_isolation() -> None:
    """Hand-written 3-clause CNF proves DIMACS var 1 -> 0 and Statement.lean stays minimal."""
    clauses = ((1, -2), (-1, 2), (1, 2))
    cnf_text = format_dimacs_cnf(2, clauses)
    cnf_sha = hashlib.sha256(cnf_text.encode("utf-8")).hexdigest()
    rendered = render_cnf_statement_lean(2, clauses, cnf_sha256=cnf_sha)
    expected = (
        "import Std.Sat.CNF.Basic\n\n"
        f"-- Canonical DIMACS CNF SHA-256: {cnf_sha}\n"
        "open Std.Sat\n\n"
        "def targetCnf : CNF Nat := ⟨#[\n"
        "  [(0, true), (1, false)],\n"
        "  [(0, false), (1, true)],\n"
        "  [(0, true), (1, true)]\n"
        "]⟩\n\n"
        "def targetProp : Prop := targetCnf.Unsat\n"
    )
    assert rendered == expected
    import_lines = [ln for ln in rendered.splitlines() if ln.startswith("import ")]
    assert import_lines == ["import Std.Sat.CNF.Basic"]
    assert "KernelLrat" not in rendered
    assert "LRAT" not in rendered

    with pytest.raises(ValueError, match="num_vars must be >= 1"):
        render_cnf_statement_lean(0, ((1,),), cnf_sha256=cnf_sha)
    with pytest.raises(ValueError, match=r"outside 1\.\.2"):
        render_cnf_statement_lean(2, ((3,),), cnf_sha256=cnf_sha)


def test_parse_and_compact_lrat_all_actions_and_refusals() -> None:
    """Exercise dense compaction of addRup/addRat/del/addEmpty and every malformed-LRAT refusal."""
    lrat = (
        "c comment line\n"
        "\n"
        "10 1 0 1 2 0\n"
        "10 d 999 0\n"
        "12 d 1 10 0\n"
        "15 -1 3 0 2 -10 1 -2 10 0\n"
        "20 0 15 2 0\n"
    )
    max_var, actions = parse_and_compact_lrat(lrat, num_cnf_clauses=2, num_vars=2)
    assert max_var == 3
    assert actions == (
        LratCompactedAction(kind="addRup", step_id=3, clause=(1,), rup_hints=(1, 2)),
        LratCompactedAction(kind="del", step_id=12, del_ids=(1, 3)),
        LratCompactedAction(
            kind="addRat",
            step_id=4,
            clause=(-1, 3),
            pivot=-1,
            rup_hints=(2,),
            rat_hints=((3, (1,)), (2, (3,))),
        ),
        LratCompactedAction(kind="addEmpty", step_id=5, rup_hints=(4, 2)),
    )
    strategy, proof_src = render_lrat_proof_lean(
        num_vars=max_var, clauses=((1, -2), (-1, 2)), actions=actions
    )
    assert strategy == "lrat_kernel_decide"
    assert ".addRup 3 [(1, true)] #[1, 2]" in proof_src
    assert ".del #[1, 3]" in proof_src
    assert ".addRat 4 [(1, false), (3, true)] (1, false) #[2] #[(3, #[1]), (2, #[3])]" in proof_src
    assert ".addEmpty 5 #[4, 2]" in proof_src
    assert "KernelLrat.checkKernel_sound 4 rawProof targetCnf (by decide +kernel)" in proof_src
    assert not preflight_lean_source(f"{PROOF_MODULE}.lean", proof_src).findings

    bad_cases: list[tuple[str, int, int, str]] = [
        ("3 0 1 2 0\n", 0, 1, "must both be >= 1"),
        ("3 0 1 2\n", 2, 1, "expected trailing 0"),
        ("0 0 1 2 0\n", 2, 1, "non-positive step_id"),
        ("3 d -1 0\n", 2, 1, "Malformed LRAT deletion id"),
        ("3 1 2 0\n", 2, 2, "missing clause/hint separator 0"),
        ("3 -0 0 1 2 0\n", 2, 2, "Zero LRAT literal"),
        ("3 1 0 1 0 2 0\n", 2, 2, "Unexpected 0 inside LRAT hints"),
        ("3 1 0 -99 1 0\n", 2, 2, "Unknown negative LRAT hint"),
        ("3 1 0 99 0\n", 2, 2, "Unknown LRAT hint clause id"),
        ("3 0 -1 2 0\n", 2, 2, "cannot carry RAT hints"),
        ("3 1 0 1 2 0\n", 2, 2, "does not derive the empty clause"),
    ]
    for text, n_cl, n_v, err_pat in bad_cases:
        with pytest.raises(ValueError, match=err_pat):
            parse_and_compact_lrat(text, num_cnf_clauses=n_cl, num_vars=n_v)


def test_run_command_measured_and_binary_checks() -> None:
    """Exercise wall/RSS runner branches, tool-name parsing, and named missing-binary refusals."""
    assert _command_tool_name([]) == ""
    assert _command_tool_name(["env", "A=1", "B=2", "/usr/bin/lean", "x.lean"]) == "lean"
    assert _command_tool_name(["lrat-check", "a.cnf", "a.lrat"]) == "lrat-check"

    imm = run_command_measured([sys.executable, "-c", "print('x')"], timeout_seconds=0.0)
    assert imm.exit_code == 124

    ok = run_command_measured(
        [sys.executable, "-c", "import sys; print('ok'); sys.stderr.write('err\\n')"],
        timeout_seconds=10.0,
        max_memory_mb=1024,
    )
    assert ok.exit_code == 0 and "ok" in ok.stdout and "err" in ok.stderr and ok.peak_rss_mb >= 0.0

    # Exercise stdout remaining open after child exits (large write > 64 KiB read chunk).
    big_out = run_command_measured(
        [sys.executable, "-c", "import sys; sys.stdout.write('z' * 131072); sys.stdout.flush()"],
        timeout_seconds=10.0,
        max_memory_mb=None,
    )
    assert big_out.exit_code == 0 and len(big_out.stdout) == 131072

    # Exercise stdout closed before process exits and post-EOF timeout.
    close_first = run_command_measured(
        [
            sys.executable,
            "-c",
            "import os, time; os.close(1); os.close(2); time.sleep(0.05)",
        ],
        timeout_seconds=10.0,
        max_memory_mb=None,
    )
    assert close_first.exit_code == 0

    close_to = run_command_measured(
        [
            sys.executable,
            "-c",
            "import os, time; os.close(1); os.close(2); time.sleep(5)",
        ],
        timeout_seconds=0.08,
        max_memory_mb=None,
    )
    assert close_to.exit_code == 124

    to_res = run_command_measured(
        [sys.executable, "-c", "import time; time.sleep(5)"],
        timeout_seconds=0.1,
    )
    assert to_res.exit_code == 124

    cap_res = run_command_measured(
        [sys.executable, "-c", "print('a' * 500)"],
        timeout_seconds=10.0,
        max_stdout_bytes=64,
    )
    assert cap_res.exit_code == 1 and "stdout cap exceeded" in cap_res.stderr

    assert (
        check_required_binaries(REQUIRED_KERNEL_LRAT_BINARIES, which_fn=lambda b: f"/bin/{b}")
        is None
    )
    for missing in (*REQUIRED_KERNEL_LRAT_BINARIES, "drat-trim", "cadical"):
        def _missing_which(binary: str, target: str = missing) -> str | None:
            return None if binary == target else f"/bin/{binary}"

        msg = check_required_binaries(
            (*REQUIRED_KERNEL_LRAT_BINARIES, "drat-trim", "cadical"),
            which_fn=_missing_which,
        )
        assert msg is not None and missing in msg


def test_verify_lrat_kernel_bundle_error_and_timing_branches(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from tests.campaign_fixtures import put_second_kernel_on_path

    put_second_kernel_on_path(tmp_path, monkeypatch)
    cnf_path = tmp_path / "problem.cnf"
    lrat_path = tmp_path / "unsat.lrat"
    proof_path = tmp_path / f"{PROOF_MODULE}.lean"
    cnf_text = format_dimacs_cnf(1, ((1,), (-1,)))
    cnf_sha = hashlib.sha256(cnf_text.encode("utf-8")).hexdigest()
    cnf_path.write_text(cnf_text, encoding="utf-8")
    lrat_path.write_text("3 0 1 2 0\n", encoding="utf-8")

    # Missing binary refused by name (with proof_file absent too -> proof_sha fallback branch).
    for missing in REQUIRED_KERNEL_LRAT_BINARIES:
        def _missing_one(binary: str, target: str = missing) -> str | None:
            return None if binary == target else f"/bin/{binary}"

        out = verify_lrat_kernel_bundle(
            problem_key="p:1",
            num_vars=1,
            combined_clauses=((1,), (-1,)),
            cnf_path=cnf_path,
            cnf_sha256=cnf_sha,
            lrat_path=lrat_path,
            proof_file=proof_path,
            lean_base_dir=tmp_path / "no-lean",
            budget=MonotonicBudget.start(30.0),
            max_memory_mb=1024,
            which_fn=_missing_one,
        )
        assert not out.ok and not out.timed_out and missing in out.detail

    proof_path.write_text(
        "import Statement\ntheorem lrat_unsat_theorem : targetProp := by trivial\n",
        encoding="utf-8",
    )

    # Exhausted budget before lrat-check.
    out_ex = verify_lrat_kernel_bundle(
        problem_key="p:1",
        num_vars=1,
        combined_clauses=((1,), (-1,)),
        cnf_path=cnf_path,
        cnf_sha256=cnf_sha,
        lrat_path=lrat_path,
        proof_file=proof_path,
        lean_base_dir=tmp_path,
        budget=MonotonicBudget(started_monotonic=0.0, budget_seconds=1.0),
        max_memory_mb=1024,
        which_fn=lambda b: f"/bin/{b}",
    )
    assert not out_ex.ok and out_ex.timed_out

    # lrat-check timeout and rejection.
    out_lc_to = verify_lrat_kernel_bundle(
        problem_key="p:1",
        num_vars=1,
        combined_clauses=((1,), (-1,)),
        cnf_path=cnf_path,
        cnf_sha256=cnf_sha,
        lrat_path=lrat_path,
        proof_file=proof_path,
        lean_base_dir=tmp_path,
        budget=MonotonicBudget.start(30.0),
        max_memory_mb=1024,
        which_fn=lambda b: f"/bin/{b}",
        measured_runner=lambda _c: MeasuredCommandResult(124, "", "timeout", 5.0, 1.0),
    )
    assert out_lc_to.timed_out

    out_lc_bad = verify_lrat_kernel_bundle(
        problem_key="p:1",
        num_vars=1,
        combined_clauses=((1,), (-1,)),
        cnf_path=cnf_path,
        cnf_sha256=cnf_sha,
        lrat_path=lrat_path,
        proof_file=proof_path,
        lean_base_dir=tmp_path,
        budget=MonotonicBudget.start(30.0),
        max_memory_mb=1024,
        which_fn=lambda b: f"/bin/{b}",
        measured_runner=lambda _c: MeasuredCommandResult(1, "", "bad step", 2.0, 1.0),
    )
    assert not out_lc_bad.ok and "lrat-check rejected" in out_lc_bad.detail
    assert out_lc_bad.failed_tool == "lrat-check" and out_lc_bad.failed_exit_code == 1

    # Whole-line lrat-check marker guard: 'c NOT VERIFIED' with exit 0 MUST be refused.
    out_lc_not_ver = verify_lrat_kernel_bundle(
        problem_key="p:1",
        num_vars=1,
        combined_clauses=((1,), (-1,)),
        cnf_path=cnf_path,
        cnf_sha256=cnf_sha,
        lrat_path=lrat_path,
        proof_file=proof_path,
        lean_base_dir=tmp_path,
        budget=MonotonicBudget.start(30.0),
        max_memory_mb=1024,
        which_fn=lambda b: f"/bin/{b}",
        measured_runner=lambda _c: MeasuredCommandResult(0, "c NOT VERIFIED\n", "", 2.0, 1.0),
    )
    assert not out_lc_not_ver.ok and not out_lc_not_ver.resource_exceeded

    # lrat-check exceeding max_memory_mb is classified as resource_exceeded.
    out_lc_oom = verify_lrat_kernel_bundle(
        problem_key="p:1",
        num_vars=1,
        combined_clauses=((1,), (-1,)),
        cnf_path=cnf_path,
        cnf_sha256=cnf_sha,
        lrat_path=lrat_path,
        proof_file=proof_path,
        lean_base_dir=tmp_path,
        budget=MonotonicBudget.start(30.0),
        max_memory_mb=512,
        which_fn=lambda b: f"/bin/{b}",
        measured_runner=lambda _c: MeasuredCommandResult(-9, "", "", 40.0, 600.0),
    )
    assert out_lc_oom.resource_exceeded and out_lc_oom.failed_exit_code == -9
    assert out_lc_oom.max_observed_rss_mb == 600.0

    # Missing lean-toolchain / lake-manifest.json.
    out_no_base = verify_lrat_kernel_bundle(
        problem_key="p:1",
        num_vars=1,
        combined_clauses=((1,), (-1,)),
        cnf_path=cnf_path,
        cnf_sha256=cnf_sha,
        lrat_path=lrat_path,
        proof_file=proof_path,
        lean_base_dir=tmp_path / "missing-base",
        budget=MonotonicBudget.start(30.0),
        max_memory_mb=1024,
        which_fn=lambda b: f"/bin/{b}",
        measured_runner=lambda _c: MeasuredCommandResult(0, "c VERIFIED\n", "", 1.0, 1.0),
    )
    assert not out_no_base.ok and "missing toolchain" in out_no_base.detail

    # Fake Lean base with simulated timeout during Lean proof elaboration.
    fake_base = tmp_path / "fake_lean"
    fake_base.mkdir()
    (fake_base / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
    (fake_base / "lake-manifest.json").write_text("{}\n", encoding="utf-8")

    def _timeout_lean(cmd: Sequence[str]) -> MeasuredCommandResult:
        tool = _command_tool_name(cmd)
        if tool == "lrat-check":
            return MeasuredCommandResult(0, "c VERIFIED\n", "", 1.0, 1.0)
        if tool == "lean" and any(a.endswith(f"{PROOF_MODULE}.lean") for a in cmd):
            return MeasuredCommandResult(124, "", "timeout", 42.0, 128.0)
        return MeasuredCommandResult(0, "", "", 1.0, 1.0)

    out_lean_to = verify_lrat_kernel_bundle(
        problem_key="p:1",
        num_vars=1,
        combined_clauses=((1,), (-1,)),
        cnf_path=cnf_path,
        cnf_sha256=cnf_sha,
        lrat_path=lrat_path,
        proof_file=proof_path,
        lean_base_dir=fake_base,
        budget=MonotonicBudget.start(30.0),
        max_memory_mb=1024,
        which_fn=lambda b: f"/bin/{b}",
        measured_runner=_timeout_lean,
    )
    assert out_lean_to.timed_out and out_lean_to.lean_elab_wall_ms == 42.0

    # Simulated nanoda reject captures leanchecker/lean4export/nanoda timings and returns rejected.
    def _nanoda_reject(cmd: Sequence[str]) -> MeasuredCommandResult:
        tool = _command_tool_name(cmd)
        if tool == "lrat-check":
            return MeasuredCommandResult(0, "c VERIFIED\n", "", 1.0, 1.0)
        if tool == "lean" and any(a.endswith("_AllOwnedAudit.lean") for a in cmd):
            audit_p = Path(next(a for a in cmd if a.endswith("_AllOwnedAudit.lean")))
            text = audit_p.read_text(encoding="utf-8")
            marker = next(ln for ln in text.splitlines() if "MATH_SENTINEL_" in ln).split('"')[1]
            ax_line = (
                "'_erdos_verifier_target' depends on axioms: "
                "[propext, Classical.choice, Quot.sound]\n"
            )
            return MeasuredCommandResult(
                0,
                f"MATH_ENGINE_ALL_OWNED_AUDIT_PASS\n{marker}\n{ax_line}",
                "",
                3.0,
                10.0,
            )
        if tool == "leanchecker":
            return MeasuredCommandResult(0, "", "", 11.0, 10.0)
        if tool == "lean4export":
            return MeasuredCommandResult(0, '{"meta":{}}\n', "", 12.0, 10.0)
        if tool == "nanoda_bin":
            return MeasuredCommandResult(1, "", "nanoda rejected", 13.0, 24.0)
        return MeasuredCommandResult(0, "", "", 5.0, 20.0)

    out_nan_rej = verify_lrat_kernel_bundle(
        problem_key="p:1",
        num_vars=1,
        combined_clauses=((1,), (-1,)),
        cnf_path=cnf_path,
        cnf_sha256=cnf_sha,
        lrat_path=lrat_path,
        proof_file=proof_path,
        lean_base_dir=fake_base,
        budget=MonotonicBudget.start(30.0),
        max_memory_mb=1024,
        which_fn=lambda b: f"/bin/{b}",
        measured_runner=_nanoda_reject,
    )
    assert not out_nan_rej.ok and not out_nan_rej.timed_out
    assert out_nan_rej.leanchecker_wall_ms == 11.0
    assert out_nan_rej.lean4export_wall_ms == 12.0
    assert out_nan_rej.nanoda_wall_ms == 13.0
    assert out_nan_rej.nanoda_peak_rss_mb == 24.0
    assert out_nan_rej.failed_tool == "nanoda_bin" and out_nan_rej.failed_exit_code == 1
    assert out_nan_rej.failed_stderr_excerpt == "nanoda rejected"

    # SIGKILL (-9) on Lean preserves measurements and classifies as resource_exceeded.
    def _lean_sigkill(cmd: Sequence[str]) -> MeasuredCommandResult:
        tool = _command_tool_name(cmd)
        if tool == "lrat-check":
            return MeasuredCommandResult(0, "c VERIFIED\n", "", 1.0, 2.0)
        if tool == "lean" and any(a.endswith(f"{PROOF_MODULE}.lean") for a in cmd):
            return MeasuredCommandResult(-9, "", "Killed", 1234.5, 8190.0)
        return MeasuredCommandResult(0, "", "", 1.0, 1.0)

    out_oom = verify_lrat_kernel_bundle(
        problem_key="p:1",
        num_vars=1,
        combined_clauses=((1,), (-1,)),
        cnf_path=cnf_path,
        cnf_sha256=cnf_sha,
        lrat_path=lrat_path,
        proof_file=proof_path,
        lean_base_dir=fake_base,
        budget=MonotonicBudget.start(30.0),
        max_memory_mb=8192,
        which_fn=lambda b: f"/bin/{b}",
        measured_runner=_lean_sigkill,
    )
    assert not out_oom.ok and not out_oom.timed_out and out_oom.resource_exceeded
    assert out_oom.failed_tool == "lean" and out_oom.failed_exit_code == -9
    assert out_oom.lean_elab_wall_ms == 1234.5 and out_oom.lean_elab_peak_rss_mb == 8190.0
    assert out_oom.max_observed_rss_mb == 8190.0 and out_oom.failed_stderr_excerpt == "Killed"

    # Peak RSS > max_memory_mb is caught even when Lean exits 0 (RLIMIT_AS omitted for Lean).
    def _lean_over_rss(cmd: Sequence[str]) -> MeasuredCommandResult:
        tool = _command_tool_name(cmd)
        if tool == "lrat-check":
            return MeasuredCommandResult(0, "c VERIFIED\n", "", 1.0, 2.0)
        if tool == "lean" and any(a.endswith(f"{PROOF_MODULE}.lean") for a in cmd):
            return MeasuredCommandResult(0, "", "", 50.0, 2048.0)
        return _nanoda_reject(cmd)

    out_over_rss = verify_lrat_kernel_bundle(
        problem_key="p:1",
        num_vars=1,
        combined_clauses=((1,), (-1,)),
        cnf_path=cnf_path,
        cnf_sha256=cnf_sha,
        lrat_path=lrat_path,
        proof_file=proof_path,
        lean_base_dir=fake_base,
        budget=MonotonicBudget.start(30.0),
        max_memory_mb=1024,
        which_fn=lambda b: f"/bin/{b}",
        measured_runner=_lean_over_rss,
    )
    assert out_over_rss.resource_exceeded and out_over_rss.failed_tool == "lean"
    assert out_over_rss.max_observed_rss_mb == 2048.0

    # Certified report whose second-kernel directory lacks valid retained digests is refused.
    bad_sk_rep = SharedLeanVerificationReport(
        problem_id="p:1",
        proof_module=PROOF_MODULE,
        proof_declaration="lrat_unsat_theorem",
        canonical_prop="targetProp",
        lock_verified=True,
        static_findings=(),
        all_owned_expr_passed=True,
        stock_replay_passed=True,
        axiom_check=AxiomCheckResult(
            declaration="_erdos_verifier_target",
            axioms=("propext", "Classical.choice", "Quot.sound"),
            disallowed_axioms=(),
            passed=True,
        ),
        dual_kernel_receipt=_dual_receipt(certified=True),
        passed=True,
        stdout="",
        stderr="",
    )
    with patch(
        "math_engine.solvers.sat_lrat_lean.verify_shared_lean_proof",
        return_value=bad_sk_rep,
    ):
        out_sk_fail = verify_lrat_kernel_bundle(
            problem_key="p:1",
            num_vars=1,
            combined_clauses=((1,), (-1,)),
            cnf_path=cnf_path,
            cnf_sha256=cnf_sha,
            lrat_path=lrat_path,
            proof_file=proof_path,
            lean_base_dir=fake_base,
            budget=MonotonicBudget.start(30.0),
            max_memory_mb=1024,
            second_kernel_artifact_dir=tmp_path / "sk_out",
            which_fn=lambda b: f"/bin/{b}",
            measured_runner=lambda _c: MeasuredCommandResult(0, "c VERIFIED\n", "", 1.0, 1.0),
        )
    assert not out_sk_fail.ok and "retained second-kernel" in out_sk_fail.detail
