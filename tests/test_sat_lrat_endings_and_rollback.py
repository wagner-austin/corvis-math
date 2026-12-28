"""Round 3 boundary tests: 5 replay endings, crash vs OOM, rollback safety, retention binding."""

from __future__ import annotations

import os
import sys
import time
from collections.abc import Sequence
from pathlib import Path
from unittest.mock import patch

import pytest

from erdos_verifier.lock import compute_sha256
from erdos_verifier.sat_verify import CommandResult
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.catalog.models import SolverFamily
from math_engine.result_validation import validate_dispatched_result
from math_engine.solvers import (
    AtomicPublishRollbackError,
    ReceiptReplay,
    ReceiptReplayOutcome,
    ReplayStatus,
    SolverRegistration,
    SolverRegistry,
    build_default_solver_registry,
)
from math_engine.solvers.atomic_publish import atomic_publish_bundle
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    compute_payload_sha256,
    make_deadline_command_runner,
)
from math_engine.solvers.receipt_verify_formal import verify_sat_drat_receipt
from math_engine.solvers.receipt_verify_workers import run_bounded_replay
from math_engine.solvers.sat_drat import SatDratSolverPlugin, SatProblemSpec
from math_engine.solvers.sat_lrat_lean import (
    LratKernelVerifyOutcome,
    _command_tool_name,
    replay_unsat_drat_trim,
    verify_lrat_kernel_bundle,
)
from math_engine.solvers.sat_lrat_models import (
    SatLratKernelConfig,
    format_stderr_excerpt,
    is_resource_limit_failure,
    is_tool_crash_failure,
    verify_retained_second_kernel_files,
)
from math_engine.solvers.sat_lrat_parse import (
    PROOF_MODULE,
    SECOND_KERNEL_LRAT_DIR,
    MeasuredCommandResult,
    run_command_measured,
)
from tests.test_sat_lrat_replay import (
    HEAD_SHA,
    SHA_1,
    SHA_2,
    TINY_CLAUSES,
    TINY_CNF,
    TINY_CNF_SHA,
    TINY_DRAT,
    TINY_LRAT,
    _fake_lean_report,
    write_staged_lrat_bundle,
)


def test_output_capped_flag_and_signal_crash_vs_resource_limit(tmp_path: Path) -> None:
    """Output cap sets output_capped=True; signals without OOM classify as crash, not OOM."""
    runner_cap = make_deadline_command_runner(time.monotonic() + 10.0, max_memory_mb=1024)
    res_cap = runner_cap([sys.executable, "-c", "print('a' * 300000)"])
    assert res_cap.output_capped is True and res_cap.exit_code == -2
    res_ok = runner_cap([sys.executable, "-c", "print('ok')"])
    assert res_ok.output_capped is False and res_ok.exit_code == 0
    assert format_stderr_excerpt("", "") is None

    m_cap = run_command_measured(
        [sys.executable, "-c", "print('a' * 400)"], timeout_seconds=10.0, max_stdout_bytes=64
    )
    assert m_cap.output_capped is True and m_cap.exit_code == 1

    # Direct classification checks: output cap -> resource_limit; SIGINT/SIGSEGV/SIGABRT -> crash.
    assert is_resource_limit_failure(1, "", 0.0, 1024, output_capped=True) is True
    assert is_resource_limit_failure(-9, "", 0.0, 1024) is True
    assert is_resource_limit_failure(137, "", 0.0, 1024) is True
    assert is_resource_limit_failure(0, "", 2048.0, 1024) is True
    assert is_resource_limit_failure(1, "std::bad_alloc", 10.0, 1024) is True
    from erdos_verifier.lean_frontend_models import FrontendDiagnostic, FrontendResult

    oob_json = FrontendResult(
        status="out_of_budget",
        options=None,
        command_heartbeats=(),
        diagnostics=(),
        findings=(),
        errors=("timeout",),
        command_ast_sha256=(),
        elapsed_seconds=0.01,
        stdout="",
        stderr="",
    ).model_dump_json()
    rec_json = FrontendResult(
        status="invalid",
        options=None,
        command_heartbeats=(),
        diagnostics=(
            FrontendDiagnostic(
                severity="error",
                kind="lean",
                line=1,
                column=0,
                message="maximum recursion depth has been reached",
            ),
        ),
        findings=(),
        errors=(),
        command_ast_sha256=(),
        elapsed_seconds=0.01,
        stdout="",
        stderr="",
    ).model_dump_json()
    err_json = FrontendResult(
        status="invalid",
        options=None,
        command_heartbeats=(),
        diagnostics=(),
        findings=(),
        errors=("type mismatch",),
        command_ast_sha256=(),
        elapsed_seconds=0.01,
        stdout="",
        stderr="",
    ).model_dump_json()
    empty_json = FrontendResult(
        status="invalid",
        options=None,
        command_heartbeats=(),
        diagnostics=(),
        findings=(),
        errors=(),
        command_ast_sha256=(),
        elapsed_seconds=0.01,
        stdout="",
        stderr="",
    ).model_dump_json()
    assert is_resource_limit_failure(1, "", 0.0, 1024, stdout=oob_json, tool="lean")
    assert is_resource_limit_failure(1, "", 0.0, 1024, stdout=rec_json, tool="lean")
    assert not is_resource_limit_failure(1, "", 0.0, 1024, stdout=err_json, tool="lean")
    assert not is_resource_limit_failure(1, "", 0.0, 1024, stdout="{bad json", tool="lean")
    assert format_stderr_excerpt("", err_json) == "type mismatch"
    assert format_stderr_excerpt("", empty_json) == empty_json[:300]
    assert format_stderr_excerpt("", "{bad json") == "{bad json"
    for crash_rc in (-2, -6, -11, -15, 139):
        assert is_resource_limit_failure(crash_rc, "", 10.0, 1024, output_capped=False) is False
        assert is_tool_crash_failure(crash_rc) is True
    assert is_tool_crash_failure(-9) is False
    assert is_tool_crash_failure(137) is False
    assert is_tool_crash_failure(1) is False

    # verify_lrat_kernel_bundle distinguishes crash (-11, -2 uncapped) vs output_capped.
    cnf_p = tmp_path / "problem.cnf"
    lrat_p = tmp_path / "unsat.lrat"
    proof_p = tmp_path / f"{PROOF_MODULE}.lean"
    cnf_p.write_text(TINY_CNF, encoding="utf-8")
    lrat_p.write_text(TINY_LRAT, encoding="utf-8")
    proof_p.write_text(
        "import Statement\ntheorem lrat_unsat_theorem : targetProp := by trivial\n",
        encoding="utf-8",
    )
    fake_base = tmp_path / "fake_lean"
    fake_base.mkdir()
    (fake_base / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
    (fake_base / "lake-manifest.json").write_text("{}\n", encoding="utf-8")

    # lrat-check output_capped -> resource_exceeded; lrat-check SIGSEGV/-2 -> tool_crashed.
    out_lc_cap = verify_lrat_kernel_bundle(
        problem_key="p:1",
        num_vars=1,
        combined_clauses=TINY_CLAUSES,
        cnf_path=cnf_p,
        cnf_sha256=TINY_CNF_SHA,
        lrat_path=lrat_p,
        proof_file=proof_p,
        lean_base_dir=fake_base,
        budget=MonotonicBudget.start(30.0),
        max_memory_mb=1024,
        which_fn=lambda b: f"/bin/{b}",
        measured_runner=lambda _c: MeasuredCommandResult(1, "", "cap", 5.0, 10.0, True),
    )
    assert out_lc_cap.resource_exceeded is True and out_lc_cap.tool_crashed is False

    for sig in (-11, -2):
        def _lc_sig(_c: Sequence[str], rc: int = sig) -> MeasuredCommandResult:
            return MeasuredCommandResult(rc, "", "", 5.0, 10.0, False)

        out_lc_crash = verify_lrat_kernel_bundle(
            problem_key="p:1",
            num_vars=1,
            combined_clauses=TINY_CLAUSES,
            cnf_path=cnf_p,
            cnf_sha256=TINY_CNF_SHA,
            lrat_path=lrat_p,
            proof_file=proof_p,
            lean_base_dir=fake_base,
            budget=MonotonicBudget.start(30.0),
            max_memory_mb=1024,
            which_fn=lambda b: f"/bin/{b}",
            measured_runner=_lc_sig,
        )
        assert out_lc_crash.tool_crashed is True and out_lc_crash.resource_exceeded is False
        assert out_lc_crash.failed_tool == "lrat-check" and out_lc_crash.failed_exit_code == sig

    # Lean SIGSEGV (-11) and SIGABRT (-6) -> tool_crashed, NOT resource_exceeded.
    for sig in (-11, -6):
        def _lean_crash(cmd: Sequence[str], rc: int = sig) -> MeasuredCommandResult:
            tool = _command_tool_name(cmd)
            if tool == "lrat-check":
                return MeasuredCommandResult(0, "c VERIFIED\n", "", 1.0, 2.0)
            if tool == "lean" and any(a.endswith(f"{PROOF_MODULE}.lean") for a in cmd):
                return MeasuredCommandResult(rc, "", "Segmentation fault", 25.0, 64.0)
            return MeasuredCommandResult(0, "", "", 1.0, 1.0)

        out_crash = verify_lrat_kernel_bundle(
            problem_key="p:1",
            num_vars=1,
            combined_clauses=TINY_CLAUSES,
            cnf_path=cnf_p,
            cnf_sha256=TINY_CNF_SHA,
            lrat_path=lrat_p,
            proof_file=proof_p,
            lean_base_dir=fake_base,
            budget=MonotonicBudget.start(30.0),
            max_memory_mb=1024,
            which_fn=lambda b: f"/bin/{b}",
            measured_runner=_lean_crash,
        )
        assert out_crash.tool_crashed is True and out_crash.resource_exceeded is False
        assert out_crash.failed_tool == "lean" and out_crash.failed_exit_code == sig

    # Lean output_capped=True -> resource_exceeded, NOT tool_crashed.
    def _lean_cap(cmd: Sequence[str]) -> MeasuredCommandResult:
        tool = _command_tool_name(cmd)
        if tool == "lrat-check":
            return MeasuredCommandResult(0, "c VERIFIED\n", "", 1.0, 2.0)
        if tool == "lean" and any(a.endswith(f"{PROOF_MODULE}.lean") for a in cmd):
            return MeasuredCommandResult(1, "", "stdout cap exceeded", 25.0, 64.0, True)
        return MeasuredCommandResult(0, "", "", 1.0, 1.0)

    out_cap = verify_lrat_kernel_bundle(
        problem_key="p:1",
        num_vars=1,
        combined_clauses=TINY_CLAUSES,
        cnf_path=cnf_p,
        cnf_sha256=TINY_CNF_SHA,
        lrat_path=lrat_p,
        proof_file=proof_p,
        lean_base_dir=fake_base,
        budget=MonotonicBudget.start(30.0),
        max_memory_mb=1024,
        which_fn=lambda b: f"/bin/{b}",
        measured_runner=_lean_cap,
    )
    assert out_cap.resource_exceeded is True and out_cap.tool_crashed is False


def test_producer_cadical_drat_trim_and_bundle_crash_vs_oom(tmp_path: Path) -> None:
    """Producer classifies cadical, drat-trim -L, and bundle kills vs crashes cleanly."""

    def _run_lrat(
        cfg: SatLratKernelConfig,
        *,
        cmd_res: CommandResult | None = None,
        verify_out: LratKernelVerifyOutcome | None = None,
    ) -> SolverResult:
        spec = SatProblemSpec(
            num_vars=1,
            base_clauses=TINY_CLAUSES,
            symmetry_justification="none",
            encoding_bridge_note="test",
            expected_mode="unsat_lrat_kernel",
            lrat_kernel=cfg,
        )
        req = SolverInput(
            run_id="r-prod",
            head_sha=HEAD_SHA,
            problem_key="tiny:unsat",
            statement_summary="tiny",
            work_dir=str(tmp_path / "work"),
            timeout_seconds=30.0,
            max_memory_mb=1024,
            payload_json=spec.model_dump_json(),
        )
        plugin = SatDratSolverPlugin(
            run_cmd=(lambda _c: cmd_res) if cmd_res is not None else None,
            which_fn=lambda b: f"/bin/{b}",
        )
        if verify_out is not None:
            with patch(
                "math_engine.solvers.sat_lrat_producer.verify_lrat_kernel_bundle",
                return_value=verify_out,
            ):
                return plugin.solve(req, budget=MonotonicBudget.start(30.0))
        return plugin.solve(req, budget=MonotonicBudget.start(30.0))

    # cadical resource limit (-9 and output_capped) vs crash (-11).
    for res_obj in (
        CommandResult(-9, "", "Killed", output_capped=False),
        CommandResult(1, "", "stdout cap exceeded", output_capped=True),
    ):
        r = _run_lrat(SatLratKernelConfig(), cmd_res=res_obj)
        assert r.outcome is SolverOutcomeStatus.ERROR
        assert r.trace is not None and r.trace.budget_exhausted is True
        assert r.artifact_hashes["resource_exceeded"] == "true"
        assert r.artifact_hashes["failed_tool"] == "cadical"

    r_cad_crash = _run_lrat(SatLratKernelConfig(), cmd_res=CommandResult(-11, "", ""))
    assert r_cad_crash.outcome is SolverOutcomeStatus.ERROR
    assert r_cad_crash.trace is not None and r_cad_crash.trace.budget_exhausted is False
    assert "resource_exceeded" not in r_cad_crash.artifact_hashes
    assert "failed_stderr_excerpt" not in r_cad_crash.artifact_hashes
    assert r_cad_crash.artifact_hashes["failed_tool"] == "cadical"
    assert r_cad_crash.artifact_hashes["failed_exit_code"] == "-11"

    # drat-trim -L resource limit (-9 and output_capped) vs crash (-11).
    drat_p = tmp_path / "in.drat"
    drat_p.write_text(TINY_DRAT, encoding="utf-8")
    for res_obj in (
        CommandResult(-9, "", "Killed", output_capped=False),
        CommandResult(1, "", "stdout cap exceeded", output_capped=True),
    ):
        r = _run_lrat(SatLratKernelConfig(drat_proof_path=str(drat_p)), cmd_res=res_obj)
        assert r.outcome is SolverOutcomeStatus.ERROR
        assert r.trace is not None and r.trace.budget_exhausted is True
        assert r.artifact_hashes["resource_exceeded"] == "true"
        assert r.artifact_hashes["failed_tool"] == "drat-trim"

    r_dt_crash = _run_lrat(
        SatLratKernelConfig(drat_proof_path=str(drat_p)),
        cmd_res=CommandResult(-11, "", "segv"),
    )
    assert r_dt_crash.outcome is SolverOutcomeStatus.ERROR
    assert r_dt_crash.trace is not None and r_dt_crash.trace.budget_exhausted is False
    assert "resource_exceeded" not in r_dt_crash.artifact_hashes
    assert r_dt_crash.artifact_hashes["failed_tool"] == "drat-trim"

    # verify_lrat_kernel_bundle tool_crashed -> ERROR with budget_exhausted=False.
    r_k_crash = _run_lrat(
        SatLratKernelConfig(lrat_proof_text=TINY_LRAT),
        verify_out=LratKernelVerifyOutcome(
            False,
            False,
            "Kernel LRAT tool crashed in lean (exit=-11)",
            SHA_1,
            SHA_2,
            tool_crashed=True,
            failed_tool="lean",
            failed_exit_code=-11,
            failed_stderr_excerpt="segv",
        ),
    )
    assert r_k_crash.outcome is SolverOutcomeStatus.ERROR
    assert r_k_crash.trace is not None and r_k_crash.trace.budget_exhausted is False
    assert "resource_exceeded" not in r_k_crash.artifact_hashes
    assert r_k_crash.artifact_hashes["failed_tool"] == "lean"
    assert r_k_crash.artifact_hashes["failed_exit_code"] == "-11"


def test_unsat_drat_and_bounded_replay_five_endings(tmp_path: Path) -> None:
    """Exercise all 5 ReceiptReplayOutcome endings on unsat_drat replay and run_bounded_replay."""
    w = tmp_path / "drat_bundle"
    req, _res, rec_p = write_staged_lrat_bundle(
        w,
        with_drat=True,
        receipt_kind="unsat_drat",
        expected_mode="unsat_drat",
    )
    drat_sha = compute_sha256(w / "unsat.drat")
    dt_sha = compute_sha256(w / "drat_trim.stdout.txt")
    pr = PreservedReceipt.model_validate_json(rec_p.read_text(encoding="utf-8")).model_copy(
        update={"proof_sha256": drat_sha, "checker_stdout_sha256": dt_sha}
    )
    rec_p.write_text(pr.model_dump_json(), encoding="utf-8")

    # Direct exhausted budget branch of replay_unsat_drat_trim.
    exp_b = MonotonicBudget(started_monotonic=0.0, budget_seconds=1.0)
    assert replay_unsat_drat_trim(
        w / "problem.cnf", w / "unsat.drat", exp_b, 512
    ).status == "timeout"

    cases: tuple[tuple[MeasuredCommandResult, ReplayStatus], ...] = (
        (MeasuredCommandResult(0, "s VERIFIED\n", "", 5.0, 12.0), "verified"),
        (MeasuredCommandResult(124, "", "timeout", 5.0, 12.0), "timeout"),
        (MeasuredCommandResult(-9, "", "Killed", 5.0, 600.0), "resource_limit"),
        (MeasuredCommandResult(1, "", "stdout cap", 5.0, 12.0, True), "resource_limit"),
        (MeasuredCommandResult(-11, "", "segv", 5.0, 12.0), "error"),
        (MeasuredCommandResult(1, "s NOT VERIFIED\n", "", 5.0, 12.0), "rejected"),
    )
    for measured, expected_status in cases:
        with patch(
            "math_engine.solvers.sat_lrat_lean.run_command_measured",
            return_value=measured,
        ):
            got = verify_sat_drat_receipt(
                rec_p, req, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, MonotonicBudget.start(30.0)
            )
            assert got.status == expected_status

    # run_bounded_replay resource_limit (SIGKILL / output_capped) and error (SIGSEGV).
    for fake_rc, fake_cap, exp_st in (
        (-9, False, "resource_limit"),
        (1, True, "resource_limit"),
        (-11, False, "error"),
    ):
        with patch(
            "math_engine.solvers.receipt_verify_workers._run_process_group_bounded_detailed",
            return_value=(fake_rc, b"", b"err", fake_cap),
        ):
            rep = run_bounded_replay(
                "sat_model", w / "problem.cnf", w / "solver_input_payload.json",
                MonotonicBudget.start(10.0), 512,
            )
            assert rep.status == exp_st


def test_production_good_replay_killed_and_crashed_preserve_producer_telemetry(
    tmp_path: Path,
) -> None:
    """Producer VERIFIED + replay killed/crashed preserves producer telemetry beside replay_*."""
    cnf_rel = Path("cases/c.cnf")
    drat_rel = Path("cases/c.drat")
    (tmp_path / "cases").mkdir()
    (tmp_path / cnf_rel).write_text(TINY_CNF, encoding="utf-8")
    (tmp_path / drat_rel).write_text(TINY_DRAT, encoding="utf-8")

    # 1. Direct validate_dispatched_result: producer verified, replay killed (-9) and crashed (-11).
    work = tmp_path / "val_work"
    req, base_res, _rec_p = write_staged_lrat_bundle(work, with_drat=True)
    prod_hashes = {
        "lrat_bytes": "12", "lrat_lines": "1", "lrat_actions": "1",
        "lean_elab_wall_ms": "111.0", "lean_elab_peak_rss_mb": "400.0",
        "max_observed_rss_mb": "400.0",
    }
    res_prod = base_res.model_copy(update={"artifact_hashes": prod_hashes})

    oom_replay = ReceiptReplayOutcome.resource_limit(
        "Kernel LRAT resource limit exceeded in lean (exit=-9)",
        failure_metadata={
            "resource_exceeded": "true", "failed_tool": "lean", "failed_exit_code": "-9",
            "failed_stderr_excerpt": "Killed", "lean_elab_wall_ms": "999.0",
            "lean_elab_peak_rss_mb": "8192.0", "max_observed_rss_mb": "8192.0",
        },
    )
    reg_oom = SolverRegistry(
        (SolverRegistration(SatDratSolverPlugin(), ReceiptReplay(verify=lambda *_a: oom_replay)),)
    )
    checked_oom = validate_dispatched_result(
        res_prod, req=req, expected_solver_id="sat_drat_symmetry",
        expected_family=SolverFamily.SAT_DRAT_SYMMETRY, expected_host="local",
        require_host_match=False, budget=MonotonicBudget.start(30.0), registry=reg_oom,
    )
    assert checked_oom.outcome is SolverOutcomeStatus.ERROR
    assert not checked_oom.independently_verified and checked_oom.verified_receipt_path is None
    assert checked_oom.trace is not None and checked_oom.trace.budget_exhausted is True
    # Producer telemetry untouched, replay telemetry stored side by side under replay_*.
    assert checked_oom.artifact_hashes["lean_elab_wall_ms"] == "111.0"
    assert checked_oom.artifact_hashes["lean_elab_peak_rss_mb"] == "400.0"
    assert checked_oom.artifact_hashes["max_observed_rss_mb"] == "400.0"
    assert checked_oom.artifact_hashes["replay_resource_exceeded"] == "true"
    assert checked_oom.artifact_hashes["replay_failed_tool"] == "lean"
    assert checked_oom.artifact_hashes["replay_failed_exit_code"] == "-9"
    assert checked_oom.artifact_hashes["replay_lean_elab_peak_rss_mb"] == "8192.0"

    crash_replay = ReceiptReplayOutcome.error(
        "Kernel LRAT tool crashed in lean (exit=-11)",
        failure_metadata={
            "failed_tool": "lean", "failed_exit_code": "-11",
            "failed_stderr_excerpt": "Segmentation fault",
        },
    )
    reg_crash = SolverRegistry(
        (SolverRegistration(SatDratSolverPlugin(), ReceiptReplay(verify=lambda *_a: crash_replay)),)
    )
    checked_crash = validate_dispatched_result(
        res_prod, req=req, expected_solver_id="sat_drat_symmetry",
        expected_family=SolverFamily.SAT_DRAT_SYMMETRY, expected_host="local",
        require_host_match=False, budget=MonotonicBudget.start(30.0), registry=reg_crash,
    )
    assert checked_crash.outcome is SolverOutcomeStatus.ERROR
    assert checked_crash.trace is not None and checked_crash.trace.budget_exhausted is False
    assert "replay_resource_exceeded" not in checked_crash.artifact_hashes
    assert checked_crash.artifact_hashes["lean_elab_wall_ms"] == "111.0"
    assert checked_crash.artifact_hashes["replay_failed_tool"] == "lean"
    assert checked_crash.artifact_hashes["replay_failed_exit_code"] == "-11"

    # Producer verified, replay returns verified, but wall budget exhausted right after replay.
    def _slow_ok_verify(
        _rf: Path, _rq: SolverInput, _cs: ClaimScope, _b: MonotonicBudget
    ) -> ReceiptReplayOutcome:
        time.sleep(0.03)
        return ReceiptReplayOutcome.verified_ok("ok")

    reg_ok = SolverRegistry(
        (SolverRegistration(SatDratSolverPlugin(), ReceiptReplay(verify=_slow_ok_verify)),)
    )
    checked_post_to = validate_dispatched_result(
        res_prod, req=req, expected_solver_id="sat_drat_symmetry",
        expected_family=SolverFamily.SAT_DRAT_SYMMETRY, expected_host="local",
        require_host_match=False, budget=MonotonicBudget.start(0.015), registry=reg_ok,
    )
    assert checked_post_to.outcome is SolverOutcomeStatus.TIMEOUT
    assert checked_post_to.trace is not None and checked_post_to.trace.budget_exhausted is True


def test_all_registered_solvers_five_replay_endings_one_acceptance_door(tmp_path: Path) -> None:
    """Every solver in build_default_solver_registry() accepts ONLY verified across 5 endings."""
    default_regs = build_default_solver_registry().registrations()
    assert default_regs
    endings: tuple[tuple[ReceiptReplayOutcome, SolverOutcomeStatus, bool, bool], ...] = (
        (ReceiptReplayOutcome.verified_ok("ok"), SolverOutcomeStatus.VERIFIED, True, False),
        (ReceiptReplayOutcome.timeout("to"), SolverOutcomeStatus.TIMEOUT, False, True),
        (
            ReceiptReplayOutcome.resource_limit("oom", failure_metadata={"failed_tool": "t"}),
            SolverOutcomeStatus.ERROR,
            False,
            True,
        ),
        (
            ReceiptReplayOutcome.error("crash", failure_metadata={"failed_tool": "t"}),
            SolverOutcomeStatus.ERROR,
            False,
            False,
        ),
        (ReceiptReplayOutcome.rejected("bad"), SolverOutcomeStatus.REJECTED, False, False),
    )
    for reg in default_regs:
        sid = reg.plugin.spec.solver_id
        work = tmp_path / sid
        work.mkdir()
        payload = '{"synthetic": true}'
        (work / "solver_input_payload.json").write_text(payload, encoding="utf-8")
        rec_p = work / "receipt.json"
        rec_p.write_text('{"verified": true}\n', encoding="utf-8")
        req = SolverInput(
            run_id="r-door",
            head_sha=HEAD_SHA,
            problem_key=f"synth:{sid}",
            statement_summary="door test",
            work_dir=str(work),
            timeout_seconds=10.0,
            payload_json=payload,
        )
        res = SolverResult(
            solver_id=sid,
            family=reg.plugin.spec.family,
            capability=reg.plugin.spec.capability,
            problem_key=req.problem_key,
            run_id=req.run_id,
            head_sha=HEAD_SHA,
            payload_sha256=compute_payload_sha256(payload),
            outcome=SolverOutcomeStatus.VERIFIED,
            claim_scope=ClaimScope.FINITE_WITNESS,
            producer_claimed_hit=True,
            independently_verified=True,
            verified_receipt_path=str(rec_p),
            receipt_sha256=compute_sha256(rec_p),
            detail="self-asserted",
        )
        for rep_outcome, exp_status, exp_verified, exp_exhausted in endings:
            def _const_verify(
                _rf: Path,
                _rq: SolverInput,
                _cs: ClaimScope,
                _b: MonotonicBudget,
                o: ReceiptReplayOutcome = rep_outcome,
            ) -> ReceiptReplayOutcome:
                return o

            synth_reg = SolverRegistry(
                (
                    SolverRegistration(
                        reg.plugin,
                        ReceiptReplay(verify=_const_verify, modes=reg.replay.modes),
                    ),
                )
            )
            checked = validate_dispatched_result(
                res,
                req=req,
                expected_solver_id=sid,
                expected_family=reg.plugin.spec.family,
                expected_host="local",
                require_host_match=False,
                budget=MonotonicBudget.start(10.0),
                registry=synth_reg,
            )
            assert checked.outcome is exp_status, f"{sid} {rep_outcome.status}"
            assert checked.independently_verified is exp_verified
            assert checked.trace is not None and checked.trace.budget_exhausted is exp_exhausted
            if rep_outcome.status == "resource_limit":
                assert checked.artifact_hashes["replay_resource_exceeded"] == "true"
            else:
                assert "replay_resource_exceeded" not in checked.artifact_hashes


def test_atomic_publish_rollback_error_tries_every_step_and_preserves_backup(
    tmp_path: Path,
) -> None:
    """Partial rollback tries every remaining step, keeps backup_dir, and is not an OSError."""
    stage = tmp_path / "stage"
    stage.mkdir()
    (stage / "a.txt").write_text("new-a", encoding="utf-8")
    (stage / "b.txt").write_text("new-b", encoding="utf-8")
    (stage / "c.txt").write_text("new-c", encoding="utf-8")
    dst = tmp_path / "dst"
    dst.mkdir()
    (dst / "a.txt").write_text("old-a", encoding="utf-8")
    (dst / "b.txt").write_text("old-b", encoding="utf-8")

    def _fail_c(src: Path, target: Path) -> None:
        if target.name == "c.txt":
            raise OSError("disk full on c")
        os.replace(src, target)

    def _fail_restore_b(src: Path, target: Path) -> None:
        if target.name == "b.txt":
            raise OSError("cannot restore b")
        os.replace(src, target)

    with pytest.raises(AtomicPublishRollbackError) as exc_info:
        atomic_publish_bundle(
            stage,
            dst,
            ("a.txt", "b.txt", "c.txt"),
            replace_fn=_fail_c,
            rollback_replace_fn=_fail_restore_b,
        )
    err = exc_info.value
    assert not isinstance(err, OSError)
    assert str(err.backup_dir) in str(err)
    # b.txt restore failed, yet a.txt WAS still restored (rollback tried every remaining step).
    assert (dst / "a.txt").read_text(encoding="utf-8") == "old-a"
    assert err.backup_dir.is_dir()
    assert (err.backup_dir / "b.txt").read_text(encoding="utf-8") == "old-b"

    # Cover rollback unlink/rmdir error paths too (temp file, new file, created subdir).
    st2 = tmp_path / "st2"
    (st2 / "sub").mkdir(parents=True)
    (st2 / "a.txt").write_text("1", encoding="utf-8")
    (st2 / "b.txt").write_text("2", encoding="utf-8")
    (st2 / "sub" / "s.txt").write_text("3", encoding="utf-8")
    dst2 = tmp_path / "dst2"
    dst2.mkdir()

    def _fail_b2(src: Path, target: Path) -> None:
        if target.name == "b.txt":
            raise OSError("fail b2")
        os.replace(src, target)

    real_unlink = Path.unlink
    real_rmdir = Path.rmdir

    def _flaky_unlink(self: Path, missing_ok: bool = False) -> None:
        if self.name in {"a.txt", "s.txt"} or self.name.endswith(".tmp"):
            raise OSError(f"cannot unlink {self.name}")
        real_unlink(self, missing_ok=missing_ok)

    def _flaky_rmdir(self: Path) -> None:
        if self.name == "sub":
            raise OSError("cannot rmdir sub")
        real_rmdir(self)

    with (
        patch.object(Path, "unlink", _flaky_unlink),
        patch.object(Path, "rmdir", _flaky_rmdir),
        pytest.raises(AtomicPublishRollbackError, match=r"unlink temp.*unlink new.*rmdir sub"),
    ):
        atomic_publish_bundle(
            st2, dst2, ("a.txt", "b.txt"), subdirs=(("sub", ("s.txt",)),), replace_fn=_fail_b2
        )

    # SatDratSolverPlugin.solve MUST NOT catch AtomicPublishRollbackError as "rolled back cleanly".
    spec = SatProblemSpec(
        num_vars=1,
        base_clauses=TINY_CLAUSES,
        symmetry_justification="none",
        encoding_bridge_note="test",
        expected_mode="unsat_lrat_kernel",
        lrat_kernel=SatLratKernelConfig(lrat_proof_text=TINY_LRAT),
    )
    req = SolverInput(
        run_id="r-rb",
        head_sha=HEAD_SHA,
        problem_key="tiny:unsat",
        statement_summary="tiny",
        work_dir=str(tmp_path / "plug_work"),
        timeout_seconds=30.0,
        payload_json=spec.model_dump_json(),
    )
    with (
        patch(
            "math_engine.solvers.sat_lrat_producer.verify_lrat_kernel_bundle",
            return_value=LratKernelVerifyOutcome(
                True,
                False,
                "ok",
                SHA_1,
                SHA_2,
                1.0,
                1.0,
                1.0,
                1.0,
                1.0,
                1.0,
                _fake_lean_report(stmt_sha=SHA_1, proof_sha=SHA_2),
            ),
        ),
        patch(
            "math_engine.solvers.sat_drat.atomic_publish_bundle",
            side_effect=AtomicPublishRollbackError(
                cause=OSError("disk full"),
                rollback_errors=("b.txt: err",),
                backup_dir=tmp_path / "kept_backup",
            ),
        ),
        pytest.raises(AtomicPublishRollbackError, match="rollback was incomplete"),
    ):
        SatDratSolverPlugin(which_fn=lambda b: f"/bin/{b}").solve(
            req, budget=MonotonicBudget.start(30.0)
        )


def test_exact_second_kernel_dir_guards(tmp_path: Path) -> None:
    """Exact SECOND_KERNEL_LRAT_DIR requirement refuses '.', sibling dirs, and missing dir."""
    w4 = tmp_path / "sk_dir_check"
    write_staged_lrat_bundle(w4, with_drat=False)
    rep4 = SharedLeanVerificationReport.model_validate_json(
        (w4 / "lrat_lean_verification_report.json").read_text(encoding="utf-8")
    )
    assert rep4.dual_kernel_receipt is not None
    for bad_dir in (".", "other_dir", ""):
        bad_rep = rep4.model_copy(
            update={
                "dual_kernel_receipt": rep4.dual_kernel_receipt.model_copy(
                    update={"retained_artifact_dir": bad_dir}
                )
            }
        )
        ok_d, msg_d = verify_retained_second_kernel_files(w4, bad_rep)
        assert not ok_d and SECOND_KERNEL_LRAT_DIR in msg_d
    ok_miss, msg_miss = verify_retained_second_kernel_files(tmp_path / "no_sk_dir", rep4)
    assert not ok_miss and "missing or symlink" in msg_miss
