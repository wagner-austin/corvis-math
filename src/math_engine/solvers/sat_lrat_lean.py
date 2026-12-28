"""Dual-kernel LRAT verification via `lrat-check`, Lean 4.33.1 (`decide +kernel`), `nanoda_bin`."""

from __future__ import annotations

import hashlib
import shutil
import tempfile
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import TypedDict

from erdos_verifier.lock import compute_sha256, create_statement_lock
from erdos_verifier.sat_verify import CommandResult
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.adapters.lean_verifier import verify_shared_lean_proof
from math_engine.adapters.second_kernel import WhichFn
from math_engine.solvers.contracts import (
    MAX_CHILD_STREAM_BYTES,
    MAX_LEAN4EXPORT_STDOUT_BYTES,
    MonotonicBudget,
    is_lean4export_command,
)
from math_engine.solvers.registration import ReceiptReplayOutcome
from math_engine.solvers.sat_lrat_models import (
    format_stderr_excerpt,
    has_exact_marker_line,
    is_resource_limit_failure,
    is_tool_crash_failure,
    verify_retained_second_kernel_files,
)
from math_engine.solvers.sat_lrat_parse import (
    PROOF_DECLARATION,
    PROOF_MODULE,
    REQUIRED_KERNEL_LRAT_BINARIES,
    STATEMENT_MODULE,
    STATEMENT_PROP,
    MeasuredCommandResult,
    MeasuredRunner,
    check_required_binaries,
    render_cnf_statement_lean,
    run_command_measured,
)


class _LratMetrics(TypedDict):
    lean_elab_wall_ms: float
    lean_elab_peak_rss_mb: float
    leanchecker_wall_ms: float
    lean4export_wall_ms: float
    nanoda_wall_ms: float
    nanoda_peak_rss_mb: float
    max_observed_rss_mb: float


@dataclass(frozen=True)
class LratKernelVerifyOutcome:
    """Result of verifying a CNF + LRAT + Lean proof through lrat-check, Lean, and nanoda_bin."""

    ok: bool
    timed_out: bool
    detail: str
    statement_sha256: str
    proof_sha256: str
    lean_elab_wall_ms: float = 0.0
    lean_elab_peak_rss_mb: float = 0.0
    leanchecker_wall_ms: float = 0.0
    lean4export_wall_ms: float = 0.0
    nanoda_wall_ms: float = 0.0
    nanoda_peak_rss_mb: float = 0.0
    report: SharedLeanVerificationReport | None = None
    resource_exceeded: bool = False
    tool_crashed: bool = False
    max_observed_rss_mb: float = 0.0
    failed_tool: str | None = None
    failed_exit_code: int | None = None
    failed_stderr_excerpt: str | None = None


def _command_tool_name(cmd: Sequence[str]) -> str:
    idx = 0
    if cmd and Path(cmd[0]).name == "env":
        idx = 1
        while idx < len(cmd) and "=" in cmd[idx] and not cmd[idx].startswith("-"):
            idx += 1
    if idx >= len(cmd):
        return ""
    if (
        idx + 2 < len(cmd)
        and cmd[idx + 1] == "-m"
        and cmd[idx + 2] == "erdos_verifier.lean_frontend"
    ):
        return "lean"
    return Path(cmd[idx]).name


def lrat_outcome_telemetry(outcome: LratKernelVerifyOutcome) -> dict[str, str]:
    """Serialize wall/RSS timings and failure diagnostics of an LRAT verify outcome."""
    meta: dict[str, str] = {
        "lean_elab_wall_ms": str(outcome.lean_elab_wall_ms),
        "lean_elab_peak_rss_mb": str(outcome.lean_elab_peak_rss_mb),
        "leanchecker_wall_ms": str(outcome.leanchecker_wall_ms),
        "lean4export_wall_ms": str(outcome.lean4export_wall_ms),
        "nanoda_wall_ms": str(outcome.nanoda_wall_ms),
        "nanoda_peak_rss_mb": str(outcome.nanoda_peak_rss_mb),
        "max_observed_rss_mb": str(outcome.max_observed_rss_mb),
    }
    if outcome.resource_exceeded:
        meta["resource_exceeded"] = "true"
    if outcome.failed_tool is not None:
        meta["failed_tool"] = outcome.failed_tool
    if outcome.failed_exit_code is not None:
        meta["failed_exit_code"] = str(outcome.failed_exit_code)
    if outcome.failed_stderr_excerpt is not None:
        meta["failed_stderr_excerpt"] = outcome.failed_stderr_excerpt
    return meta


def replay_unsat_drat_trim(
    cnf_file: Path, proof_file: Path, budget: MonotonicBudget, max_memory_mb: int
) -> ReceiptReplayOutcome:
    """Replay `drat-trim` on a retained UNSAT DRAT proof using the shared ending predicates."""
    rem = budget.remaining()
    if rem <= 0.0:
        return ReceiptReplayOutcome.timeout(
            "Combined wall-time budget exhausted before drat-trim replay"
        )
    dt_res = run_command_measured(
        ["drat-trim", str(cnf_file), str(proof_file)],
        timeout_seconds=rem,
        max_memory_mb=max_memory_mb,
    )
    dt_meta: dict[str, str] = {
        "failed_tool": "drat-trim",
        "failed_exit_code": str(dt_res.exit_code),
        "max_observed_rss_mb": str(dt_res.peak_rss_mb),
    }
    dt_exc = format_stderr_excerpt(dt_res.stderr, dt_res.stdout)
    if dt_exc is not None:
        dt_meta["failed_stderr_excerpt"] = dt_exc
    if dt_res.exit_code == 124 or budget.exhausted():
        return ReceiptReplayOutcome.timeout(
            "Independent drat-trim replay exceeded combined wall-time budget",
            failure_metadata=dt_meta,
        )
    if is_resource_limit_failure(
        dt_res.exit_code,
        dt_res.stderr,
        dt_res.peak_rss_mb,
        max_memory_mb,
        output_capped=dt_res.output_capped,
    ):
        dt_meta["resource_exceeded"] = "true"
        return ReceiptReplayOutcome.resource_limit(
            f"Independent drat-trim replay hit resource limit (exit={dt_res.exit_code})",
            failure_metadata=dt_meta,
        )
    if is_tool_crash_failure(dt_res.exit_code):
        return ReceiptReplayOutcome.error(
            f"Independent drat-trim replay crashed on signal (exit={dt_res.exit_code})",
            failure_metadata=dt_meta,
        )
    if dt_res.exit_code != 0 or not has_exact_marker_line(dt_res.stdout, "s VERIFIED"):
        return ReceiptReplayOutcome.rejected(
            f"Independent drat-trim replay rejected UNSAT proof (rc={dt_res.exit_code})",
            failure_metadata=dt_meta,
        )
    return ReceiptReplayOutcome.verified_ok(
        "Independently replayed drat-trim ('s VERIFIED') against requested CNF"
    )


def verify_lrat_kernel_bundle(
    *,
    problem_key: str,
    num_vars: int,
    combined_clauses: tuple[tuple[int, ...], ...],
    cnf_path: Path,
    cnf_sha256: str,
    lrat_path: Path,
    proof_file: Path,
    lean_base_dir: Path,
    budget: MonotonicBudget,
    max_memory_mb: int,
    second_kernel_artifact_dir: Path | None = None,
    which_fn: WhichFn = shutil.which,
    measured_runner: MeasuredRunner | None = None,
) -> LratKernelVerifyOutcome:
    """Verify CNF + LRAT + Lean proof through `lrat-check`, Lean 4.33.1, and `nanoda_bin`."""
    stmt_src = render_cnf_statement_lean(num_vars, combined_clauses, cnf_sha256=cnf_sha256)
    stmt_sha = hashlib.sha256(stmt_src.encode("utf-8")).hexdigest()
    proof_sha = compute_sha256(proof_file) if proof_file.is_file() else "0" * 64

    missing_msg = check_required_binaries(REQUIRED_KERNEL_LRAT_BINARIES, which_fn=which_fn)
    if missing_msg is not None:
        return LratKernelVerifyOutcome(
            ok=False,
            timed_out=False,
            detail=missing_msg,
            statement_sha256=stmt_sha,
            proof_sha256=proof_sha,
        )

    def _run(cmd: Sequence[str], *, apply_rlimit_as: bool = True) -> MeasuredCommandResult:
        if measured_runner is not None:
            return measured_runner(cmd)
        out_cap = (
            MAX_LEAN4EXPORT_STDOUT_BYTES if is_lean4export_command(cmd) else MAX_CHILD_STREAM_BYTES
        )
        return run_command_measured(
            cmd,
            timeout_seconds=budget.remaining(),
            max_memory_mb=max_memory_mb if apply_rlimit_as else None,
            max_stdout_bytes=out_cap,
        )

    if budget.exhausted():
        return LratKernelVerifyOutcome(
            ok=False,
            timed_out=True,
            detail="Wall budget exhausted before lrat-check",
            statement_sha256=stmt_sha,
            proof_sha256=proof_sha,
            failed_tool="lrat-check",
            failed_exit_code=124,
        )
    lc_res = _run(["lrat-check", str(cnf_path), str(lrat_path)])
    lc_excerpt = format_stderr_excerpt(lc_res.stderr, lc_res.stdout)
    if lc_res.exit_code == 124 or budget.exhausted():
        return LratKernelVerifyOutcome(
            ok=False,
            timed_out=True,
            detail="lrat-check exceeded wall-time budget",
            statement_sha256=stmt_sha,
            proof_sha256=proof_sha,
            max_observed_rss_mb=lc_res.peak_rss_mb,
            failed_tool="lrat-check",
            failed_exit_code=lc_res.exit_code,
            failed_stderr_excerpt=lc_excerpt,
        )
    if is_resource_limit_failure(
        lc_res.exit_code,
        lc_res.stderr,
        lc_res.peak_rss_mb,
        max_memory_mb,
        output_capped=lc_res.output_capped,
    ):
        return LratKernelVerifyOutcome(
            ok=False,
            timed_out=False,
            detail=(
                f"lrat-check exceeded memory limit "
                f"(exit={lc_res.exit_code}, peak_rss_mb={lc_res.peak_rss_mb:.1f}, "
                f"max_memory_mb={max_memory_mb})"
            ),
            statement_sha256=stmt_sha,
            proof_sha256=proof_sha,
            resource_exceeded=True,
            max_observed_rss_mb=lc_res.peak_rss_mb,
            failed_tool="lrat-check",
            failed_exit_code=lc_res.exit_code,
            failed_stderr_excerpt=lc_excerpt,
        )
    if is_tool_crash_failure(lc_res.exit_code):
        return LratKernelVerifyOutcome(
            ok=False,
            timed_out=False,
            detail=f"lrat-check crashed on signal (exit={lc_res.exit_code}): {lc_excerpt or ''}",
            statement_sha256=stmt_sha,
            proof_sha256=proof_sha,
            tool_crashed=True,
            max_observed_rss_mb=lc_res.peak_rss_mb,
            failed_tool="lrat-check",
            failed_exit_code=lc_res.exit_code,
            failed_stderr_excerpt=lc_excerpt,
        )
    if lc_res.exit_code != 0 or not has_exact_marker_line(lc_res.stdout, "c VERIFIED"):
        err_snip = lc_excerpt or ""
        return LratKernelVerifyOutcome(
            ok=False,
            timed_out=False,
            detail=f"lrat-check rejected LRAT certificate (exit={lc_res.exit_code}): {err_snip}",
            statement_sha256=stmt_sha,
            proof_sha256=proof_sha,
            max_observed_rss_mb=lc_res.peak_rss_mb,
            failed_tool="lrat-check",
            failed_exit_code=lc_res.exit_code,
            failed_stderr_excerpt=lc_excerpt,
        )

    toolchain_path = lean_base_dir / "lean-toolchain"
    manifest_path = lean_base_dir / "lake-manifest.json"
    if not toolchain_path.is_file() or not manifest_path.is_file():
        return LratKernelVerifyOutcome(
            ok=False,
            timed_out=False,
            detail=f"Lean base missing toolchain or manifest: {lean_base_dir}",
            statement_sha256=stmt_sha,
            proof_sha256=proof_sha,
            max_observed_rss_mb=lc_res.peak_rss_mb,
        )

    metrics: _LratMetrics = {
        "lean_elab_wall_ms": 0.0,
        "lean_elab_peak_rss_mb": 0.0,
        "leanchecker_wall_ms": 0.0,
        "lean4export_wall_ms": 0.0,
        "nanoda_wall_ms": 0.0,
        "nanoda_peak_rss_mb": 0.0,
        "max_observed_rss_mb": lc_res.peak_rss_mb,
    }
    cmd_timed_out = False
    resource_exceeded = False
    tool_crashed = False
    failed_tool: str | None = None
    failed_exit_code: int | None = None
    failed_stderr_excerpt: str | None = None

    def _recording_cmd_runner(cmd: Sequence[str]) -> CommandResult:
        nonlocal cmd_timed_out, resource_exceeded, tool_crashed
        nonlocal failed_tool, failed_exit_code, failed_stderr_excerpt
        # Lean/nanoda mmap large virtual regions (.olean + thread stacks); container cgroups
        # enforce physical RAM, and we check peak child RSS against max_memory_mb after each step.
        m = _run(cmd, apply_rlimit_as=False)
        tool = _command_tool_name(cmd)
        if m.peak_rss_mb > metrics["max_observed_rss_mb"]:
            metrics["max_observed_rss_mb"] = m.peak_rss_mb
        if tool == "lean" and any(arg.endswith(f"{PROOF_MODULE}.lean") for arg in cmd):
            metrics["lean_elab_wall_ms"] = m.wall_ms
            metrics["lean_elab_peak_rss_mb"] = m.peak_rss_mb
        elif tool == "leanchecker":
            metrics["leanchecker_wall_ms"] = m.wall_ms
        elif tool == "lean4export":
            metrics["lean4export_wall_ms"] = m.wall_ms
        elif tool == "nanoda_bin":
            metrics["nanoda_wall_ms"] = m.wall_ms
            metrics["nanoda_peak_rss_mb"] = m.peak_rss_mb

        is_res_fail = is_resource_limit_failure(
            m.exit_code,
            m.stderr,
            m.peak_rss_mb,
            max_memory_mb,
            output_capped=m.output_capped,
            stdout=m.stdout,
            tool=tool,
        )
        if m.exit_code == 124:
            cmd_timed_out = True
        elif is_res_fail:
            resource_exceeded = True
        elif is_tool_crash_failure(m.exit_code):
            tool_crashed = True
        if (m.exit_code != 0 or is_res_fail) and failed_tool is None:
            failed_tool = tool
            failed_exit_code = m.exit_code
            failed_stderr_excerpt = format_stderr_excerpt(m.stderr, m.stdout)
        return CommandResult(
            exit_code=m.exit_code,
            stdout=m.stdout,
            stderr=m.stderr,
            output_capped=m.output_capped,
        )

    with tempfile.TemporaryDirectory(prefix="lrat-kernel-stmt-") as tmp:
        stmt_dir = Path(tmp)
        (stmt_dir / f"{STATEMENT_MODULE}.lean").write_text(stmt_src, encoding="utf-8")
        lock = create_statement_lock(
            root_dir=stmt_dir,
            problem_id=problem_key,
            variant="unsat_lrat_kernel",
            canonical_module=STATEMENT_MODULE,
            canonical_prop=STATEMENT_PROP,
            lean_toolchain=toolchain_path.read_text(encoding="utf-8").strip(),
            lake_manifest_sha256=compute_sha256(manifest_path),
            relative_paths=(f"{STATEMENT_MODULE}.lean",),
            primary_source_url="local://sat-lrat-kernel",
            primary_source_locator=f"cnf_sha256:{cnf_sha256}",
        )
        rep = verify_shared_lean_proof(
            lock=lock,
            statement_root=stmt_dir,
            proof_file=proof_file,
            proof_module=PROOF_MODULE,
            proof_declaration=PROOF_DECLARATION,
            lean_base_dir=lean_base_dir,
            run_cmd=_recording_cmd_runner,
            second_kernel_artifact_dir=second_kernel_artifact_dir,
        )

    if cmd_timed_out or budget.exhausted():
        return LratKernelVerifyOutcome(
            ok=False,
            timed_out=True,
            detail="Kernel LRAT Lean/nanoda verification exceeded wall-time budget",
            statement_sha256=stmt_sha,
            proof_sha256=proof_sha,
            report=rep,
            failed_tool=failed_tool,
            failed_exit_code=failed_exit_code,
            failed_stderr_excerpt=failed_stderr_excerpt,
            **metrics,
        )
    if resource_exceeded:
        return LratKernelVerifyOutcome(
            ok=False,
            timed_out=False,
            detail=(
                f"Kernel LRAT resource limit exceeded in {failed_tool or 'lean'} "
                f"(exit={failed_exit_code}, peak_rss_mb={metrics['max_observed_rss_mb']:.1f}, "
                f"max_memory_mb={max_memory_mb})"
            ),
            statement_sha256=stmt_sha,
            proof_sha256=proof_sha,
            report=rep,
            resource_exceeded=True,
            failed_tool=failed_tool,
            failed_exit_code=failed_exit_code,
            failed_stderr_excerpt=failed_stderr_excerpt,
            **metrics,
        )
    if tool_crashed:
        return LratKernelVerifyOutcome(
            ok=False,
            timed_out=False,
            detail=(
                f"Kernel LRAT tool crashed in {failed_tool or 'lean'} "
                f"(exit={failed_exit_code})"
            ),
            statement_sha256=stmt_sha,
            proof_sha256=proof_sha,
            report=rep,
            tool_crashed=True,
            failed_tool=failed_tool,
            failed_exit_code=failed_exit_code,
            failed_stderr_excerpt=failed_stderr_excerpt,
            **metrics,
        )
    if (
        not rep.passed
        or not rep.lock_verified
        or not rep.all_owned_expr_passed
        or not rep.stock_replay_passed
        or rep.axiom_check is None
        or not rep.axiom_check.passed
        or rep.dual_kernel_receipt is None
        or not rep.dual_kernel_receipt.dual_kernel_certified
    ):
        reason = rep.failure_reason or "DUAL_KERNEL_UNCERTIFIED"
        extra = (
            f" (tool={failed_tool}, exit={failed_exit_code})"
            if failed_tool is not None
            else ""
        )
        return LratKernelVerifyOutcome(
            ok=False,
            timed_out=False,
            detail=f"Kernel LRAT Lean/nanoda verification rejected: {reason}{extra}",
            statement_sha256=stmt_sha,
            proof_sha256=proof_sha,
            report=rep,
            failed_tool=failed_tool,
            failed_exit_code=failed_exit_code,
            failed_stderr_excerpt=failed_stderr_excerpt,
            **metrics,
        )
    if second_kernel_artifact_dir is not None:
        ok_sk, sk_msg = verify_retained_second_kernel_files(
            second_kernel_artifact_dir.parent, rep
        )
        if not ok_sk:
            return LratKernelVerifyOutcome(
                ok=False,
                timed_out=False,
                detail=f"Kernel LRAT retained second-kernel check failed: {sk_msg}",
                statement_sha256=stmt_sha,
                proof_sha256=proof_sha,
                report=rep,
                **metrics,
            )
    return LratKernelVerifyOutcome(
        ok=True,
        timed_out=False,
        detail=(
            f"Kernel-checked LRAT theorem verified by Lean 4.33.1 "
            f"(axioms={list(rep.axiom_check.axioms)}) + leanchecker + nanoda_bin"
        ),
        statement_sha256=stmt_sha,
        proof_sha256=proof_sha,
        report=rep,
        **metrics,
    )
