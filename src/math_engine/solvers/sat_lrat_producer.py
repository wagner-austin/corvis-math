"""Producer-side LRAT generation and kernel-checked Lean/nanoda staging for `sat_drat_symmetry`."""

from __future__ import annotations

import shutil
from dataclasses import dataclass
from pathlib import Path

from erdos_verifier.lock import compute_sha256
from erdos_verifier.sat_verify import CommandRunner
from math_engine.adapters.second_kernel import WhichFn
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.solvers.contracts import MonotonicBudget, SolverInput, SolverOutcomeStatus
from math_engine.solvers.sat_lrat_lean import (
    lrat_outcome_telemetry,
    verify_lrat_kernel_bundle,
)
from math_engine.solvers.sat_lrat_models import (
    SatLratKernelConfig,
    SatLratKernelReceipt,
    format_stderr_excerpt,
    has_exact_marker_line,
    is_resource_limit_failure,
    is_tool_crash_failure,
)
from math_engine.solvers.sat_lrat_parse import (
    PROOF_MODULE,
    SECOND_KERNEL_LRAT_DIR,
    STATEMENT_MODULE,
    LratReceiptProofStrategy,
    MeasuredRunner,
    build_cadical_drat_cmd,
    check_required_binaries,
    parse_and_compact_lrat,
    render_cnf_statement_lean,
    render_lrat_proof_lean,
)
from math_engine.telemetry import TraceCollector


@dataclass(frozen=True)
class LratProducerOutcome:
    """Result of the `unsat_lrat_kernel` staging pass prior to atomic bundle publication."""

    ok: bool
    outcome_status: SolverOutcomeStatus
    claimed: bool
    exhausted: bool
    detail: str
    publish_names: tuple[str, ...]
    extra_hashes: dict[str, str]
    second_kernel_dir_name: str | None = None
    second_kernel_files: tuple[str, ...] = ()


def _copy_regular_input(src_raw: str, dst: Path, label: str) -> tuple[bool, str]:
    src = Path(src_raw)
    if src.is_symlink() or not src.is_file():
        return False, f"{label} missing or symlink: {src_raw!r}"
    shutil.copyfile(src, dst)
    return True, "ok"


def _tool_failure_outcome(
    *,
    tool: str,
    exit_code: int,
    excerpt: str | None,
    status: SolverOutcomeStatus,
    claimed: bool,
    exhausted: bool,
    detail: str,
    extra_hashes: dict[str, str],
    resource_exceeded: bool = False,
) -> LratProducerOutcome:
    if resource_exceeded:
        extra_hashes["resource_exceeded"] = "true"
    extra_hashes["failed_tool"] = tool
    extra_hashes["failed_exit_code"] = str(exit_code)
    if excerpt is not None:
        extra_hashes["failed_stderr_excerpt"] = excerpt
    return LratProducerOutcome(
        ok=False,
        outcome_status=status,
        claimed=claimed,
        exhausted=exhausted,
        detail=detail,
        publish_names=(),
        extra_hashes=extra_hashes,
    )


def stage_unsat_lrat_kernel_bundle(
    *,
    req: SolverInput,
    stage: Path,
    cnf_path: Path,
    combined_cnf_sha: str,
    num_vars: int,
    combined_clauses: tuple[tuple[int, ...], ...],
    config: SatLratKernelConfig,
    runtime_digest: str | None,
    budget: MonotonicBudget,
    runner: CommandRunner,
    tracer: TraceCollector,
    nauty_note: str,
    which_fn: WhichFn = shutil.which,
    measured_runner: MeasuredRunner | None = None,
) -> LratProducerOutcome:
    """Produce `Statement.lean`, `unsat.lrat`, `LratUnsatProof.lean`, and receipts in `stage`."""
    extra_hashes: dict[str, str] = {}
    if (
        config.expected_cnf_sha256 is not None
        and config.expected_cnf_sha256 != combined_cnf_sha
    ):
        return LratProducerOutcome(
            ok=False,
            outcome_status=SolverOutcomeStatus.REJECTED,
            claimed=False,
            exhausted=False,
            detail=(
                f"CNF hash mismatch: expected {config.expected_cnf_sha256[:16]}, "
                f"computed {combined_cnf_sha[:16]}{nauty_note}"
            ),
            publish_names=(),
            extra_hashes=extra_hashes,
        )

    lrat_stage = stage / "unsat.lrat"
    drat_sha: str | None = None
    drat_bytes: int | None = None
    drat_trim_stdout_sha: str | None = None
    has_drat_bundle = False

    if config.lrat_proof_text is not None:
        lrat_stage.write_text(config.lrat_proof_text, encoding="utf-8")
    elif config.lrat_proof_path is not None:
        ok_cp, cp_msg = _copy_regular_input(config.lrat_proof_path, lrat_stage, "LRAT proof")
        if not ok_cp:
            return LratProducerOutcome(
                ok=False,
                outcome_status=SolverOutcomeStatus.REJECTED,
                claimed=False,
                exhausted=False,
                detail=f"{cp_msg}{nauty_note}",
                publish_names=(),
                extra_hashes=extra_hashes,
            )
    else:
        drat_stage = stage / "unsat.drat"
        if config.drat_proof_path is not None:
            ok_cp, cp_msg = _copy_regular_input(config.drat_proof_path, drat_stage, "DRAT proof")
            if not ok_cp:
                return LratProducerOutcome(
                    ok=False,
                    outcome_status=SolverOutcomeStatus.REJECTED,
                    claimed=False,
                    exhausted=False,
                    detail=f"{cp_msg}{nauty_note}",
                    publish_names=(),
                    extra_hashes=extra_hashes,
                )
        else:
            miss_cad = check_required_binaries(("cadical",), which_fn=which_fn)
            if miss_cad is not None:
                return LratProducerOutcome(
                    ok=False,
                    outcome_status=SolverOutcomeStatus.ERROR,
                    claimed=False,
                    exhausted=False,
                    detail=f"{miss_cad}{nauty_note}",
                    publish_names=(),
                    extra_hashes=extra_hashes,
                )
            with tracer.span("cadical_unsat_drat"):
                cad = runner(build_cadical_drat_cmd(cnf_path, drat_stage))
            cad_exc = format_stderr_excerpt(cad.stderr, cad.stdout)
            if cad.exit_code == 124 or budget.exhausted():
                return _tool_failure_outcome(
                    tool="cadical", exit_code=cad.exit_code, excerpt=cad_exc,
                    status=SolverOutcomeStatus.TIMEOUT, claimed=False, exhausted=True,
                    detail=f"CaDiCaL timed out after {budget.budget_seconds}s{nauty_note}",
                    extra_hashes=extra_hashes,
                )
            if is_resource_limit_failure(
                cad.exit_code, cad.stderr, 0.0, req.max_memory_mb, output_capped=cad.output_capped
            ):
                return _tool_failure_outcome(
                    tool="cadical", exit_code=cad.exit_code, excerpt=cad_exc,
                    status=SolverOutcomeStatus.ERROR, claimed=False, exhausted=True,
                    detail=(
                        f"CaDiCaL hit resource limit (exit={cad.exit_code}, "
                        f"max_memory_mb={req.max_memory_mb}){nauty_note}"
                    ),
                    extra_hashes=extra_hashes, resource_exceeded=True,
                )
            if is_tool_crash_failure(cad.exit_code):
                return _tool_failure_outcome(
                    tool="cadical", exit_code=cad.exit_code, excerpt=cad_exc,
                    status=SolverOutcomeStatus.ERROR, claimed=False, exhausted=False,
                    detail=f"CaDiCaL crashed on signal (exit={cad.exit_code}){nauty_note}",
                    extra_hashes=extra_hashes,
                )
            if cad.exit_code != 20 or not drat_stage.is_file():
                return _tool_failure_outcome(
                    tool="cadical", exit_code=cad.exit_code, excerpt=cad_exc,
                    status=SolverOutcomeStatus.REJECTED, claimed=False, exhausted=False,
                    detail=f"CaDiCaL did not refute CNF (exit={cad.exit_code}){nauty_note}",
                    extra_hashes=extra_hashes,
                )

        drat_sha = compute_sha256(drat_stage)
        drat_bytes = drat_stage.stat().st_size
        extra_hashes["drat_proof_sha256"] = drat_sha

        miss_dt = check_required_binaries(("drat-trim",), which_fn=which_fn)
        if miss_dt is not None:
            return LratProducerOutcome(
                ok=False,
                outcome_status=SolverOutcomeStatus.ERROR,
                claimed=True,
                exhausted=False,
                detail=f"{miss_dt}{nauty_note}",
                publish_names=(),
                extra_hashes=extra_hashes,
            )
        with tracer.span("drat_trim_emit_lrat"):
            dt_res = runner(["drat-trim", str(cnf_path), str(drat_stage), "-L", str(lrat_stage)])
        dt_exc = format_stderr_excerpt(dt_res.stderr, dt_res.stdout)
        if dt_res.exit_code == 124 or budget.exhausted():
            return _tool_failure_outcome(
                tool="drat-trim", exit_code=dt_res.exit_code, excerpt=dt_exc,
                status=SolverOutcomeStatus.TIMEOUT, claimed=True, exhausted=True,
                detail=f"drat-trim -L timed out after {budget.budget_seconds}s{nauty_note}",
                extra_hashes=extra_hashes,
            )
        if is_resource_limit_failure(
            dt_res.exit_code, dt_res.stderr, 0.0, req.max_memory_mb,
            output_capped=dt_res.output_capped,
        ):
            return _tool_failure_outcome(
                tool="drat-trim", exit_code=dt_res.exit_code, excerpt=dt_exc,
                status=SolverOutcomeStatus.ERROR, claimed=True, exhausted=True,
                detail=(
                    f"drat-trim -L hit resource limit (exit={dt_res.exit_code}, "
                    f"max_memory_mb={req.max_memory_mb}){nauty_note}"
                ),
                extra_hashes=extra_hashes, resource_exceeded=True,
            )
        if is_tool_crash_failure(dt_res.exit_code):
            return _tool_failure_outcome(
                tool="drat-trim", exit_code=dt_res.exit_code, excerpt=dt_exc,
                status=SolverOutcomeStatus.ERROR, claimed=True, exhausted=False,
                detail=f"drat-trim -L crashed on signal (exit={dt_res.exit_code}){nauty_note}",
                extra_hashes=extra_hashes,
            )
        if (
            dt_res.exit_code != 0
            or not has_exact_marker_line(dt_res.stdout, "s VERIFIED")
            or not lrat_stage.is_file()
        ):
            return _tool_failure_outcome(
                tool="drat-trim", exit_code=dt_res.exit_code, excerpt=dt_exc,
                status=SolverOutcomeStatus.REJECTED, claimed=True, exhausted=False,
                detail=(
                    f"drat-trim -L failed to verify DRAT proof (exit={dt_res.exit_code})"
                    f"{nauty_note}"
                ),
                extra_hashes=extra_hashes,
            )
        dt_stdout_path = stage / "drat_trim.stdout.txt"
        dt_stdout_path.write_text(dt_res.stdout, encoding="utf-8")
        drat_trim_stdout_sha = compute_sha256(dt_stdout_path)
        extra_hashes["drat_trim_stdout_sha256"] = drat_trim_stdout_sha
        has_drat_bundle = True

    lrat_text = lrat_stage.read_text(encoding="utf-8")
    lrat_sha = compute_sha256(lrat_stage)
    lrat_bytes = lrat_stage.stat().st_size
    lrat_lines = len([ln for ln in lrat_text.splitlines() if ln.strip()])
    extra_hashes["lrat_proof_sha256"] = lrat_sha
    extra_hashes["lrat_bytes"] = str(lrat_bytes)
    extra_hashes["lrat_lines"] = str(lrat_lines)

    stmt_stage = stage / f"{STATEMENT_MODULE}.lean"
    stmt_stage.write_text(
        render_cnf_statement_lean(num_vars, combined_clauses, cnf_sha256=combined_cnf_sha),
        encoding="utf-8",
    )
    extra_hashes["lean_statement_sha256"] = compute_sha256(stmt_stage)

    proof_stage = stage / f"{PROOF_MODULE}.lean"
    try:
        max_var, compacted = parse_and_compact_lrat(
            lrat_text, num_cnf_clauses=len(combined_clauses), num_vars=num_vars
        )
    except ValueError as exc:
        return LratProducerOutcome(
            ok=False,
            outcome_status=SolverOutcomeStatus.REJECTED,
            claimed=True,
            exhausted=False,
            detail=f"Corrupted LRAT certificate rejected: {exc}{nauty_note}",
            publish_names=(),
            extra_hashes=extra_hashes,
        )
    extra_hashes["lrat_actions"] = str(len(compacted))

    proof_strategy: LratReceiptProofStrategy
    if config.lean_proof_source is not None:
        proof_strategy = "custom_lean_source"
        proof_stage.write_text(config.lean_proof_source, encoding="utf-8")
    else:
        try:
            proof_strategy, proof_src = render_lrat_proof_lean(
                num_vars=max_var, clauses=combined_clauses, actions=compacted
            )
        except ValueError as exc:
            return LratProducerOutcome(
                ok=False,
                outcome_status=SolverOutcomeStatus.REJECTED,
                claimed=True,
                exhausted=False,
                detail=(
                    f"Corrupted LRAT certificate rejected during proof rendering: "
                    f"{exc}{nauty_note}"
                ),
                publish_names=(),
                extra_hashes=extra_hashes,
            )
        proof_stage.write_text(proof_src, encoding="utf-8")
    extra_hashes["lrat_proof_strategy"] = proof_strategy
    extra_hashes["lean_proof_sha256"] = compute_sha256(proof_stage)

    sk_stage = stage / SECOND_KERNEL_LRAT_DIR
    with tracer.span("verify_unsat_lrat_kernel"):
        outcome = verify_lrat_kernel_bundle(
            problem_key=req.problem_key,
            num_vars=num_vars,
            combined_clauses=combined_clauses,
            cnf_path=cnf_path,
            cnf_sha256=combined_cnf_sha,
            lrat_path=lrat_stage,
            proof_file=proof_stage,
            lean_base_dir=Path(config.lean_base_dir),
            budget=budget,
            max_memory_mb=req.max_memory_mb,
            second_kernel_artifact_dir=sk_stage,
            which_fn=which_fn,
            measured_runner=measured_runner,
        )

    extra_hashes.update(lrat_outcome_telemetry(outcome))

    if outcome.timed_out:
        return LratProducerOutcome(
            ok=False,
            outcome_status=SolverOutcomeStatus.TIMEOUT,
            claimed=True,
            exhausted=True,
            detail=f"{outcome.detail}{nauty_note}",
            publish_names=(),
            extra_hashes=extra_hashes,
        )
    if outcome.resource_exceeded:
        return LratProducerOutcome(
            ok=False,
            outcome_status=SolverOutcomeStatus.ERROR,
            claimed=True,
            exhausted=True,
            detail=f"{outcome.detail}{nauty_note}",
            publish_names=(),
            extra_hashes=extra_hashes,
        )
    if outcome.tool_crashed:
        return LratProducerOutcome(
            ok=False,
            outcome_status=SolverOutcomeStatus.ERROR,
            claimed=True,
            exhausted=False,
            detail=f"{outcome.detail}{nauty_note}",
            publish_names=(),
            extra_hashes=extra_hashes,
        )
    if not outcome.ok or outcome.report is None or outcome.report.dual_kernel_receipt is None:
        is_missing_bin = outcome.detail.startswith("Missing required binary ")
        return LratProducerOutcome(
            ok=False,
            outcome_status=(
                SolverOutcomeStatus.ERROR if is_missing_bin else SolverOutcomeStatus.REJECTED
            ),
            claimed=True,
            exhausted=False,
            detail=f"{outcome.detail}{nauty_note}",
            publish_names=(),
            extra_hashes=extra_hashes,
        )

    assert outcome.report.axiom_check is not None
    lean_report_path = stage / "lrat_lean_verification_report.json"
    lean_report_path.write_text(
        outcome.report.model_dump_json(indent=2) + "\n", encoding="utf-8"
    )
    lean_report_sha = compute_sha256(lean_report_path)
    extra_hashes["lrat_lean_report_sha256"] = lean_report_sha

    kernel_receipt = SatLratKernelReceipt(
        run_id=req.run_id,
        head_sha=req.head_sha,
        problem_key=req.problem_key,
        cnf_sha256=combined_cnf_sha,
        drat_sha256=drat_sha,
        drat_bytes=drat_bytes,
        drat_trim_stdout_sha256=drat_trim_stdout_sha,
        lrat_sha256=lrat_sha,
        lrat_bytes=lrat_bytes,
        lrat_lines=lrat_lines,
        lrat_actions=len(compacted),
        proof_strategy=proof_strategy,
        lean_statement_sha256=outcome.statement_sha256,
        lean_proof_sha256=outcome.proof_sha256,
        lean_report_sha256=lean_report_sha,
        lean_elab_wall_ms=outcome.lean_elab_wall_ms,
        lean_elab_peak_rss_mb=outcome.lean_elab_peak_rss_mb,
        leanchecker_wall_ms=outcome.leanchecker_wall_ms,
        lean4export_wall_ms=outcome.lean4export_wall_ms,
        nanoda_wall_ms=outcome.nanoda_wall_ms,
        nanoda_peak_rss_mb=outcome.nanoda_peak_rss_mb,
        axioms=outcome.report.axiom_check.axioms,
        dual_kernel_certified=outcome.report.dual_kernel_receipt.dual_kernel_certified,
        dual_kernel_receipt=outcome.report.dual_kernel_receipt,
        verified=True,
        detail=outcome.detail,
    )
    kr_path = stage / "lrat_kernel_receipt.json"
    kr_path.write_text(kernel_receipt.model_dump_json(indent=2) + "\n", encoding="utf-8")
    kr_sha = compute_sha256(kr_path)
    extra_hashes["lrat_kernel_receipt_sha256"] = kr_sha

    preserved = PreservedReceipt(
        run_id=req.run_id,
        head_sha=req.head_sha,
        problem_id=req.problem_key,
        kind="unsat_lrat",
        artifact_sha256=combined_cnf_sha,
        proof_sha256=lrat_sha,
        checker_stdout_sha256=kr_sha,
        image_digest=runtime_digest,
        verified=True,
        detail=outcome.detail,
    )
    (stage / "sat_verified_receipt.json").write_text(
        preserved.model_dump_json(indent=2) + "\n", encoding="utf-8"
    )
    publish_list = [
        "solver_input_payload.json",
        "problem.cnf",
        f"{STATEMENT_MODULE}.lean",
        "unsat.lrat",
        f"{PROOF_MODULE}.lean",
        "lrat_lean_verification_report.json",
        "lrat_kernel_receipt.json",
        "sat_verified_receipt.json",
    ]
    if has_drat_bundle:
        publish_list.extend(["unsat.drat", "drat_trim.stdout.txt"])
    sk_files = (
        tuple(sorted(p.name for p in sk_stage.iterdir() if p.is_file()))
        if sk_stage.is_dir()
        else ()
    )
    return LratProducerOutcome(
        ok=True,
        outcome_status=SolverOutcomeStatus.VERIFIED,
        claimed=True,
        exhausted=False,
        detail=f"{outcome.detail}{nauty_note}",
        publish_names=tuple(publish_list),
        extra_hashes=extra_hashes,
        second_kernel_dir_name=SECOND_KERNEL_LRAT_DIR if sk_files else None,
        second_kernel_files=sk_files,
    )
