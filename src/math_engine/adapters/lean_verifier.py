"""Clean-room Lean 4.33.1 verifier, all-owned Expr audit, and Mathlib recon."""

from __future__ import annotations

import secrets
import shutil
import tempfile
from collections.abc import Callable, Sequence
from pathlib import Path

from pydantic import ValidationError

import math_engine.adapters.lean_verification_report as report_model
from erdos_verifier.lean_audit import (
    ALLOWED_AXIOMS,
    LeanAuditError,
    parse_axioms_output,
)
from erdos_verifier.lean_frontend_command import native_compile_command
from erdos_verifier.lean_frontend_models import (
    BudgetLimitKind,
    FrontendResult,
    parse_wall_clock_timeout_seconds,
)
from erdos_verifier.lean_owned_templates import (
    AuditTemplate,
    TypePinTemplate,
    run_owned_lean_template,
)
from erdos_verifier.lean_syntax_filter import scan_invisible_and_control_chars
from erdos_verifier.lock import (
    StatementLockError,
    compute_sha256,
    read_locked_lean_sources,
    verify_statement_lock,
)
from erdos_verifier.models import LeanAuditFinding, StatementLock
from erdos_verifier.runner import default_command_runner, discover_lean_library_paths
from erdos_verifier.sat_verify import CommandResult, CommandRunner
from math_engine.adapters.lean_constant_audit import (
    ALL_OWNED_PASS_MARKER,
    validate_forbidden_constants,
)
from math_engine.adapters.lean_dynlib import (
    SmtDynlibMissingError,
    proof_requires_smt_dynlib,
    validate_dynlib_paths,
)
from math_engine.adapters.lean_verification_report import failed_lean_report
from math_engine.adapters.mathlib_recon import (
    MathlibReconReport,
    MathlibTargetCheck,
    recon_mathlib_modules,
)
from math_engine.adapters.second_kernel import (
    SecondKernelOutcome,
    merge_lean_library_paths,
    run_nanoda_second_kernel,
)
from math_engine.brain.state import (
    DualKernelReceipt,
    SecondKernelStatus,
    canonical_statement_sha256,
    lock_closure_sha256,
)

__all__ = [
    "ALL_OWNED_PASS_MARKER",
    "MathlibReconReport",
    "MathlibTargetCheck",
    "SecondKernelRunner",
    "recon_mathlib_modules",
    "verify_shared_lean_proof",
]


SecondKernelRunner = Callable[[str, Path], tuple[SecondKernelStatus, str]]


def _format_lean_path(prefix_dirs: Sequence[Path], lib_dirs: Sequence[Path]) -> str:
    return ":".join(str(p) for p in (*prefix_dirs, *lib_dirs))


def _parse_frontend_result(stdout: str) -> FrontendResult | None:
    raw = stdout.strip()
    if not raw.startswith("{"):
        return None
    try:
        return FrontendResult.model_validate_json(raw)
    except ValidationError:
        return None


def _extract_budget_limit(
    res: CommandResult,
) -> tuple[BudgetLimitKind | None, float | None, int | None]:
    if res.exit_code != 124:
        return None, None, None
    parsed = _parse_frontend_result(res.stdout)
    if parsed is not None and parsed.status == "out_of_budget":
        return (
            parsed.budget_limit_kind or "heartbeats",
            parsed.budget_limit_seconds,
            parsed.budget_limit_heartbeats,
        )
    return "wall_clock", parse_wall_clock_timeout_seconds(res.stderr), None


def frontend_refusal_findings(
    stdout: str, default_file: str
) -> tuple[LeanAuditFinding, ...]:
    """Extract policy refusal findings from a native frontend JSON payload."""
    parsed = _parse_frontend_result(stdout)
    if parsed is None or parsed.status != "refused" or not parsed.findings:
        return ()
    return tuple(
        LeanAuditFinding(
            file_path=default_file, line=line, rule=rule, token=token, excerpt=token
        )
        for rule, _kind, line, token in parsed.findings
    )


def verify_shared_lean_proof(
    *,
    lock: StatementLock,
    statement_root: Path,
    proof_file: Path,
    proof_module: str,
    proof_declaration: str,
    lean_base_dir: Path,
    extra_lib_dirs: tuple[Path, ...] = (),
    load_dynlibs: tuple[Path, ...] = (),
    run_cmd: CommandRunner | None = None,
    second_kernel_runner: SecondKernelRunner | None = None,
    second_kernel_artifact_dir: Path | None = None,
    sentinel: str | None = None,
    forbidden_constants: Sequence[str] = (),
    sealed_proof_sha256: str | None = None,
) -> report_model.SharedLeanVerificationReport:
    """Clean-room verify a Lean proof with exact type pin, all-owned Expr audit, and dual kernel."""
    runner: CommandRunner = run_cmd if run_cmd is not None else default_command_runner
    validated_forbidden = validate_forbidden_constants(forbidden_constants)

    toolchain_path = lean_base_dir / "lean-toolchain"
    manifest_path = lean_base_dir / "lake-manifest.json"
    if not toolchain_path.is_file() or not manifest_path.is_file():
        return failed_lean_report(
            lock=lock,
            proof_module=proof_module,
            proof_declaration=proof_declaration,
            lock_verified=False,
            lock_error=f"Lean base missing lean-toolchain or lake-manifest.json: {lean_base_dir}",
            failure_reason="LEAN_BASE_MISSING",
        )

    actual_toolchain = toolchain_path.read_text(encoding="utf-8").strip()
    actual_manifest_sha = compute_sha256(manifest_path)
    try:
        verify_statement_lock(
            lock=lock,
            root_dir=statement_root,
            actual_lean_toolchain=actual_toolchain,
            actual_lake_manifest_sha256=actual_manifest_sha,
        )
        locked_sources = read_locked_lean_sources(lock=lock, root_dir=statement_root)
    except StatementLockError as exc:
        return failed_lean_report(
            lock=lock,
            proof_module=proof_module,
            proof_declaration=proof_declaration,
            lock_verified=False,
            lock_error=str(exc),
            failure_reason="STATEMENT_LOCK_FAILED",
        )

    locked_modules = {
        ".".join(Path(entry.path).with_suffix("").parts) for entry in lock.statement_files
    }
    locked_modules.add(lock.canonical_module)
    locked_modules.add("_AllOwnedAudit")
    if proof_module in locked_modules:
        return failed_lean_report(
            lock=lock,
            proof_module=proof_module,
            proof_declaration=proof_declaration,
            lock_verified=True,
            failure_reason="PROOF_SHADOWS_LOCKED_MODULE",
            stderr=f"proof_module {proof_module!r} collides with locked module set",
        )

    if not proof_file.is_file():
        return failed_lean_report(
            lock=lock,
            proof_module=proof_module,
            proof_declaration=proof_declaration,
            lock_verified=True,
            failure_reason="PROOF_FILE_MISSING",
            stderr=f"Proof file does not exist: {proof_file}",
        )

    proof_sha = compute_sha256(proof_file)
    if sealed_proof_sha256 is not None and proof_sha != sealed_proof_sha256:
        return failed_lean_report(
            lock=lock,
            proof_module=proof_module,
            proof_declaration=proof_declaration,
            lock_verified=True,
            failure_reason="SEALED_PROOF_HASH_MISMATCH",
            stderr=f"Proof SHA-256 {proof_sha} != sealed {sealed_proof_sha256}",
        )

    all_findings: list[LeanAuditFinding] = []
    proof_text = proof_file.read_text(encoding="utf-8")
    source_inputs = [(entry.path, source.source) for entry, source in
                     zip(lock.statement_files, locked_sources, strict=True)]
    source_inputs.append((proof_file.name, proof_text))
    for file_path, source in source_inputs:
        for rule, _kind, line, token in scan_invisible_and_control_chars(source):
            all_findings.append(LeanAuditFinding(
                file_path=file_path, line=line, rule=rule, token=token, excerpt=token,
            ))
    if all_findings:
        return failed_lean_report(
            lock=lock,
            proof_module=proof_module,
            proof_declaration=proof_declaration,
            lock_verified=True,
            static_findings=tuple(all_findings),
            failure_reason="STATIC_AUDIT_FAILED",
        )

    try:
        validated_dynlibs = validate_dynlib_paths(load_dynlibs)
    except SmtDynlibMissingError as exc:
        return failed_lean_report(
            lock=lock,
            proof_module=proof_module,
            proof_declaration=proof_declaration,
            lock_verified=True,
            failure_reason="SMT_DYNLIB_MISSING",
            stderr=str(exc),
        )
    if proof_requires_smt_dynlib(proof_text) and not validated_dynlibs:
        return failed_lean_report(
            lock=lock,
            proof_module=proof_module,
            proof_declaration=proof_declaration,
            lock_verified=True,
            failure_reason="SMT_DYNLIB_MISSING",
            stderr="SMT_DYNLIB_MISSING: proof imports Smt without --load-dynlib libcvc5_cvc5.so",
        )

    wrapper_name = "_erdos_verifier_target"
    run_sentinel = sentinel if sentinel is not None else f"MATH_SENTINEL_{secrets.token_hex(16)}"
    pin_negated = lock.canonical_prop.startswith("¬ ")
    pin_conclusion = lock.canonical_prop[2:] if pin_negated else lock.canonical_prop
    target_template = TypePinTemplate(
        imports=(lock.canonical_module, proof_module), hypotheses=(),
        conclusion=pin_conclusion, proof=proof_declaration, theorem=wrapper_name,
        negated=pin_negated,
    )
    audit_template = AuditTemplate(
        imports=(), owned_modules=(proof_module,), entry=wrapper_name,
        sentinel=run_sentinel, forbidden_constants=validated_forbidden, target=target_template,
    )
    with tempfile.TemporaryDirectory(prefix="math-engine-clean-") as tmp:
        root_tmp = Path(tmp)
        stmt_dir, proof_dir, check_dir = root_tmp / "stmt", root_tmp / "proof", root_tmp / "check"
        for work_sub in (stmt_dir, proof_dir, check_dir):
            work_sub.mkdir()

        lib_dirs = discover_lean_library_paths(lean_base_dir)
        proof_lib_dirs = merge_lean_library_paths(lean_base_dir, extra_lib_dirs)
        stmt_lean_path = _format_lean_path((stmt_dir,), lib_dirs)

        for entry in lock.statement_files:
            src = (statement_root / entry.path).resolve()
            dst = stmt_dir / entry.path
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
            if compute_sha256(dst) != entry.sha256:
                return failed_lean_report(
                    lock=lock, proof_module=proof_module, proof_declaration=proof_declaration,
                    lock_verified=False, failure_reason="STATEMENT_COPY_HASH_MISMATCH",
                    stderr=f"Copied statement {entry.path} SHA-256 mismatch",
                )
            mod_name = ".".join(Path(entry.path).with_suffix("").parts)
            olean_path = stmt_dir / Path(*mod_name.split(".")).with_suffix(".olean")
            olean_path.parent.mkdir(parents=True, exist_ok=True)
            stmt_res = runner(
                native_compile_command(dst, module=mod_name, output=olean_path,
                    role="statement", core=True, lean_path=stmt_lean_path,
                    local_imports=frozenset(locked_modules))
            )
            if stmt_res.exit_code != 0:
                refusal = frontend_refusal_findings(stmt_res.stdout, entry.path)
                if refusal:
                    return failed_lean_report(
                        lock=lock, proof_module=proof_module,
                        proof_declaration=proof_declaration, lock_verified=True,
                        static_findings=refusal, failure_reason="STATIC_AUDIT_FAILED",
                        stdout=stmt_res.stdout, stderr=stmt_res.stderr,
                    )
                b_kind, b_secs, b_hb = _extract_budget_limit(stmt_res)
                return failed_lean_report(
                    lock=lock, proof_module=proof_module, proof_declaration=proof_declaration,
                    lock_verified=True, failure_reason="STATEMENT_OUT_OF_BUDGET"
                    if stmt_res.exit_code == 124 else "STATEMENT_COMPILE_FAILED",
                    budget_limit_kind=b_kind, budget_limit_seconds=b_secs,
                    budget_limit_heartbeats=b_hb,
                    stdout=stmt_res.stdout, stderr=stmt_res.stderr,
                )

        proof_rel = Path(*proof_module.split(".")).with_suffix(".lean")
        proof_dst = proof_dir / proof_rel
        proof_dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(proof_file, proof_dst)
        if compute_sha256(proof_dst) != proof_sha:
            return failed_lean_report(
                lock=lock, proof_module=proof_module, proof_declaration=proof_declaration,
                lock_verified=True, failure_reason="PROOF_COPY_HASH_MISMATCH",
                stderr=f"Copied proof {proof_module} SHA-256 mismatch",
            )
        proof_olean = proof_dir / Path(*proof_module.split(".")).with_suffix(".olean")
        proof_olean.parent.mkdir(parents=True, exist_ok=True)
        lean_path_value = _format_lean_path((stmt_dir, proof_dir), proof_lib_dirs)
        proof_res = runner(
            native_compile_command(proof_dst, module=proof_module, output=proof_olean,
                role="proof", core=sealed_proof_sha256 is not None, lean_path=lean_path_value,
                allow_hammer=bool(extra_lib_dirs or load_dynlibs),
                local_imports=frozenset(locked_modules),
                use_smt=bool(validated_dynlibs))
        )
        if proof_res.exit_code != 0:
            refusal = frontend_refusal_findings(proof_res.stdout, proof_file.name)
            if refusal:
                return failed_lean_report(
                    lock=lock, proof_module=proof_module, proof_declaration=proof_declaration,
                    lock_verified=True, static_findings=refusal,
                    failure_reason="STATIC_AUDIT_FAILED",
                    stdout=proof_res.stdout, stderr=proof_res.stderr,
                )
            b_kind, b_secs, b_hb = _extract_budget_limit(proof_res)
            return failed_lean_report(
                lock=lock, proof_module=proof_module, proof_declaration=proof_declaration,
                lock_verified=True, failure_reason="PROOF_OUT_OF_BUDGET"
                if proof_res.exit_code == 124 else "PROOF_COMPILE_FAILED",
                budget_limit_kind=b_kind, budget_limit_seconds=b_secs,
                budget_limit_heartbeats=b_hb,
                stdout=proof_res.stdout, stderr=proof_res.stderr,
            )

        check_res = run_owned_lean_template(
            audit_template, module="_AllOwnedAudit", directory=check_dir,
            lean_path=lean_path_value, runner=runner,
        )
        if check_res.exit_code != 0 or ALL_OWNED_PASS_MARKER not in check_res.stdout:
            return failed_lean_report(
                lock=lock,
                proof_module=proof_module,
                proof_declaration=proof_declaration,
                lock_verified=True,
                failure_reason="ALL_OWNED_AUDIT_FAILED",
                forbidden_constants_checked=validated_forbidden,
                stdout=check_res.stdout,
                stderr=check_res.stderr,
            )

        replay_res = runner(
            [
                "env",
                f"LEAN_PATH={lean_path_value}",
                "leanchecker",
                proof_module,
            ]
        )
        stock_replay_ok = replay_res.exit_code == 0
        if second_kernel_runner is not None:
            sk_status, sk_detail = second_kernel_runner(proof_module, proof_dir)
            second_outcome = SecondKernelOutcome(status=sk_status, detail=sk_detail)
        else:
            export_lp = _format_lean_path((check_dir, stmt_dir, proof_dir), proof_lib_dirs)
            exp_build = run_owned_lean_template(
                target_template, module="_TargetExport", directory=check_dir,
                lean_path=export_lp, runner=runner, emit_artifact=True,
            )
            if exp_build.exit_code != 0:
                second_outcome = SecondKernelOutcome(
                    status="INFRA_ERROR",
                    detail=f"Failed compiling _TargetExport.lean (exit {exp_build.exit_code})",
                )
            else:
                second_outcome = run_nanoda_second_kernel(
                    target_module="_TargetExport",
                    target_decl=wrapper_name,
                    lean_path_value=export_lp,
                    work_dir=check_dir,
                    run_cmd=runner,
                    retain_dir=second_kernel_artifact_dir,
                )

    try:
        axiom_res = parse_axioms_output(
            declaration=wrapper_name,
            lean_stdout=check_res.stdout,
            allowed_axioms=ALLOWED_AXIOMS,
            sentinel=run_sentinel,
        )
    except LeanAuditError as exc:
        return failed_lean_report(
            lock=lock,
            proof_module=proof_module,
            proof_declaration=proof_declaration,
            lock_verified=True,
            all_owned_expr_passed=True,
            stock_replay_passed=stock_replay_ok,
            failure_reason=f"AXIOM_PARSE_ERROR: {exc}",
            stdout=check_res.stdout,
            stderr=check_res.stderr,
        )

    if not axiom_res.passed:
        return failed_lean_report(
            lock=lock,
            proof_module=proof_module,
            proof_declaration=proof_declaration,
            lock_verified=True,
            all_owned_expr_passed=True,
            stock_replay_passed=stock_replay_ok,
            axiom_check=axiom_res,
            failure_reason="DISALLOWED_AXIOMS",
            stdout=check_res.stdout,
            stderr=check_res.stderr,
        )

    if not stock_replay_ok:
        return failed_lean_report(
            lock=lock,
            proof_module=proof_module,
            proof_declaration=proof_declaration,
            lock_verified=True,
            all_owned_expr_passed=True,
            stock_replay_passed=False,
            axiom_check=axiom_res,
            failure_reason="STOCK_REPLAY_FAILED",
            stdout=replay_res.stdout,
            stderr=replay_res.stderr,
        )

    second_status = second_outcome.status
    dual_receipt = DualKernelReceipt(
        statement_sha256=canonical_statement_sha256(lock),
        lock_closure_sha256=lock_closure_sha256(lock),
        proof_artifact_sha256=proof_sha,
        primary_lean_passed=True,
        stock_replay_passed=True,
        all_owned_expr_passed=True,
        second_kernel_status=second_status,
        second_kernel_detail=second_outcome.detail,
        dual_kernel_certified=second_status == "PASS",
        exporter_binary_sha256=second_outcome.exporter_binary_sha256,
        kernel_binary_sha256=second_outcome.kernel_binary_sha256,
        export_ndjson_sha256=second_outcome.export_ndjson_sha256,
        config_json_sha256=second_outcome.config_json_sha256,
        kernel_stdout_sha256=second_outcome.kernel_stdout_sha256,
        retained_artifact_dir=second_outcome.retained_artifact_dir,
    )
    second_kernel_failed = second_status in {"REJECT", "TIMEOUT", "INFRA_ERROR"}
    return report_model.SharedLeanVerificationReport(
        problem_id=lock.problem_id,
        proof_module=proof_module,
        proof_declaration=proof_declaration,
        canonical_prop=lock.canonical_prop,
        lock_verified=True,
        static_findings=(),
        all_owned_expr_passed=True,
        stock_replay_passed=True,
        axiom_check=axiom_res,
        dual_kernel_receipt=dual_receipt,
        forbidden_constants_checked=validated_forbidden,
        failure_reason=f"SECOND_KERNEL_{second_status}" if second_kernel_failed else None,
        passed=not second_kernel_failed,
        stdout=check_res.stdout,
        stderr=check_res.stderr,
    )
