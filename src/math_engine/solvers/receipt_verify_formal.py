"""Consumer replay for SAT/DRAT/LRAT and Lean dual-kernel receipts."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

from erdos_verifier.models import StatementLock
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.brain.state import canonical_statement_sha256, lock_closure_sha256
from math_engine.campaign_lock_observe import observe_lock_hashes
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverInput,
)
from math_engine.solvers.image_digest import verify_artifact_image_digest
from math_engine.solvers.receipt_verify_workers import (
    check_regular_sha,
    parse_and_check_preserved_receipt,
    run_bounded_replay,
)
from math_engine.solvers.registration import ReceiptReplay, ReceiptReplayOutcome, ReplayMode
from math_engine.solvers.sat_drat import (
    SatProblemSpec,
    format_dimacs_cnf,
    verify_symmetry_clauses_equisatisfiable,
)
from math_engine.solvers.sat_lrat_lean import (
    lrat_outcome_telemetry,
    replay_unsat_drat_trim,
    verify_lrat_kernel_bundle,
)
from math_engine.solvers.sat_lrat_models import (
    SAT_SCOPE_BY_RECEIPT_KIND,
    SatLratKernelConfig,
    SatLratKernelReceipt,
    has_exact_marker_line,
    verify_retained_second_kernel_files,
)
from math_engine.solvers.sat_lrat_parse import (
    PROOF_MODULE,
    STATEMENT_MODULE,
    parse_and_compact_lrat,
    render_cnf_statement_lean,
    select_lrat_proof_strategy,
)


def verify_sat_model_on_disk(model_file: Path, spec: SatProblemSpec) -> tuple[bool, str]:
    """Check a retained SAT assignment against every requested base and symmetry clause."""
    if model_file.is_symlink() or not model_file.is_file():
        return False, "Retained SAT model assignment sat_model.json missing or symlink"
    raw = json.loads(model_file.read_text(encoding="utf-8"))
    if not isinstance(raw, dict) or not isinstance(raw.get("assignment"), dict):
        return False, "Invalid sat_model.json structure (expected {'assignment': {...}})"
    assignment: dict[int, bool] = {}
    for k, v in raw["assignment"].items():
        if not isinstance(v, bool):
            return False, f"Non-boolean assignment value for variable {k!r}"
        assignment[int(k)] = v
    for idx, clause in enumerate(spec.base_clauses + spec.symmetry_clauses, start=1):
        if not any(
            (lit > 0 and assignment.get(abs(lit), False))
            or (lit < 0 and not assignment.get(abs(lit), True))
            for lit in clause
        ):
            return False, f"Retained SAT model violates requested clause {idx}"
    return True, "Independently re-verified retained SAT model across all requested clauses"


def replay_sat_model(art_path: str, payload_path: str) -> tuple[bool, str]:
    """Bounded-subprocess check: a retained SAT model against the sealed SAT request."""
    spec = SatProblemSpec.model_validate_json(Path(payload_path).read_text(encoding="utf-8"))
    return verify_sat_model_on_disk(Path(art_path), spec)


def verify_lean_report_and_retained_files(
    *,
    receipt_file: Path,
    report: SharedLeanVerificationReport,
    lock: StatementLock,
    statement_root: Path,
    lean_base_dir: Path,
    proof_module: str,
    proof_declaration: str,
) -> tuple[Path | None, str]:
    """Validate Lean report flags, lock/on-disk hashes, proof SHA, and retained nanoda files."""
    dual = report.dual_kernel_receipt
    if (
        not report.passed
        or not report.lock_verified
        or not report.all_owned_expr_passed
        or not report.stock_replay_passed
        or dual is None
        or not dual.dual_kernel_certified
    ):
        return None, "Lean verification receipt is not fully dual-kernel certified"
    if report.proof_module != proof_module or report.proof_declaration != proof_declaration:
        return None, "Lean receipt proof_module/declaration does not match requested SolverInput"
    if report.problem_id != lock.problem_id or report.canonical_prop != lock.canonical_prop:
        return None, "Lean receipt problem_id/canonical_prop does not match immutable lock"

    expected_stmt_sha = canonical_statement_sha256(lock)
    expected_closure_sha = lock_closure_sha256(lock)
    if (
        dual.statement_sha256 != expected_stmt_sha
        or dual.lock_closure_sha256 != expected_closure_sha
    ):
        return None, "Lean dual-kernel statement/closure SHA-256 does not match requested lock"

    obs_stmt_sha, obs_closure_sha = observe_lock_hashes(lock, statement_root, lean_base_dir)
    if obs_stmt_sha != expected_stmt_sha or obs_closure_sha != expected_closure_sha:
        return None, "On-disk locked Statement/toolchain files drifted from requested lock"

    proof_file = receipt_file.parent / f"{proof_module.split('.')[-1]}.lean"
    ok_pf, pf_msg = check_regular_sha(proof_file, dual.proof_artifact_sha256, "Lean proof")
    if not ok_pf:
        return None, pf_msg

    if dual.retained_artifact_dir is not None:
        ret_dir = receipt_file.parent / dual.retained_artifact_dir
        if dual.config_json_sha256 is not None:
            cfg_path = ret_dir / "nanoda_config.json"
            ok_cfg, cfg_msg = check_regular_sha(
                cfg_path, dual.config_json_sha256, "nanoda_config.json"
            )
            if not ok_cfg:
                return None, cfg_msg
            if dual.export_ndjson_sha256 is not None:
                cfg_obj = json.loads(cfg_path.read_text(encoding="utf-8"))
                exp_name = Path(str(cfg_obj["export_file_path"])).name
                ok_exp, exp_msg = check_regular_sha(
                    ret_dir / exp_name, dual.export_ndjson_sha256, "Lean export NDJSON"
                )
                if not ok_exp:
                    return None, exp_msg
        if dual.kernel_stdout_sha256 is not None:
            ok_out, out_msg = check_regular_sha(
                ret_dir / "nanoda.stdout.txt", dual.kernel_stdout_sha256, "nanoda.stdout.txt"
            )
            if not ok_out:
                return None, out_msg
    return proof_file, "ok"


def _verify_sat_lrat_receipt(
    *,
    receipt: PreservedReceipt,
    receipt_file: Path,
    req: SolverInput,
    spec: SatProblemSpec,
    cnf_file: Path,
    expected_cnf_sha: str,
    combined_clauses: tuple[tuple[int, ...], ...],
    budget: MonotonicBudget,
) -> ReceiptReplayOutcome:
    if spec.expected_mode != "unsat_lrat_kernel":
        return ReceiptReplayOutcome.rejected(
            f"SAT unsat_lrat receipt incompatible with expected_mode={spec.expected_mode!r}"
        )
    cfg = spec.lrat_kernel or SatLratKernelConfig()
    if cfg.expected_cnf_sha256 is not None and cfg.expected_cnf_sha256 != expected_cnf_sha:
        return ReceiptReplayOutcome.rejected(
            "SAT unsat_lrat expected_cnf_sha256 does not match requested CNF"
        )
    if receipt.proof_sha256 is None or receipt.checker_stdout_sha256 is None:
        return ReceiptReplayOutcome.rejected(
            "UNSAT LRAT receipt missing proof_sha256 or checker_stdout_sha256"
        )

    work = receipt_file.parent
    lrat_file = work / "unsat.lrat"
    ok_lrat, lrat_msg = check_regular_sha(lrat_file, receipt.proof_sha256, "LRAT proof")
    if not ok_lrat:
        return ReceiptReplayOutcome.rejected(lrat_msg)
    kr_file = work / "lrat_kernel_receipt.json"
    ok_kr, kr_msg = check_regular_sha(kr_file, receipt.checker_stdout_sha256, "LRAT kernel receipt")
    if not ok_kr:
        return ReceiptReplayOutcome.rejected(kr_msg)
    kr = SatLratKernelReceipt.model_validate_json(kr_file.read_text(encoding="utf-8"))
    if (
        not kr.verified
        or kr.run_id != req.run_id
        or kr.head_sha != req.head_sha
        or kr.problem_key != req.problem_key
        or kr.cnf_sha256 != expected_cnf_sha
        or kr.lrat_sha256 != receipt.proof_sha256
    ):
        return ReceiptReplayOutcome.rejected("LRAT kernel receipt metadata or hashes mismatch")

    try:
        _mv, parsed_actions = parse_and_compact_lrat(
            lrat_file.read_text(encoding="utf-8"),
            num_cnf_clauses=len(combined_clauses),
            num_vars=spec.num_vars,
        )
    except ValueError as exc:
        return ReceiptReplayOutcome.rejected(f"Retained LRAT certificate malformed: {exc}")
    expected_strategy = (
        "custom_lean_source"
        if cfg.lean_proof_source is not None
        else select_lrat_proof_strategy(parsed_actions)
    )
    if kr.proof_strategy != expected_strategy:
        return ReceiptReplayOutcome.rejected(
            f"LRAT kernel receipt proof_strategy={kr.proof_strategy!r} != {expected_strategy!r}"
        )

    expected_stmt_src = render_cnf_statement_lean(
        spec.num_vars, combined_clauses, cnf_sha256=expected_cnf_sha
    )
    expected_stmt_sha = hashlib.sha256(expected_stmt_src.encode("utf-8")).hexdigest()
    if kr.lean_statement_sha256 != expected_stmt_sha:
        return ReceiptReplayOutcome.rejected(
            "LRAT kernel receipt lean_statement_sha256 mismatches canonical CNF"
        )
    stmt_file = work / f"{STATEMENT_MODULE}.lean"
    ok_stmt, stmt_msg = check_regular_sha(stmt_file, expected_stmt_sha, "Lean CNF statement")
    if not ok_stmt:
        return ReceiptReplayOutcome.rejected(stmt_msg)

    proof_file = work / f"{PROOF_MODULE}.lean"
    ok_prf, prf_msg = check_regular_sha(proof_file, kr.lean_proof_sha256, "Lean LRAT proof")
    if not ok_prf:
        return ReceiptReplayOutcome.rejected(prf_msg)

    rep_file = work / "lrat_lean_verification_report.json"
    ok_rep, rep_msg = check_regular_sha(rep_file, kr.lean_report_sha256, "Lean verification report")
    if not ok_rep:
        return ReceiptReplayOutcome.rejected(rep_msg)
    rep = SharedLeanVerificationReport.model_validate_json(rep_file.read_text(encoding="utf-8"))
    ok_sk, sk_msg = verify_retained_second_kernel_files(work, rep)
    if not ok_sk:
        return ReceiptReplayOutcome.rejected(sk_msg)
    if kr.dual_kernel_receipt != rep.dual_kernel_receipt:
        return ReceiptReplayOutcome.rejected(
            "LRAT kernel receipt dual_kernel_receipt disagrees with retained Lean report"
        )

    if kr.drat_sha256 is not None:
        ok_drat, drat_msg = check_regular_sha(work / "unsat.drat", kr.drat_sha256, "DRAT proof")
        if not ok_drat:
            return ReceiptReplayOutcome.rejected(drat_msg)
        assert kr.drat_trim_stdout_sha256 is not None
        dt_file = work / "drat_trim.stdout.txt"
        ok_dt, dt_msg = check_regular_sha(
            dt_file, kr.drat_trim_stdout_sha256, "DRAT checker stdout"
        )
        if not ok_dt:
            return ReceiptReplayOutcome.rejected(dt_msg)
        if not has_exact_marker_line(dt_file.read_text(encoding="utf-8"), "s VERIFIED"):
            return ReceiptReplayOutcome.rejected(
                "Retained DRAT checker stdout missing 's VERIFIED' marker"
            )

    outcome = verify_lrat_kernel_bundle(
        problem_key=req.problem_key,
        num_vars=spec.num_vars,
        combined_clauses=combined_clauses,
        cnf_path=cnf_file,
        cnf_sha256=expected_cnf_sha,
        lrat_path=lrat_file,
        proof_file=proof_file,
        lean_base_dir=Path(cfg.lean_base_dir),
        budget=budget,
        max_memory_mb=req.max_memory_mb,
    )
    telemetry = lrat_outcome_telemetry(outcome)
    if outcome.timed_out:
        return ReceiptReplayOutcome.timeout(outcome.detail, failure_metadata=telemetry)
    if outcome.resource_exceeded:
        return ReceiptReplayOutcome.resource_limit(outcome.detail, failure_metadata=telemetry)
    if outcome.tool_crashed or outcome.detail.startswith("Missing required binary "):
        return ReceiptReplayOutcome.error(outcome.detail, failure_metadata=telemetry)
    if not outcome.ok:
        return ReceiptReplayOutcome.rejected(outcome.detail, failure_metadata=telemetry)
    return ReceiptReplayOutcome.verified_ok(outcome.detail)


def verify_sat_drat_receipt(
    receipt_file: Path,
    req: SolverInput,
    claimed_scope: ClaimScope,
    budget: MonotonicBudget,
) -> ReceiptReplayOutcome:
    """Verify a SAT witness, UNSAT DRAT, or kernel-checked UNSAT LRAT receipt."""
    receipt, msg = parse_and_check_preserved_receipt(
        receipt_file, req, frozenset(SAT_SCOPE_BY_RECEIPT_KIND)
    )
    if receipt is None:
        return ReceiptReplayOutcome.rejected(msg)
    expected_scope = SAT_SCOPE_BY_RECEIPT_KIND[receipt.kind]
    if claimed_scope is not expected_scope:
        return ReceiptReplayOutcome.rejected(
            f"SAT {receipt.kind} claim_scope={claimed_scope.value!r} != {expected_scope.value!r}"
        )
    spec = SatProblemSpec.model_validate_json(req.payload_json)
    if spec.expected_mode == "unsat_lrat_kernel" and receipt.kind != "unsat_lrat":
        return ReceiptReplayOutcome.rejected(
            f"expected_mode='unsat_lrat_kernel' requires unsat_lrat receipt, got {receipt.kind!r}"
        )
    ok_img, img_msg = verify_artifact_image_digest(
        receipt.image_digest,
        expected_image_digest=spec.expected_image_digest,
        require_image_digest=spec.require_image_digest,
    )
    if not ok_img:
        return ReceiptReplayOutcome.rejected(img_msg)
    sym_ok, sym_msg = verify_symmetry_clauses_equisatisfiable(
        spec.num_vars, spec.base_clauses, spec.symmetry_clauses
    )
    if not sym_ok:
        return ReceiptReplayOutcome.rejected(sym_msg)
    combined_clauses = spec.base_clauses + spec.symmetry_clauses
    combined_cnf = format_dimacs_cnf(spec.num_vars, combined_clauses)
    expected_cnf_sha = hashlib.sha256(combined_cnf.encode("utf-8")).hexdigest()
    if receipt.artifact_sha256 != expected_cnf_sha:
        return ReceiptReplayOutcome.rejected(
            "SAT PreservedReceipt artifact_sha256 does not match requested CNF"
        )
    cnf_file = receipt_file.parent / "problem.cnf"
    ok_cnf, cnf_msg = check_regular_sha(cnf_file, expected_cnf_sha, "DIMACS CNF")
    if not ok_cnf:
        return ReceiptReplayOutcome.rejected(cnf_msg)
    if receipt.kind == "unsat_lrat":
        return _verify_sat_lrat_receipt(
            receipt=receipt,
            receipt_file=receipt_file,
            req=req,
            spec=spec,
            cnf_file=cnf_file,
            expected_cnf_sha=expected_cnf_sha,
            combined_clauses=combined_clauses,
            budget=budget,
        )
    if receipt.kind == "unsat_drat":
        if receipt.proof_sha256 is None:
            return ReceiptReplayOutcome.rejected("UNSAT DRAT receipt missing proof_sha256")
        proof_file = receipt_file.parent / "unsat.drat"
        ok_drat, drat_msg = check_regular_sha(proof_file, receipt.proof_sha256, "DRAT proof")
        if not ok_drat:
            return ReceiptReplayOutcome.rejected(drat_msg)
        if receipt.checker_stdout_sha256 is None:
            return ReceiptReplayOutcome.rejected("UNSAT DRAT receipt missing checker_stdout_sha256")
        chk_file = receipt_file.parent / "drat_trim.stdout.txt"
        ok_chk, chk_msg = check_regular_sha(
            chk_file, receipt.checker_stdout_sha256, "DRAT checker stdout"
        )
        if not ok_chk:
            return ReceiptReplayOutcome.rejected(chk_msg)
        if not has_exact_marker_line(chk_file.read_text(encoding="utf-8"), "s VERIFIED"):
            return ReceiptReplayOutcome.rejected(
                "Retained DRAT checker stdout missing 's VERIFIED' marker"
            )
        return replay_unsat_drat_trim(cnf_file, proof_file, budget, req.max_memory_mb)
    return run_bounded_replay(
        "sat_model",
        receipt_file.parent / "sat_model.json",
        receipt_file.parent / "solver_input_payload.json",
        budget,
        req.max_memory_mb,
    )




SAT_DRAT_RECEIPT_REPLAY = ReceiptReplay(
    verify=verify_sat_drat_receipt, modes=(ReplayMode("sat_model", replay_sat_model),)
)
