"""Producer and consumer dual-kernel Lean bridge certification for E5 path-decomposition disproofs.

Connects a witnessed graph `G` (from `smsg` or `SmsGraphSpec.witness_edges`) to the locked `#583`
or programmatically-derived connectivity-free variant `Statement.lean` through CaDiCaL ->
`drat-trim -L` -> `lrat-check` -> `PathDecompDisproof.lean` -> Lean 4.33.1 + `leanchecker` +
`lean4export` + `nanoda_bin`. Target locks come strictly from `PATH_DECOMP_TARGET_LOCKS` in `src`.
"""

from __future__ import annotations

import hashlib
import shutil
import time
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

from erdos_verifier.lock import compute_sha256
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.adapters.lean_verifier import verify_shared_lean_proof
from math_engine.solvers.contracts import (
    MonotonicBudget,
    SolverOutcomeStatus,
    make_deadline_command_runner,
    run_process_group_bounded,
)
from math_engine.solvers.graph_path_decomp import (
    UniversalPropertySpec,
    encode_per_graph_property_cnf,
)
from math_engine.solvers.graph_sms_encoding import SmsArtifact, SmsGraphSpec
from math_engine.solvers.graph_sms_lean_render import (
    DISPROOF_PROOF_DECLARATION,
    DISPROOF_PROOF_MODULE,
    LEAN_DISPROOF_PROOF_FILENAME,
    LEAN_DISPROOF_RECEIPT_FILENAME,
    LEAN_DISPROOF_REPORT_FILENAME,
    LEAN_DISPROOF_SECOND_KERNEL_SUBDIR,
    WITNESS_LRAT_FILENAME,
    PathDecompLeanReceipt,
    render_path_decomp_disproof_from_lrat,
    verify_path_decomp_receipt_matches,
    verify_path_decomp_report_binding,
)
from math_engine.solvers.graph_sms_qbf import check_sms_regular_sha
from math_engine.solvers.path_decomp_targets import resolve_path_decomp_target_lock
from math_engine.solvers.sat_drat import format_dimacs_cnf
from math_engine.solvers.sat_lrat_models import (
    format_stderr_excerpt,
    has_exact_marker_line,
    verify_retained_second_kernel_files,
)
from math_engine.solvers.sat_lrat_parse import (
    REQUIRED_KERNEL_LRAT_BINARIES,
    check_required_binaries,
)
from math_engine.telemetry import TraceCollector

WhichFn = Callable[[str], str | None]
PerGraphCnfEncoder = Callable[
    [int, tuple[tuple[int, int], ...], UniversalPropertySpec],
    tuple[int, tuple[tuple[int, ...], ...]],
]

_PRODUCER_REQUIRED_BINS: tuple[str, ...] = ("cadical", "drat-trim", *REQUIRED_KERNEL_LRAT_BINARIES)

__all__ = [
    "LEAN_DISPROOF_PROOF_FILENAME",
    "LEAN_DISPROOF_RECEIPT_FILENAME",
    "LEAN_DISPROOF_REPORT_FILENAME",
    "LEAN_DISPROOF_SECOND_KERNEL_SUBDIR",
    "WITNESS_LRAT_FILENAME",
    "PathDecompLeanCertOutcome",
    "PathDecompLeanReceipt",
    "PerGraphCnfEncoder",
    "certify_path_decomp_lean_disproof",
    "verify_path_decomp_lean_disproof_on_disk",
]


@dataclass(frozen=True)
class PathDecompLeanCertOutcome:
    """Producer-side outcome of certifying a witness via the Lean path-decomposition bridge."""

    error_status: SolverOutcomeStatus | None
    detail: str
    cnf_sha256: str | None = None
    drat_sha256: str | None = None
    lrat_sha256: str | None = None
    proof_sha256: str | None = None
    report_sha256: str | None = None
    receipt_sha256: str | None = None
    second_kernel_files: tuple[str, ...] = ()


def _required_ceil_half(vertices: int) -> int:
    return (vertices + 1) // 2


def _check_path_bound(vertices: int, max_paths: int) -> str | None:
    req_bound = _required_ceil_half(vertices)
    if max_paths < req_bound:
        return (
            f"Off-by-one path bound refused for Lean disproof: max_paths={max_paths} < "
            f"ceil({vertices}/2)={req_bound}"
        )
    return None


def _run_lrat_check_bounded(
    *,
    cnf_path: Path,
    lrat_path: Path,
    lrat_check_bin: str,
    timeout_seconds: float,
    max_memory_mb: int,
) -> tuple[bool, bool, str]:
    if timeout_seconds <= 0.0:
        return False, True, "Combined wall-time budget exhausted before lrat-check"
    rc, out_b, err_b = run_process_group_bounded(
        [lrat_check_bin, str(cnf_path), str(lrat_path)],
        timeout_seconds=timeout_seconds,
        max_memory_mb=max_memory_mb,
    )
    if rc == 124:
        return False, True, "lrat-check exceeded combined wall-time budget"
    out_s = out_b.decode("utf-8", errors="replace")
    if rc != 0 or not has_exact_marker_line(out_s, "c VERIFIED"):
        err_s = (err_b.decode("utf-8", errors="replace").strip() or out_s.strip())[:160]
        return False, False, f"lrat-check rejected witness LRAT proof (rc={rc}): {err_s}"
    return True, False, "ok"


def certify_path_decomp_lean_disproof(
    *,
    problem_key: str,
    sms_spec: SmsGraphSpec,
    witness_edges: tuple[tuple[int, int], ...],
    stage_dir: Path,
    which_fn: WhichFn,
    budget: MonotonicBudget,
    max_memory_mb: int,
    tracer: TraceCollector,
    per_graph_cnf_encoder: PerGraphCnfEncoder = encode_per_graph_property_cnf,
    repo_root: Path | None = None,
) -> PathDecompLeanCertOutcome:
    """Certify `witness_edges` into a dual-kernel Lean disproof of the locked target."""
    assert sms_spec.lean_disproof_target is not None
    assert sms_spec.universal_property is not None
    prop = sms_spec.universal_property
    target_variant = sms_spec.lean_disproof_target

    try:
        resolved = resolve_path_decomp_target_lock(
            target_variant,
            problem_key=problem_key,
            connected=sms_spec.connected,
            repo_root=repo_root,
        )
    except ValueError as exc:
        return PathDecompLeanCertOutcome(SolverOutcomeStatus.REJECTED, str(exc))

    bound_err = _check_path_bound(sms_spec.vertices, prop.max_paths)
    if bound_err is not None:
        return PathDecompLeanCertOutcome(SolverOutcomeStatus.REJECTED, bound_err)

    missing_msg = check_required_binaries(_PRODUCER_REQUIRED_BINS, which_fn=which_fn)
    if missing_msg is not None:
        return PathDecompLeanCertOutcome(SolverOutcomeStatus.UNSUPPORTED, missing_msg)
    cadical_bin = which_fn("cadical")
    drat_bin = which_fn("drat-trim")
    lrat_bin = which_fn("lrat-check")
    assert cadical_bin is not None and drat_bin is not None and lrat_bin is not None

    with tracer.span("encode_witness_refutation_cnf"):
        num_vars, clauses = per_graph_cnf_encoder(sms_spec.vertices, witness_edges, prop)
        cnf_path = stage_dir / "witness_refutation.cnf"
        cnf_path.write_text(format_dimacs_cnf(num_vars, clauses), encoding="utf-8")
        cnf_sha = compute_sha256(cnf_path)

    rem = budget.remaining()
    if rem <= 0.0:
        return PathDecompLeanCertOutcome(
            SolverOutcomeStatus.TIMEOUT,
            "Combined wall-time budget exhausted before CaDiCaL witness refutation",
            cnf_sha256=cnf_sha,
        )
    drat_path = stage_dir / "witness_refutation.drat"
    with tracer.span("cadical_witness_refutation_drat"):
        cad_cmd = [
            cadical_bin,
            "--no-binary",
            "--phase=false",
            str(cnf_path),
            str(drat_path),
        ]
        rc_c, _out_c, err_c = run_process_group_bounded(
            cad_cmd, timeout_seconds=rem, max_memory_mb=max_memory_mb
        )
    if rc_c == 124 or budget.exhausted():
        return PathDecompLeanCertOutcome(
            SolverOutcomeStatus.TIMEOUT,
            "CaDiCaL witness refutation exceeded combined wall-time budget",
            cnf_sha256=cnf_sha,
        )
    if rc_c == 10:
        return PathDecompLeanCertOutcome(
            SolverOutcomeStatus.REJECTED,
            "Planted or wrong universal_property witness: per-graph certificate CNF is SAT",
            cnf_sha256=cnf_sha,
        )
    if rc_c != 20 or not drat_path.is_file():
        err_s = err_c.decode("utf-8", errors="replace").strip()[:120]
        return PathDecompLeanCertOutcome(
            SolverOutcomeStatus.REJECTED,
            f"CaDiCaL did not refute per-graph witness CNF (rc={rc_c}): {err_s}",
            cnf_sha256=cnf_sha,
        )
    drat_sha = compute_sha256(drat_path)
    lrat_path = stage_dir / WITNESS_LRAT_FILENAME
    rem = budget.remaining()
    if rem <= 0.0:
        return PathDecompLeanCertOutcome(
            SolverOutcomeStatus.TIMEOUT,
            "Combined wall-time budget exhausted before drat-trim LRAT emission",
            cnf_sha256=cnf_sha, drat_sha256=drat_sha,
        )
    with tracer.span("drat_trim_emit_lrat"):
        rc_d, out_d, err_d = run_process_group_bounded(
            [drat_bin, str(cnf_path), str(drat_path), "-L", str(lrat_path)],
            timeout_seconds=rem, max_memory_mb=max_memory_mb,
        )
    if rc_d == 124 or budget.exhausted():
        return PathDecompLeanCertOutcome(
            SolverOutcomeStatus.TIMEOUT,
            "drat-trim LRAT emission exceeded combined wall-time budget",
            cnf_sha256=cnf_sha, drat_sha256=drat_sha,
        )
    out_ds = out_d.decode("utf-8", errors="replace")
    if rc_d != 0 or not has_exact_marker_line(out_ds, "s VERIFIED") or not lrat_path.is_file():
        err_s = (err_d.decode("utf-8", errors="replace").strip() or out_ds.strip())[:160]
        return PathDecompLeanCertOutcome(
            SolverOutcomeStatus.REJECTED,
            f"drat-trim failed to emit verified LRAT proof (rc={rc_d}): {err_s}",
            cnf_sha256=cnf_sha, drat_sha256=drat_sha,
        )
    lrat_sha = compute_sha256(lrat_path)
    with tracer.span("lrat_check_witness"):
        ok_lc, to_lc, msg_lc = _run_lrat_check_bounded(
            cnf_path=cnf_path, lrat_path=lrat_path, lrat_check_bin=lrat_bin,
            timeout_seconds=budget.remaining(), max_memory_mb=max_memory_mb,
        )
    if not ok_lc:
        is_to = to_lc or budget.exhausted()
        st = SolverOutcomeStatus.TIMEOUT if is_to else SolverOutcomeStatus.REJECTED
        return PathDecompLeanCertOutcome(
            st, msg_lc, cnf_sha256=cnf_sha, drat_sha256=drat_sha, lrat_sha256=lrat_sha
        )
    try:
        proof_source, strategy = render_path_decomp_disproof_from_lrat(
            vertices=sms_spec.vertices, edges=witness_edges, max_paths=prop.max_paths,
            num_vars=num_vars, clauses=clauses, lrat_text=lrat_path.read_text(encoding="utf-8"),
            target_variant=target_variant,
        )
    except ValueError as exc:
        return PathDecompLeanCertOutcome(
            SolverOutcomeStatus.REJECTED,
            f"Failed to render Lean path-decomposition disproof: {exc}",
            cnf_sha256=cnf_sha, drat_sha256=drat_sha, lrat_sha256=lrat_sha,
        )
    proof_path = stage_dir / LEAN_DISPROOF_PROOF_FILENAME
    proof_path.write_text(proof_source, encoding="utf-8")
    proof_sha = compute_sha256(proof_path)
    sk_dir = stage_dir / LEAN_DISPROOF_SECOND_KERNEL_SUBDIR
    sk_dir.mkdir(parents=True, exist_ok=True)
    with tracer.span("lean_dual_kernel_disproof"):
        report = verify_shared_lean_proof(
            lock=resolved.lock, statement_root=resolved.statement_root, proof_file=proof_path,
            proof_module=DISPROOF_PROOF_MODULE, proof_declaration=DISPROOF_PROOF_DECLARATION,
            lean_base_dir=resolved.lean_base_dir,
            run_cmd=make_deadline_command_runner(time.monotonic() + budget.remaining()),
            second_kernel_artifact_dir=sk_dir,
        )
    if not report.passed:
        st = SolverOutcomeStatus.TIMEOUT if budget.exhausted() else SolverOutcomeStatus.REJECTED
        raw_diag = format_stderr_excerpt(report.stderr, report.stdout, max_chars=400) or ""
        err_idx = raw_diag.find("error:")
        snippet = (raw_diag[err_idx:] if err_idx >= 0 else raw_diag)[:400]
        err_msg = (
            f"Lean dual-kernel disproof verification failed ({report.failure_summary()}): {snippet}"
        )
        return PathDecompLeanCertOutcome(
            st, err_msg, cnf_sha256=cnf_sha, drat_sha256=drat_sha,
            lrat_sha256=lrat_sha, proof_sha256=proof_sha,
        )
    assert report.axiom_check is not None and report.dual_kernel_receipt is not None
    report_path = stage_dir / LEAN_DISPROOF_REPORT_FILENAME
    report_path.write_text(report.model_dump_json(indent=2) + "\n", encoding="utf-8")
    report_sha = compute_sha256(report_path)
    receipt = PathDecompLeanReceipt(
        target_variant=target_variant, problem_key=problem_key, vertices=sms_spec.vertices,
        max_paths=prop.max_paths, witness_edges=witness_edges, cnf_sha256=cnf_sha,
        drat_sha256=drat_sha, lrat_sha256=lrat_sha, proof_strategy=strategy,
        statement_lean_sha256=resolved.entry.statement_lean_sha256,
        lock_json_sha256=resolved.entry.lock_json_sha256,
        proof_lean_sha256=proof_sha, lean_report_sha256=report_sha,
        axioms=report.axiom_check.axioms,
        second_kernel_status=report.dual_kernel_receipt.second_kernel_status,
    )
    receipt_path = stage_dir / LEAN_DISPROOF_RECEIPT_FILENAME
    receipt_path.write_text(receipt.model_dump_json(indent=2) + "\n", encoding="utf-8")
    receipt_sha = compute_sha256(receipt_path)
    sk_files = tuple(sorted(p.name for p in sk_dir.iterdir() if p.is_file()))
    return PathDecompLeanCertOutcome(
        error_status=None,
        detail=(
            f"Dual-kernel certified Lean disproof of {target_variant} ({problem_key}) "
            f"on n={sms_spec.vertices}, k={prop.max_paths} via {strategy} + nanoda_bin"
        ),
        cnf_sha256=cnf_sha, drat_sha256=drat_sha, lrat_sha256=lrat_sha,
        proof_sha256=proof_sha, report_sha256=report_sha, receipt_sha256=receipt_sha,
        second_kernel_files=sk_files,
    )


def verify_path_decomp_lean_disproof_on_disk(
    artifact: SmsArtifact,
    spec: SmsGraphSpec,
    artifact_dir: Path,
    *,
    which_fn: WhichFn = shutil.which,
    timeout_seconds: float = 60.0,
    max_memory_mb: int = 2048,
    repo_root: Path | None = None,
    replay_lean: bool = True,
) -> tuple[bool, str]:
    """Independently replay-verify a sealed Lean path-decomposition disproof bundle on disk."""
    assert spec.lean_disproof_target is not None
    assert spec.universal_property is not None
    target_variant = spec.lean_disproof_target
    prop = spec.universal_property
    if artifact.lean_disproof_target != target_variant:
        return False, "SmsArtifact.lean_disproof_target does not match spec.lean_disproof_target"
    if (
        artifact.witness_refutation_lrat_sha256 is None
        or artifact.lean_disproof_proof_sha256 is None
        or artifact.lean_disproof_report_sha256 is None
        or artifact.lean_disproof_receipt_sha256 is None
    ):
        return False, "SmsArtifact missing required Lean disproof artifact SHA-256 digests"

    try:
        resolved = resolve_path_decomp_target_lock(
            target_variant,
            problem_key=artifact.problem_key,
            connected=spec.connected,
            repo_root=repo_root,
        )
    except ValueError as exc:
        return False, str(exc)

    bound_err = _check_path_bound(spec.vertices, prop.max_paths)
    if bound_err is not None:
        return False, bound_err

    cnf_path = artifact_dir / "witness_refutation.cnf"
    num_vars, clauses = encode_per_graph_property_cnf(spec.vertices, artifact.witness_edges, prop)
    expected_cnf_sha = hashlib.sha256(
        format_dimacs_cnf(num_vars, clauses).encode("utf-8")
    ).hexdigest()
    if artifact.witness_refutation_cnf_sha256 != expected_cnf_sha:
        return (
            False,
            "SmsArtifact.witness_refutation_cnf_sha256 does not match deterministic CNF encoding",
        )
    ok_cnf, cnf_msg = check_sms_regular_sha(cnf_path, expected_cnf_sha, "Witness refutation CNF")
    if not ok_cnf:
        return False, cnf_msg

    lrat_path = artifact_dir / WITNESS_LRAT_FILENAME
    proof_path = artifact_dir / LEAN_DISPROOF_PROOF_FILENAME
    report_path = artifact_dir / LEAN_DISPROOF_REPORT_FILENAME
    receipt_path = artifact_dir / LEAN_DISPROOF_RECEIPT_FILENAME
    for path, expected_sha, label in (
        (lrat_path, artifact.witness_refutation_lrat_sha256, "Witness refutation LRAT"),
        (proof_path, artifact.lean_disproof_proof_sha256, "Lean disproof proof"),
        (report_path, artifact.lean_disproof_report_sha256, "Lean disproof report"),
        (receipt_path, artifact.lean_disproof_receipt_sha256, "Lean disproof receipt"),
    ):
        ok_sha, sha_msg = check_sms_regular_sha(path, expected_sha, label)
        if not ok_sha:
            return False, sha_msg

    receipt = PathDecompLeanReceipt.model_validate_json(receipt_path.read_text(encoding="utf-8"))
    ok_rm, rm_msg = verify_path_decomp_receipt_matches(
        receipt=receipt,
        target_variant=target_variant,
        problem_key=artifact.problem_key,
        vertices=spec.vertices,
        max_paths=prop.max_paths,
        witness_edges=artifact.witness_edges,
        cnf_sha256=artifact.witness_refutation_cnf_sha256,
        drat_sha256=artifact.witness_refutation_drat_sha256,
        lrat_sha256=artifact.witness_refutation_lrat_sha256,
        statement_lean_sha256=resolved.entry.statement_lean_sha256,
        lock_json_sha256=resolved.entry.lock_json_sha256,
        proof_lean_sha256=artifact.lean_disproof_proof_sha256,
        lean_report_sha256=artifact.lean_disproof_report_sha256,
    )
    if not ok_rm:
        return False, rm_msg

    try:
        expected_proof_src, expected_strategy = render_path_decomp_disproof_from_lrat(
            vertices=spec.vertices,
            edges=artifact.witness_edges,
            max_paths=prop.max_paths,
            num_vars=num_vars,
            clauses=clauses,
            lrat_text=lrat_path.read_text(encoding="utf-8"),
            target_variant=target_variant,
        )
    except ValueError as exc:
        return False, f"Failed to re-render Lean path-decomposition disproof: {exc}"
    if proof_path.read_bytes() != expected_proof_src.encode("utf-8"):
        return (
            False,
            "PathDecompDisproof.lean bytes do not match deterministic rendering "
            "from retained graph, k, CNF, and LRAT",
        )

    saved_report = SharedLeanVerificationReport.model_validate_json(
        report_path.read_text(encoding="utf-8")
    )
    ok_sk, sk_msg = verify_retained_second_kernel_files(artifact_dir, saved_report)
    if not ok_sk:
        return False, sk_msg
    ok_sb, sb_msg = verify_path_decomp_report_binding(
        report=saved_report,
        receipt=receipt,
        lock=resolved.lock,
        expected_proof_sha=artifact.lean_disproof_proof_sha256,
        expected_strategy=expected_strategy,
        label="Saved",
    )
    if not ok_sb:
        return False, sb_msg

    missing_msg = check_required_binaries(REQUIRED_KERNEL_LRAT_BINARIES, which_fn=which_fn)
    if missing_msg is not None:
        return False, missing_msg
    lrat_bin = which_fn("lrat-check")
    assert lrat_bin is not None

    budget = MonotonicBudget.start(max(0.05, timeout_seconds))
    ok_lc, _to_lc, msg_lc = _run_lrat_check_bounded(
        cnf_path=cnf_path, lrat_path=lrat_path, lrat_check_bin=lrat_bin,
        timeout_seconds=budget.remaining(), max_memory_mb=max_memory_mb,
    )
    if not ok_lc:
        return False, msg_lc

    if not replay_lean:
        return (
            True,
            f"Verified staged Lean disproof bundle digests and deterministic rendering "
            f"(Lean not re-run here; replay_lean=False) for {target_variant} "
            f"({artifact.problem_key}) on n={spec.vertices}, k={prop.max_paths}",
        )

    replayed = verify_shared_lean_proof(
        lock=resolved.lock, statement_root=resolved.statement_root, proof_file=proof_path,
        proof_module=DISPROOF_PROOF_MODULE, proof_declaration=DISPROOF_PROOF_DECLARATION,
        lean_base_dir=resolved.lean_base_dir,
        run_cmd=make_deadline_command_runner(time.monotonic() + budget.remaining()),
    )
    assert saved_report.dual_kernel_receipt is not None
    ok_rb, rb_msg = verify_path_decomp_report_binding(
        report=replayed, receipt=receipt, lock=resolved.lock,
        expected_proof_sha=artifact.lean_disproof_proof_sha256,
        expected_strategy=expected_strategy, label="Replayed",
        expected_export_sha=saved_report.dual_kernel_receipt.export_ndjson_sha256,
    )
    if not ok_rb:
        return False, rb_msg
    assert replayed.axiom_check is not None
    return (
        True,
        f"Independently replayed dual-kernel Lean disproof of {target_variant} "
        f"({artifact.problem_key}) on n={spec.vertices}, k={prop.max_paths} "
        f"(axioms={list(replayed.axiom_check.axioms)}, nanoda_bin=PASS)",
    )
