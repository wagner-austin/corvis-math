"""SMS graph6 canonicalization (`nauty-labelg`) and pure-CNF DRAT UNSAT certification.

Extracted from `graph_sms.py` to keep `GraphSmsSolverPlugin` modular and below the 500-line
ratchet with a one-way dependency: `graph_sms` -> `graph_sms_drat` -> `graph_sms_encoding`.
"""

from __future__ import annotations

import shlex
from pathlib import Path

from erdos_verifier.lock import compute_sha256
from math_engine.solvers.contracts import (
    MonotonicBudget,
    SolverOutcomeStatus,
    run_process_group_bounded,
)
from math_engine.solvers.graph_sms_encoding import (
    SmsGraphSpec,
    verify_sms_sym_clauses_json,
)
from math_engine.solvers.graph_sms_verify import WhichFn
from math_engine.solvers.sat_drat import format_dimacs_cnf
from math_engine.telemetry import TraceCollector


def canonicalize_witness_g6(
    witness_g6: str, labelg_bin: str, *, budget: MonotonicBudget, max_memory_mb: int
) -> tuple[str | None, str]:
    """Canonicalize a graph6 witness via `nauty-labelg -q` within `budget`."""
    rem = budget.remaining()
    if rem <= 0.0:
        return None, "Combined wall-time budget exhausted before nauty-labelg"
    cmd = ["sh", "-c", f"printf '%s\\n' {shlex.quote(witness_g6)} | {shlex.quote(labelg_bin)} -q"]
    rc, out_b, err_b = run_process_group_bounded(
        cmd, timeout_seconds=rem, max_memory_mb=max_memory_mb
    )
    if rc != 0:
        return None, f"nauty-labelg failed (rc={rc}): {err_b.decode('utf-8', 'replace')[:120]}"
    canon = out_b.decode("utf-8", errors="replace").strip()
    return (canon, "ok") if canon else (None, "nauty-labelg returned empty output")


def prove_pure_cnf_sms_unsat(
    *,
    sms_spec: SmsGraphSpec,
    num_vars: int,
    base_clauses: tuple[tuple[int, ...], ...],
    stage_dir: Path,
    sym_json_path: Path,
    which_fn: WhichFn,
    budget: MonotonicBudget,
    max_memory_mb: int,
    tracer: TraceCollector,
) -> tuple[SolverOutcomeStatus | None, str, str | None, int, str | None, str | None]:
    """Certify pure-CNF SMS UNSAT by checking `sym_clauses.json` + Kissat DRAT."""
    kissat_bin = which_fn("kissat")
    drat_bin = which_fn("drat-trim")
    if kissat_bin is None or drat_bin is None:
        return (
            SolverOutcomeStatus.UNSUPPORTED,
            "kissat and drat-trim are required to certify pure-CNF SMS UNSAT",
            None,
            0,
            None,
            None,
        )
    if not sym_json_path.is_file():
        return (
            SolverOutcomeStatus.REJECTED,
            "smsg claimed UNSAT without emitting sym_clauses.json",
            None,
            0,
            None,
            None,
        )
    ok_sc, sym_dimacs, sc_msg = verify_sms_sym_clauses_json(
        sym_json_path.read_text(encoding="utf-8"), sms_spec.vertices
    )
    if not ok_sc:
        return (
            SolverOutcomeStatus.REJECTED,
            f"smsg emitted unsound symmetry clause: {sc_msg}",
            None,
            0,
            None,
            None,
        )
    sym_sha = compute_sha256(sym_json_path)
    aug_path = stage_dir / "augmented.cnf"
    aug_path.write_text(
        format_dimacs_cnf(num_vars, base_clauses + sym_dimacs), encoding="utf-8"
    )
    aug_sha = compute_sha256(aug_path)
    drat_path = stage_dir / "unsat.drat"
    k_rem = budget.remaining()
    if k_rem <= 0.0:
        return (
            SolverOutcomeStatus.TIMEOUT,
            "Combined wall-time budget exhausted before Kissat SMS DRAT proof",
            sym_sha,
            len(sym_dimacs),
            aug_sha,
            None,
        )
    with tracer.span("kissat_sms_drat"):
        k_rc, _k_out, k_err = run_process_group_bounded(
            [kissat_bin, "--no-binary", str(aug_path), str(drat_path)],
            timeout_seconds=k_rem,
            max_memory_mb=max_memory_mb,
        )
    if k_rc == 124 or budget.exhausted():
        return (
            SolverOutcomeStatus.TIMEOUT,
            "Kissat DRAT certification of SMS augmented CNF exceeded wall budget",
            sym_sha,
            len(sym_dimacs),
            aug_sha,
            None,
        )
    if k_rc != 20 or not drat_path.is_file():
        return (
            SolverOutcomeStatus.REJECTED,
            f"Kissat did not refute SMS augmented CNF (rc={k_rc}): "
            f"{k_err.decode('utf-8', 'replace')[:120]}",
            sym_sha,
            len(sym_dimacs),
            aug_sha,
            None,
        )
    return None, "ok", sym_sha, len(sym_dimacs), aug_sha, compute_sha256(drat_path)
