"""Cohesive 2QBF/QCIR witness-refutation producer & independent verifier helpers for SMS.

Keeps `graph_sms.py` and `graph_sms_verify.py` modular and below the 500-line ratchet while
enforcing zero-trust per-graph CNF + `drat-trim` DRAT certification for every SAT witness
emitted under `SmsGraphSpec(mode="universal_property")`.
"""

from __future__ import annotations

import hashlib
import time
from collections.abc import Callable
from pathlib import Path

from erdos_verifier.lock import compute_sha256
from math_engine.solvers.contracts import (
    MonotonicBudget,
    SolverOutcomeStatus,
    run_process_group_bounded,
)
from math_engine.solvers.graph_path_decomp import (
    UniversalPropertySpec,
    encode_per_graph_property_cnf,
    encode_universal_property_qcir,
)
from math_engine.solvers.graph_sms_encoding import SmsArtifact, SmsGraphSpec
from math_engine.solvers.sat_cnc_verify import verify_drat_proof_bounded
from math_engine.solvers.sat_drat import format_dimacs_cnf
from math_engine.telemetry import TraceCollector

WhichFn = Callable[[str], str | None]


def check_sms_regular_sha(path: Path, expected_sha: str, label: str) -> tuple[bool, str]:
    """Verify `path` is a regular non-symlink file matching `expected_sha`."""
    if path.is_symlink() or not path.is_file():
        return False, f"{label} missing or symlink: {path.name!r}"
    actual = compute_sha256(path)
    if actual != expected_sha:
        return False, f"{label} SHA-256 mismatch: expected {expected_sha[:16]} got {actual[:16]}"
    return True, "ok"


def prepare_universal_property_qcir(
    sms_spec: SmsGraphSpec,
    *,
    base_num_vars: int,
    stage_dir: Path,
    tracer: TraceCollector,
) -> tuple[str | None, str | None]:
    """Emit `property.qcir` for `universal_property` specs; return `(None, None)` otherwise."""
    if sms_spec.mode != "universal_property":
        return None, None
    assert sms_spec.universal_property is not None
    with tracer.span("encode_sms_qcir", detail=sms_spec.universal_property.kind):
        qcir_path = stage_dir / "property.qcir"
        qcir_path.write_text(
            encode_universal_property_qcir(
                sms_spec.vertices,
                sms_spec.universal_property,
                first_universal_var=base_num_vars + 1,
            ),
            encoding="utf-8",
        )
        return str(qcir_path), compute_sha256(qcir_path)


def collect_sms_artifact_hashes(
    *,
    artifact_sha: str,
    base_cnf_sha: str,
    smsg_sha: str,
    qcir_sha: str | None,
    witness_cnf_sha: str | None,
    witness_drat_sha: str | None,
    drat_sha: str | None,
    witness_lrat_sha: str | None = None,
    lean_proof_sha: str | None = None,
    lean_report_sha: str | None = None,
    lean_receipt_sha: str | None = None,
) -> dict[str, str]:
    """Assemble deterministic artifact digest map for verified `GraphSmsSolverPlugin` results."""
    hashes: dict[str, str] = {
        "graph_sms_artifact.json": artifact_sha,
        "base.cnf": base_cnf_sha,
        "smsg": smsg_sha,
    }
    if qcir_sha is not None:
        hashes["property.qcir"] = qcir_sha
    if witness_cnf_sha is not None and witness_drat_sha is not None:
        hashes["witness_refutation.cnf"] = witness_cnf_sha
        hashes["witness_refutation.drat"] = witness_drat_sha
    if witness_lrat_sha is not None:
        hashes["witness_refutation.lrat"] = witness_lrat_sha
    if lean_proof_sha is not None:
        hashes["PathDecompDisproof.lean"] = lean_proof_sha
    if lean_report_sha is not None:
        hashes["lean_disproof_report.json"] = lean_report_sha
    if lean_receipt_sha is not None:
        hashes["lean_disproof_receipt.json"] = lean_receipt_sha
    if drat_sha is not None:
        hashes["unsat.drat"] = drat_sha
    return hashes


def prove_witness_property_refutation(
    *,
    vertices: int,
    witness_edges: tuple[tuple[int, int], ...],
    prop: UniversalPropertySpec,
    stage_dir: Path,
    which_fn: WhichFn,
    budget: MonotonicBudget,
    max_memory_mb: int,
    tracer: TraceCollector,
) -> tuple[SolverOutcomeStatus | None, str, str | None, str | None]:
    """Build per-graph certificate CNF for `witness_edges` and emit Kissat DRAT refutation."""
    kissat_bin = which_fn("kissat")
    drat_bin = which_fn("drat-trim")
    if kissat_bin is None or drat_bin is None:
        return (
            SolverOutcomeStatus.UNSUPPORTED,
            "kissat and drat-trim are required to certify universal_property SAT witnesses",
            None,
            None,
        )
    with tracer.span("encode_witness_refutation_cnf"):
        num_vars, clauses = encode_per_graph_property_cnf(vertices, witness_edges, prop)
        cnf_path = stage_dir / "witness_refutation.cnf"
        cnf_path.write_text(format_dimacs_cnf(num_vars, clauses), encoding="utf-8")
        cnf_sha = compute_sha256(cnf_path)

    rem = budget.remaining()
    if rem <= 0.0:
        return (
            SolverOutcomeStatus.TIMEOUT,
            "Combined wall-time budget exhausted before Kissat witness refutation",
            cnf_sha,
            None,
        )
    drat_path = stage_dir / "witness_refutation.drat"
    with tracer.span("kissat_witness_refutation_drat"):
        rc, _out_b, err_b = run_process_group_bounded(
            [kissat_bin, "--no-binary", str(cnf_path), str(drat_path)],
            timeout_seconds=rem,
            max_memory_mb=max_memory_mb,
        )
    if rc == 124 or budget.exhausted():
        return (
            SolverOutcomeStatus.TIMEOUT,
            "Kissat witness refutation DRAT proof exceeded combined wall budget",
            cnf_sha,
            None,
        )
    if rc == 10:
        return (
            SolverOutcomeStatus.REJECTED,
            "Planted or wrong universal_property witness: per-graph certificate CNF is SAT",
            cnf_sha,
            None,
        )
    if rc != 20 or not drat_path.is_file():
        err_s = err_b.decode("utf-8", errors="replace").strip()[:120]
        return (
            SolverOutcomeStatus.REJECTED,
            f"Kissat did not refute per-graph witness CNF (rc={rc}): {err_s}",
            cnf_sha,
            None,
        )
    return None, "ok", cnf_sha, compute_sha256(drat_path)


def verify_qcir_file_binding(
    spec: SmsGraphSpec,
    base_num_vars: int,
    artifact: SmsArtifact,
    artifact_dir: Path,
) -> tuple[bool, str]:
    """Independently reconstruct `property.qcir` and verify its digest against disk."""
    assert spec.universal_property is not None
    if artifact.qcir_sha256 is None:
        return False, "universal_property artifact missing qcir_sha256"
    expected_qcir = encode_universal_property_qcir(
        spec.vertices, spec.universal_property, first_universal_var=base_num_vars + 1
    )
    expected_sha = hashlib.sha256(expected_qcir.encode("utf-8")).hexdigest()
    if artifact.qcir_sha256 != expected_sha:
        return False, "SmsArtifact.qcir_sha256 does not match deterministic QCIR encoding"
    return check_sms_regular_sha(artifact_dir / "property.qcir", expected_sha, "SMS property QCIR")


def verify_universal_property_witness(
    artifact: SmsArtifact,
    spec: SmsGraphSpec,
    edges: tuple[tuple[int, int], ...],
    artifact_dir: Path,
    *,
    which_fn: WhichFn,
    deadline: float,
    max_memory_mb: int,
) -> tuple[bool, str]:
    """Independently rebuild per-graph CNF for witness G and check DRAT via `drat-trim`."""
    assert spec.universal_property is not None
    if (
        artifact.witness_refutation_cnf_sha256 is None
        or artifact.witness_refutation_drat_sha256 is None
    ):
        return (
            False,
            "universal_property sat_witness missing witness_refutation CNF/DRAT hashes",
        )
    num_vars, clauses = encode_per_graph_property_cnf(
        spec.vertices, edges, spec.universal_property
    )
    expected_cnf = format_dimacs_cnf(num_vars, clauses)
    expected_cnf_sha = hashlib.sha256(expected_cnf.encode("utf-8")).hexdigest()
    if artifact.witness_refutation_cnf_sha256 != expected_cnf_sha:
        return (
            False,
            "witness_refutation_cnf_sha256 does not match independently rebuilt per-graph CNF",
        )
    cnf_path = artifact_dir / "witness_refutation.cnf"
    ok_c, msg_c = check_sms_regular_sha(cnf_path, expected_cnf_sha, "Witness refutation CNF")
    if not ok_c:
        return False, msg_c
    drat_path = artifact_dir / "witness_refutation.drat"
    ok_d, msg_d = check_sms_regular_sha(
        drat_path, artifact.witness_refutation_drat_sha256, "Witness refutation DRAT"
    )
    if not ok_d:
        return False, msg_d
    drat_bin = which_fn("drat-trim")
    if drat_bin is None:
        return False, "drat-trim binary unavailable for universal_property witness replay"
    ok_v, _to_v, msg_v = verify_drat_proof_bounded(
        cnf_path,
        drat_path,
        drat_trim_bin=drat_bin,
        timeout_seconds=deadline - time.monotonic(),
        max_memory_mb=max_memory_mb,
    )
    if not ok_v:
        return False, f"Witness DRAT refutation rejected: {msg_v}"
    return (
        True,
        f"Independently verified universal_property ({spec.universal_property.kind}, "
        f"max_paths={spec.universal_property.max_paths}) witness on n={spec.vertices} "
        f"via per-graph CNF + drat-trim ('s VERIFIED')",
    )


def certify_universal_witness_if_needed(
    *,
    sms_spec: SmsGraphSpec,
    witness_edges: tuple[tuple[int, int], ...],
    stage_dir: Path,
    which_fn: WhichFn,
    budget: MonotonicBudget,
    max_memory_mb: int,
    tracer: TraceCollector,
    publish_names: list[str],
) -> tuple[SolverOutcomeStatus | None, str, str | None, str | None]:
    """Run per-graph Kissat DRAT refutation when `sms_spec.mode == 'universal_property'`."""
    if sms_spec.mode != "universal_property":
        return None, "ok", None, None
    assert sms_spec.universal_property is not None
    p_err, p_msg, cnf_sha, drat_sha = prove_witness_property_refutation(
        vertices=sms_spec.vertices,
        witness_edges=witness_edges,
        prop=sms_spec.universal_property,
        stage_dir=stage_dir,
        which_fn=which_fn,
        budget=budget,
        max_memory_mb=max_memory_mb,
        tracer=tracer,
    )
    if p_err is None:
        publish_names.extend(["witness_refutation.cnf", "witness_refutation.drat"])
    return p_err, p_msg, cnf_sha, drat_sha
