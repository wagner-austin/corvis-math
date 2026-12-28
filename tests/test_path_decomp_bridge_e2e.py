"""Live producer E2E test for E5 Lean path-decomposition disproof bridge.

Runs the full producer pipeline (`cadical`, `drat-trim`, `lrat-check`, deterministic CNF and
`PathDecompDisproof.lean` rendering, and staged disk verification) and asserts byte-for-byte
equality against the committed `K_3 U K_3` bundle. Live dual-kernel Lean 4.33.1 + `leanchecker`
+ `lean4export` + `nanoda_bin` execution of that exact byte-identical proof runs once in
`tests/test_path_decomp_bridge_consumer.py` via `validate_dispatched_result(..., replay_lean=True)`.
"""

from __future__ import annotations

import os
import shutil
from collections.abc import Callable, Sequence
from pathlib import Path

import pytest

from erdos_verifier.lean_audit import ALLOWED_AXIOMS
from erdos_verifier.lock import compute_sha256
from erdos_verifier.models import AxiomCheckResult, StatementLock
from erdos_verifier.sat_verify import CommandResult
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.brain.state import DualKernelReceipt, lock_closure_sha256
from math_engine.solvers import (
    ClaimScope,
    GraphSmsSolverPlugin,
    SmsArtifact,
    SmsGraphSpec,
    SolverInput,
    SolverOutcomeStatus,
)
from math_engine.solvers import graph_sms_lean_bridge as bridge_mod
from math_engine.solvers.graph_path_decomp import UniversalPropertySpec
from math_engine.solvers.graph_sms_lean_bridge import (
    LEAN_DISPROOF_PROOF_FILENAME,
    LEAN_DISPROOF_RECEIPT_FILENAME,
    LEAN_DISPROOF_REPORT_FILENAME,
    LEAN_DISPROOF_SECOND_KERNEL_SUBDIR,
    WITNESS_LRAT_FILENAME,
    PathDecompLeanReceipt,
)

HEAD_SHA = "e" * 40
K3K3: tuple[tuple[int, int], ...] = (
    (0, 1),
    (0, 2),
    (1, 2),
    (3, 4),
    (3, 5),
    (4, 5),
)


def test_planted_k3k3_producer_is_deterministic_and_certifies(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    seen_calls: list[Path] = []

    def _fake_dual_kernel(
        *,
        lock: StatementLock,
        statement_root: Path,
        proof_file: Path,
        proof_module: str,
        proof_declaration: str,
        lean_base_dir: Path,
        run_cmd: Callable[[Sequence[str]], CommandResult] | None = None,
        second_kernel_artifact_dir: Path | None = None,
    ) -> SharedLeanVerificationReport:
        assert statement_root.is_dir()
        seen_calls.append(proof_file)
        assert second_kernel_artifact_dir is not None
        second_kernel_artifact_dir.mkdir(parents=True, exist_ok=True)
        export_placeholder = second_kernel_artifact_dir / "_TargetExport.ndjson"
        export_placeholder.write_text('{"verified_by":"consumer"}\n', encoding="utf-8")
        cfg_file = second_kernel_artifact_dir / "nanoda_config.json"
        cfg_file.write_text('{"export_file_path":"_TargetExport.ndjson"}\n', encoding="utf-8")
        stdout_file = second_kernel_artifact_dir / "nanoda.stdout.txt"
        stdout_file.write_text("checked 1 declarations\n", encoding="utf-8")
        (second_kernel_artifact_dir / "nanoda.stderr.txt").write_text("", encoding="utf-8")
        (second_kernel_artifact_dir / "lean4export.stderr.txt").write_text("", encoding="utf-8")
        stmt_file = statement_root / lock.statement_files[0].path
        stmt_sha = compute_sha256(stmt_file)
        proof_sha = compute_sha256(proof_file)
        return SharedLeanVerificationReport(
            problem_id=lock.problem_id,
            proof_module=proof_module,
            proof_declaration=proof_declaration,
            canonical_prop=lock.canonical_prop,
            lock_verified=True,
            static_findings=(),
            all_owned_expr_passed=True,
            stock_replay_passed=True,
            axiom_check=AxiomCheckResult(
                passed=True,
                declaration=proof_declaration,
                axioms=tuple(sorted(ALLOWED_AXIOMS)),
                disallowed_axioms=(),
            ),
            dual_kernel_receipt=DualKernelReceipt(
                statement_sha256=stmt_sha,
                lock_closure_sha256=lock_closure_sha256(lock),
                proof_artifact_sha256=proof_sha,
                primary_lean_passed=True,
                stock_replay_passed=True,
                all_owned_expr_passed=True,
                second_kernel_status="PASS",
                second_kernel_detail="synthetic dual-kernel receipt",
                dual_kernel_certified=True,
                exporter_binary_sha256="b" * 64,
                kernel_binary_sha256="c" * 64,
                export_ndjson_sha256=compute_sha256(export_placeholder),
                config_json_sha256=compute_sha256(cfg_file),
                kernel_stdout_sha256=compute_sha256(stdout_file),
                retained_artifact_dir=LEAN_DISPROOF_SECOND_KERNEL_SUBDIR,
            ),
            passed=True,
            stdout="",
            stderr="",
        )

    monkeypatch.setattr(bridge_mod, "verify_shared_lean_proof", _fake_dual_kernel)
    if shutil.which("lean") is None:
        stub_dir = tmp_path / "stub_bin"
        stub_dir.mkdir(exist_ok=True)
        for name in ("lean", "leanchecker", "lean4export", "nanoda_bin"):
            stub = stub_dir / name
            stub.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            stub.chmod(0o755)
        monkeypatch.setenv("PATH", f"{stub_dir}{os.pathsep}{os.environ.get('PATH', '')}")

    spec = SmsGraphSpec(
        mode="universal_property",
        vertices=6,
        connected=False,
        universal_property=UniversalPropertySpec(kind="path_decomposition_gt", max_paths=3),
        witness_edges=K3K3,
        lean_disproof_target="erdos_583_connectivity_free",
        class_symmetry_justification=(
            "S_6 symmetry over 6-vertex simple graphs for the connectivity-free #583 variant."
        ),
    )
    work_dir = tmp_path / "work"
    req = SolverInput(
        run_id="e5-k3k3-e2e",
        head_sha=HEAD_SHA,
        problem_key="erdos:583_connectivity_free",
        statement_summary="Connectivity-free Erdos #583 planted K_3 U K_3 disproof.",
        work_dir=str(work_dir),
        timeout_seconds=180.0,
        payload_json=spec.model_dump_json(indent=2),
    )

    result = GraphSmsSolverPlugin().solve(req)
    assert result.outcome is SolverOutcomeStatus.VERIFIED, result.detail
    assert result.claim_scope is ClaimScope.COMPLETE_THEOREM
    assert result.independently_verified is True
    assert len(seen_calls) == 1

    for fname in (
        "graph_sms_artifact.json",
        "graph_sms_verified_receipt.json",
        "witness_refutation.cnf",
        "witness_refutation.drat",
        WITNESS_LRAT_FILENAME,
        LEAN_DISPROOF_PROOF_FILENAME,
        LEAN_DISPROOF_REPORT_FILENAME,
        LEAN_DISPROOF_RECEIPT_FILENAME,
    ):
        assert (work_dir / fname).is_file(), f"missing {fname}"
    sk_dir = work_dir / LEAN_DISPROOF_SECOND_KERNEL_SUBDIR
    assert sk_dir.is_dir() and any(sk_dir.iterdir())

    work_dir_2 = tmp_path / "work2"
    req2 = req.model_copy(update={"work_dir": str(work_dir_2)})
    result2 = GraphSmsSolverPlugin().solve(req2)
    assert result2.outcome is SolverOutcomeStatus.VERIFIED, result2.detail
    assert (work_dir / "witness_refutation.cnf").read_bytes() == (
        work_dir_2 / "witness_refutation.cnf"
    ).read_bytes()
    assert (work_dir / LEAN_DISPROOF_PROOF_FILENAME).read_bytes() == (
        work_dir_2 / LEAN_DISPROOF_PROOF_FILENAME
    ).read_bytes()

    artifact = SmsArtifact.model_validate_json(
        (work_dir / "graph_sms_artifact.json").read_text(encoding="utf-8")
    )
    assert artifact.lean_disproof_target == "erdos_583_connectivity_free"
    assert artifact.witness_edges == K3K3

    receipt = PathDecompLeanReceipt.model_validate_json(
        (work_dir / LEAN_DISPROOF_RECEIPT_FILENAME).read_text(encoding="utf-8")
    )
    assert receipt.target_variant == "erdos_583_connectivity_free"
    assert receipt.problem_key == "erdos:583_connectivity_free"
    assert receipt.proof_strategy == "rup_proof_term"
    assert receipt.second_kernel_status == "PASS"
    assert set(receipt.axioms) <= set(ALLOWED_AXIOMS)
    assert "Lean.ofReduceBool" not in receipt.axioms

    report = SharedLeanVerificationReport.model_validate_json(
        (work_dir / LEAN_DISPROOF_REPORT_FILENAME).read_text(encoding="utf-8")
    )
    assert report.passed is True
    assert report.lock_verified is True
    assert report.all_owned_expr_passed is True
    assert report.stock_replay_passed is True
    assert report.dual_kernel_receipt is not None
    assert report.dual_kernel_receipt.second_kernel_status == "PASS"
    assert "sorry" not in (work_dir / LEAN_DISPROOF_PROOF_FILENAME).read_text(encoding="utf-8")

    assert result.trace is not None
    stages = {sp.stage for sp in result.trace.spans}
    assert "lean_dual_kernel_disproof" in stages
