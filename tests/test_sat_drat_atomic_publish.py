"""Atomic publication and prior-bundle preservation controls for SatDratSolverPlugin."""

from __future__ import annotations

import errno
import hashlib
import json
import os
from collections.abc import Sequence
from pathlib import Path

import pytest

import math_engine.solvers.sat_lrat_producer as lrat_prod_mod
from erdos_verifier.sat_verify import CommandResult
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.batch_encodings import encode_dissociated_positive_box_cnf
from math_engine.brain.state import DualKernelReceipt
from math_engine.catalog.models import SolverFamily
from math_engine.solvers.atomic_publish import atomic_publish_bundle
from math_engine.solvers.contracts import MonotonicBudget, SolverInput, SolverOutcomeStatus
from math_engine.solvers.receipt_verify import verify_receipt_for_request_budgeted
from math_engine.solvers.sat_drat import SatDratSolverPlugin, SatProblemSpec
from math_engine.solvers.sat_lrat_lean import LratKernelVerifyOutcome
from math_engine.solvers.sat_lrat_models import (
    LratSweepCaseSpec,
    LratSweepManifest,
    SatLratKernelConfig,
    classify_replay_memory_error,
    classify_replay_os_error,
    verify_retained_second_kernel_files,
)
from math_engine.solvers.sat_lrat_parse import SECOND_KERNEL_LRAT_DIR
from math_engine.solvers.sat_lrat_producer import stage_unsat_lrat_kernel_bundle
from math_engine.telemetry import TraceCollector


def test_sat_drat_preserves_verified_bundle_across_later_failures_and_publish_rollback(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv(
        "ERDOS_IMAGE_DIGEST",
        os.environ.get("ERDOS_IMAGE_DIGEST", "sha256:" + "a" * 64),
    )
    work_dir = tmp_path / "verified_box"
    cnf_good = encode_dissociated_positive_box_cnf(u_max=25, n_min=8)
    spec_good = SatProblemSpec(
        num_vars=cnf_good.num_vars,
        base_clauses=cnf_good.base_clauses,
        symmetry_clauses=(),
        symmetry_justification=cnf_good.symmetry_justification,
        encoding_bridge_note=cnf_good.encoding_bridge_note,
        require_image_digest=True,
    )
    req_good = SolverInput(
        problem_key="erdos:963",
        run_id="p2-preserve-good",
        head_sha="a" * 40,
        statement_summary="Erdos #963 positive-integer k=3 finite box U=25, n_min=8",
        work_dir=str(work_dir),
        payload_json=spec_good.model_dump_json(),
        timeout_seconds=30.0,
    )
    res_good = SatDratSolverPlugin().solve(req_good)
    assert res_good.outcome is SolverOutcomeStatus.VERIFIED
    assert res_good.independently_verified is True
    out_init = verify_receipt_for_request_budgeted(
        res_good,
        req=req_good,
        expected_solver_id="sat_drat_symmetry",
        expected_family=SolverFamily.SAT_DRAT_SYMMETRY,
    )
    assert out_init.verified, out_init.detail

    before = {p.name: p.read_bytes() for p in work_dir.iterdir() if p.is_file()}
    assert {
        "solver_input_payload.json",
        "problem.cnf",
        "unsat.drat",
        "drat_trim.stdout.txt",
        "sat_verified_receipt.json",
    } <= before.keys()

    cnf_other = encode_dissociated_positive_box_cnf(u_max=4, n_min=3)
    spec_other = SatProblemSpec(
        num_vars=cnf_other.num_vars,
        base_clauses=cnf_other.base_clauses,
        symmetry_clauses=(),
        symmetry_justification=cnf_other.symmetry_justification,
        encoding_bridge_note=cnf_other.encoding_bridge_note,
        require_image_digest=True,
    )

    def _assert_unchanged() -> None:
        after = {p.name: p.read_bytes() for p in work_dir.iterdir() if p.is_file()}
        assert after == before
        out_replay = verify_receipt_for_request_budgeted(
            res_good,
            req=req_good,
            expected_solver_id="sat_drat_symmetry",
            expected_family=SolverFamily.SAT_DRAT_SYMMETRY,
        )
        assert out_replay.verified, out_replay.detail

    # 1. Later unverified symmetry rejection preserves prior bundle
    req_bad_sym = req_good.model_copy(
        update={
            "run_id": "p2-preserve-sym",
            "payload_json": spec_other.model_copy(
                update={"symmetry_clauses": ((1,),)}
            ).model_dump_json(),
        }
    )
    res_sym = SatDratSolverPlugin().solve(req_bad_sym)
    assert res_sym.outcome is SolverOutcomeStatus.REJECTED
    _assert_unchanged()

    # 2. Later CaDiCaL timeout preserves prior bundle
    req_timeout = req_good.model_copy(
        update={"run_id": "p2-preserve-timeout", "payload_json": spec_other.model_dump_json()}
    )
    res_to = SatDratSolverPlugin(run_cmd=lambda _c: CommandResult(124, "", "timeout")).solve(
        req_timeout
    )
    assert res_to.outcome is SolverOutcomeStatus.TIMEOUT
    _assert_unchanged()

    # 3. Later drat-trim rejection preserves prior bundle
    def _forged_drat_runner(cmd: Sequence[str]) -> CommandResult:
        if cmd[0] == "cadical":
            Path(cmd[-1]).write_text("0\n", encoding="utf-8")
            return CommandResult(20, "", "")
        return CommandResult(1, "s NOT VERIFIED\n", "")

    req_bad_drat = req_good.model_copy(
        update={
            "run_id": "p2-preserve-drat",
            "payload_json": spec_other.model_copy(
                update={"expected_mode": "unsat_drat"}
            ).model_dump_json(),
        }
    )
    res_drat = SatDratSolverPlugin(run_cmd=_forged_drat_runner).solve(req_bad_drat)
    assert res_drat.outcome is SolverOutcomeStatus.REJECTED
    _assert_unchanged()

    # 4. Mid-publication OSError rolls back cleanly and preserves prior verified bundle
    replace_calls = 0

    def _boom_on_third(src: Path, dst: Path) -> None:
        nonlocal replace_calls
        replace_calls += 1
        if replace_calls == 3:
            raise OSError("simulated mid-publish disk full")
        os.replace(src, dst)

    req_pub_fail = req_good.model_copy(
        update={"run_id": "p2-preserve-publish", "payload_json": spec_other.model_dump_json()}
    )
    res_pub = SatDratSolverPlugin(publish_replace_fn=_boom_on_third).solve(req_pub_fail)
    assert res_pub.outcome is SolverOutcomeStatus.ERROR
    assert "rolled back cleanly" in res_pub.detail
    _assert_unchanged()


def test_atomic_publish_subdir_and_lrat_models_sweep_producer_boundaries(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Boundary refusals for atomic_publish subdirs, LRAT models/sweep validation, and producer."""
    stage = tmp_path / "stage"
    target = tmp_path / "target"
    stage.mkdir()
    target.mkdir()
    (stage / "a.txt").write_text("a\n", encoding="utf-8")
    (stage / "sub").mkdir()
    (stage / "sub" / "x.txt").write_text("x\n", encoding="utf-8")

    with pytest.raises(ValueError, match="Duplicate subdir"):
        atomic_publish_bundle(
            stage, target, ("a.txt",), subdirs=(("sub", ("x.txt",)), ("sub", ("x.txt",)))
        )
    with pytest.raises(ValueError, match="requires at least one filename"):
        atomic_publish_bundle(stage, target, ("a.txt",), subdirs=(("sub", ()),))
    with pytest.raises(ValueError, match="Staged subdir missing"):
        atomic_publish_bundle(stage, target, ("a.txt",), subdirs=(("missing_sub", ("x.txt",)),))
    with pytest.raises(ValueError, match="Duplicate filename"):
        atomic_publish_bundle(stage, target, ("a.txt",), subdirs=(("sub", ("x.txt", "x.txt")),))
    with pytest.raises(ValueError, match="Staged file missing"):
        atomic_publish_bundle(stage, target, ("a.txt",), subdirs=(("sub", ("no.txt",)),))

    (target / "sub").write_text("not a dir", encoding="utf-8")
    with pytest.raises(ValueError, match="symlink or non-directory subdir"):
        atomic_publish_bundle(stage, target, ("a.txt",), subdirs=(("sub", ("x.txt",)),))
    (target / "sub").unlink()
    (target / "sub").mkdir()
    atomic_publish_bundle(stage, target, ("a.txt",), subdirs=(("sub", ("x.txt",)),))
    assert (target / "sub" / "x.txt").read_text(encoding="utf-8") == "x\n"

    # sat_lrat_models boundaries
    hex_a = "a" * 64
    hex_b = "b" * 64
    c1 = LratSweepCaseSpec(
        case_id="c1",
        problem_key="p1",
        cnf_path="a.cnf",
        drat_path="a.drat",
        expected_cnf_sha256=hex_a,
        expected_drat_sha256=hex_a,
        drat_bytes=2,
        note="unit",
    )
    with pytest.raises(ValueError, match="Duplicate sweep case_id"):
        LratSweepManifest(
            sweep_id="s1", timeout_seconds=10.0, max_memory_mb=512, cases=(c1, c1, c1)
        )

    assert classify_replay_os_error(errno.EIO, "io err", tool="sat").status == "error"
    assert classify_replay_memory_error("oom", tool="sat").status == "resource_limit"

    dual = DualKernelReceipt(
        statement_sha256=hex_a,
        lock_closure_sha256=hex_a,
        proof_artifact_sha256=hex_a,
        primary_lean_passed=True,
        stock_replay_passed=True,
        all_owned_expr_passed=True,
        second_kernel_status="PASS",
        second_kernel_detail="ok",
        dual_kernel_certified=True,
        retained_artifact_dir=SECOND_KERNEL_LRAT_DIR,
        config_json_sha256=hex_a,
        export_ndjson_sha256=hex_a,
        kernel_stdout_sha256=hex_a,
    )
    rep_uncert = SharedLeanVerificationReport(
        problem_id="p1",
        proof_module="P",
        proof_declaration="d",
        canonical_prop="P",
        lock_verified=False,
        static_findings=(),
        all_owned_expr_passed=True,
        stock_replay_passed=True,
        passed=False,
        stdout="",
        stderr="",
        dual_kernel_receipt=dual,
    )
    assert verify_retained_second_kernel_files(tmp_path, rep_uncert)[0] is False
    rep_ok = rep_uncert.model_copy(update={"lock_verified": True, "passed": True})
    sk = tmp_path / SECOND_KERNEL_LRAT_DIR
    sk.mkdir()
    assert verify_retained_second_kernel_files(tmp_path, rep_ok)[0] is False
    cfg_p = sk / "nanoda_config.json"
    cfg_p.write_text("{bad-json", encoding="utf-8")
    cfg_sha = hashlib.sha256(cfg_p.read_bytes()).hexdigest()
    rep_bad_json = rep_ok.model_copy(
        update={"dual_kernel_receipt": dual.model_copy(update={"config_json_sha256": cfg_sha})}
    )
    assert verify_retained_second_kernel_files(tmp_path, rep_bad_json)[0] is False
    cfg_p.write_text(json.dumps({"export_file_path": ".."}), encoding="utf-8")
    cfg_sha2 = hashlib.sha256(cfg_p.read_bytes()).hexdigest()
    rep_bad_exp = rep_ok.model_copy(
        update={"dual_kernel_receipt": dual.model_copy(update={"config_json_sha256": cfg_sha2})}
    )
    assert verify_retained_second_kernel_files(tmp_path, rep_bad_exp)[0] is False
    exp_p = sk / "_TargetExport.ndjson"
    exp_p.write_text("{}\n", encoding="utf-8")
    cfg_p.write_text(json.dumps({"export_file_path": str(exp_p)}), encoding="utf-8")
    cfg_sha3 = hashlib.sha256(cfg_p.read_bytes()).hexdigest()
    exp_sha = hashlib.sha256(exp_p.read_bytes()).hexdigest()
    rep_miss_out = rep_ok.model_copy(
        update={
            "dual_kernel_receipt": dual.model_copy(
                update={"config_json_sha256": cfg_sha3, "export_ndjson_sha256": exp_sha}
            )
        }
    )
    assert verify_retained_second_kernel_files(tmp_path, rep_miss_out)[0] is False
    (sk / "nanoda.stdout.txt").write_text("wrong\n", encoding="utf-8")
    assert verify_retained_second_kernel_files(tmp_path, rep_miss_out)[0] is False
    rep_bad_exp_sha = rep_ok.model_copy(
        update={
            "dual_kernel_receipt": dual.model_copy(
                update={"config_json_sha256": cfg_sha3, "export_ndjson_sha256": hex_b}
            )
        }
    )
    assert verify_retained_second_kernel_files(tmp_path, rep_bad_exp_sha)[0] is False

    # sat_lrat_producer failure branches
    cnf_f = tmp_path / "case.cnf"
    drat_f = tmp_path / "case.drat"
    cnf_f.write_text("p cnf 1 2\n1 0\n-1 0\n", encoding="utf-8")
    drat_f.write_text("0\n", encoding="utf-8")
    cnf_sha = hashlib.sha256(cnf_f.read_bytes()).hexdigest()
    prod_stage = tmp_path / "prod_stage"
    prod_stage.mkdir()
    req_p = SolverInput(
        run_id="r1",
        head_sha="a" * 40,
        problem_key="p1",
        statement_summary="s",
        work_dir=str(prod_stage),
        payload_json="{}",
        timeout_seconds=10.0,
    )
    clauses = ((1,), (-1,))
    tracer = TraceCollector(run_name="t", host="worker-a", budget_seconds=10.0)
    out_miss_lrat = stage_unsat_lrat_kernel_bundle(
        req=req_p,
        stage=prod_stage,
        cnf_path=cnf_f,
        combined_cnf_sha=cnf_sha,
        num_vars=1,
        combined_clauses=clauses,
        config=SatLratKernelConfig(lrat_proof_path=str(tmp_path / "no.lrat")),
        runtime_digest=None,
        budget=MonotonicBudget.start(10.0),
        runner=lambda _c: CommandResult(0, "", ""),
        tracer=tracer,
        nauty_note="",
    )
    assert out_miss_lrat.outcome_status is SolverOutcomeStatus.REJECTED

    out_miss_drat = stage_unsat_lrat_kernel_bundle(
        req=req_p,
        stage=prod_stage,
        cnf_path=cnf_f,
        combined_cnf_sha=cnf_sha,
        num_vars=1,
        combined_clauses=clauses,
        config=SatLratKernelConfig(drat_proof_path=str(tmp_path / "no.drat")),
        runtime_digest=None,
        budget=MonotonicBudget.start(10.0),
        runner=lambda _c: CommandResult(0, "", ""),
        tracer=tracer,
        nauty_note="",
    )
    assert out_miss_drat.outcome_status is SolverOutcomeStatus.REJECTED

    out_no_cad = stage_unsat_lrat_kernel_bundle(
        req=req_p,
        stage=prod_stage,
        cnf_path=cnf_f,
        combined_cnf_sha=cnf_sha,
        num_vars=1,
        combined_clauses=clauses,
        config=SatLratKernelConfig(),
        runtime_digest=None,
        budget=MonotonicBudget.start(10.0),
        runner=lambda _c: CommandResult(0, "", ""),
        tracer=tracer,
        nauty_note="",
        which_fn=lambda _b: None,
    )
    assert out_no_cad.outcome_status is SolverOutcomeStatus.ERROR

    out_cad_to = stage_unsat_lrat_kernel_bundle(
        req=req_p,
        stage=prod_stage,
        cnf_path=cnf_f,
        combined_cnf_sha=cnf_sha,
        num_vars=1,
        combined_clauses=clauses,
        config=SatLratKernelConfig(),
        runtime_digest=None,
        budget=MonotonicBudget.start(10.0),
        runner=lambda _c: CommandResult(124, "", "to"),
        tracer=tracer,
        nauty_note="",
        which_fn=lambda b: f"/usr/bin/{b}",
    )
    assert out_cad_to.outcome_status is SolverOutcomeStatus.TIMEOUT

    out_cad_sat = stage_unsat_lrat_kernel_bundle(
        req=req_p,
        stage=prod_stage,
        cnf_path=cnf_f,
        combined_cnf_sha=cnf_sha,
        num_vars=1,
        combined_clauses=clauses,
        config=SatLratKernelConfig(),
        runtime_digest=None,
        budget=MonotonicBudget.start(10.0),
        runner=lambda _c: CommandResult(10, "", ""),
        tracer=tracer,
        nauty_note="",
        which_fn=lambda b: f"/usr/bin/{b}",
    )
    assert out_cad_sat.outcome_status is SolverOutcomeStatus.REJECTED

    out_no_dt = stage_unsat_lrat_kernel_bundle(
        req=req_p,
        stage=prod_stage,
        cnf_path=cnf_f,
        combined_cnf_sha=cnf_sha,
        num_vars=1,
        combined_clauses=clauses,
        config=SatLratKernelConfig(drat_proof_path=str(drat_f)),
        runtime_digest=None,
        budget=MonotonicBudget.start(10.0),
        runner=lambda _c: CommandResult(0, "", ""),
        tracer=tracer,
        nauty_note="",
        which_fn=lambda _b: None,
    )
    assert out_no_dt.outcome_status is SolverOutcomeStatus.ERROR

    out_dt_to = stage_unsat_lrat_kernel_bundle(
        req=req_p,
        stage=prod_stage,
        cnf_path=cnf_f,
        combined_cnf_sha=cnf_sha,
        num_vars=1,
        combined_clauses=clauses,
        config=SatLratKernelConfig(drat_proof_path=str(drat_f)),
        runtime_digest=None,
        budget=MonotonicBudget.start(10.0),
        runner=lambda _c: CommandResult(124, "", ""),
        tracer=tracer,
        nauty_note="",
        which_fn=lambda b: f"/usr/bin/{b}",
    )
    assert out_dt_to.outcome_status is SolverOutcomeStatus.TIMEOUT

    out_dt_fail = stage_unsat_lrat_kernel_bundle(
        req=req_p,
        stage=prod_stage,
        cnf_path=cnf_f,
        combined_cnf_sha=cnf_sha,
        num_vars=1,
        combined_clauses=clauses,
        config=SatLratKernelConfig(drat_proof_path=str(drat_f)),
        runtime_digest=None,
        budget=MonotonicBudget.start(10.0),
        runner=lambda _c: CommandResult(1, "s NOT VERIFIED\n", ""),
        tracer=tracer,
        nauty_note="",
        which_fn=lambda b: f"/usr/bin/{b}",
    )
    assert out_dt_fail.outcome_status is SolverOutcomeStatus.REJECTED

    monkeypatch.setattr(
        lrat_prod_mod,
        "verify_lrat_kernel_bundle",
        lambda **_kw: LratKernelVerifyOutcome(
            ok=False,
            statement_sha256=hex_a,
            proof_sha256=hex_a,
            timed_out=True,
            detail="kernel timeout",
        ),
    )
    out_kern_to = stage_unsat_lrat_kernel_bundle(
        req=req_p,
        stage=prod_stage,
        cnf_path=cnf_f,
        combined_cnf_sha=cnf_sha,
        num_vars=1,
        combined_clauses=clauses,
        config=SatLratKernelConfig(lrat_proof_text="3 0 1 2 0\n"),
        runtime_digest=None,
        budget=MonotonicBudget.start(10.0),
        runner=lambda _c: CommandResult(0, "", ""),
        tracer=tracer,
        nauty_note="",
    )
    assert out_kern_to.outcome_status is SolverOutcomeStatus.TIMEOUT
