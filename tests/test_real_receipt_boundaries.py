"""Real-suite boundary tests for literature coverage, LRAT sweep/replay, and receipt workers."""

from __future__ import annotations

import errno
import json
from pathlib import Path

import pytest

import math_engine.solvers.receipt_verify_formal as rvf_mod
import math_engine.solvers.receipt_verify_workers as rvw_mod
from erdos_verifier.lock import compute_sha256
from erdos_verifier.sat_verify import CommandResult
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverInput,
)
from math_engine.solvers.receipt_verify_exact import (
    verify_native_receipt,
    verify_symbolic_receipt,
)
from math_engine.solvers.receipt_verify_formal import verify_sat_drat_receipt
from math_engine.solvers.receipt_verify_workers import run_bounded_replay
from math_engine.solvers.sat_lrat_lean import LratKernelVerifyOutcome
from math_engine.solvers.sat_lrat_models import (
    SatLratKernelConfig,
    SatLratKernelReceipt,
    classify_replay_os_error,
)
from math_engine.solvers.sat_lrat_parse import SECOND_KERNEL_LRAT_DIR, STATEMENT_MODULE
from math_engine.solvers.sat_lrat_producer import stage_unsat_lrat_kernel_bundle
from math_engine.telemetry import TraceCollector
from tests.test_sat_lrat_replay import (
    HEAD_SHA,
    SHA_1,
    TINY_CLAUSES,
    TINY_CNF,
    TINY_CNF_SHA,
    TINY_LRAT,
    write_staged_lrat_bundle,
)


def test_receipt_verify_exact_and_worker_memory_and_os_error(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Missing PreservedReceipt refuses exact verifiers; OOM JSON/ENOMEM classify resource_limit."""
    req = SolverInput(
        run_id="r1",
        head_sha=HEAD_SHA,
        problem_key="p1",
        statement_summary="s",
        work_dir=str(tmp_path),
        payload_json="{}",
        timeout_seconds=10.0,
    )
    budget = MonotonicBudget.start(10.0)
    bad_rec = tmp_path / "bad_preserved.json"
    bad_rec.write_text(
        PreservedReceipt(
            run_id="r1",
            head_sha=HEAD_SHA,
            problem_id="p1",
            kind="exact_witness",
            verified=False,
            artifact_sha256=SHA_1,
            detail="unverified",
        ).model_dump_json(),
        encoding="utf-8",
    )
    assert (
        verify_symbolic_receipt(bad_rec, req, ClaimScope.COMPLETE_THEOREM, budget).status
        == "rejected"
    )
    assert (
        verify_symbolic_receipt(
            bad_rec, req, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, budget
        ).status
        == "rejected"
    )
    assert (
        verify_native_receipt(bad_rec, req, ClaimScope.COMPLETE_THEOREM, budget).status
        == "rejected"
    )
    assert (
        verify_native_receipt(
            bad_rec, req, ClaimScope.FINITE_WITNESS, budget
        ).status
        == "rejected"
    )

    monkeypatch.setattr(
        rvw_mod,
        "_run_process_group_bounded_detailed",
        lambda *_a, **_kw: (1, b"", b"bad replay exit", False),
    )
    out_exit = run_bounded_replay("sat", tmp_path / "w.json", tmp_path / "p.json", budget, 512)
    assert out_exit.status == "rejected"

    monkeypatch.setattr(
        rvw_mod,
        "_run_process_group_bounded_detailed",
        lambda *_a, **_kw: (0, b'{"memory_error": true, "msg": "oom"}', b"", False),
    )
    out_mem = run_bounded_replay("sat", tmp_path / "w.json", tmp_path / "p.json", budget, 512)
    assert out_mem.status == "resource_limit"
    assert out_mem.failure_metadata.get("resource_exceeded") == "true"

    out_os = classify_replay_os_error(errno.ENOMEM, "oom", tool="sat")
    assert out_os.status == "resource_limit"
    assert out_os.failure_metadata.get("resource_exceeded") == "true"


def test_verify_sat_lrat_kernel_receipt_refusals_and_outcomes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """All unsat_lrat file/hash/metadata refusals and verify_lrat_kernel_bundle endings."""
    budget = MonotonicBudget.start(30.0)
    scope = ClaimScope.CERTIFIED_FINITE_OBSTRUCTION

    def _run_case(
        name: str, *, drat_stdout: str = "s VERIFIED\n"
    ) -> tuple[Path, SolverInput, Path]:
        work = tmp_path / name
        req, _res, rec_p = write_staged_lrat_bundle(
            work, with_drat=True, drat_trim_stdout=drat_stdout
        )
        return work, req, rec_p

    # 1. Missing unsat.lrat
    w1, req1, rec1 = _run_case("missing_lrat")
    (w1 / "unsat.lrat").unlink()
    assert verify_sat_drat_receipt(rec1, req1, scope, budget).status == "rejected"

    # 2. kr.verified = False (re-seal checker_stdout_sha256)
    w2, req2, rec2 = _run_case("kr_unverified")
    kr2 = SatLratKernelReceipt.model_validate_json(
        (w2 / "lrat_kernel_receipt.json").read_text(encoding="utf-8")
    ).model_copy(update={"verified": False})
    (w2 / "lrat_kernel_receipt.json").write_text(kr2.model_dump_json(), encoding="utf-8")
    pr2 = json.loads(rec2.read_text(encoding="utf-8"))
    pr2["checker_stdout_sha256"] = compute_sha256(w2 / "lrat_kernel_receipt.json")
    rec2.write_text(json.dumps(pr2), encoding="utf-8")
    assert verify_sat_drat_receipt(rec2, req2, scope, budget).status == "rejected"

    # 3. Missing Statement.lean
    w3, req3, rec3 = _run_case("missing_stmt")
    (w3 / f"{STATEMENT_MODULE}.lean").unlink()
    assert verify_sat_drat_receipt(rec3, req3, scope, budget).status == "rejected"

    # 4. Missing lrat_lean_verification_report.json
    w4, req4, rec4 = _run_case("missing_rep")
    (w4 / "lrat_lean_verification_report.json").unlink()
    assert verify_sat_drat_receipt(rec4, req4, scope, budget).status == "rejected"

    # 5. Tampered second_kernel_lrat/_TargetExport.ndjson
    w5, req5, rec5 = _run_case("tampered_sk")
    (w5 / SECOND_KERNEL_LRAT_DIR / "_TargetExport.ndjson").write_text("bad\n", encoding="utf-8")
    assert verify_sat_drat_receipt(rec5, req5, scope, budget).status == "rejected"

    # 6. kr.dual_kernel_receipt disagrees with report
    w6, req6, rec6 = _run_case("dual_drift")
    kr6 = SatLratKernelReceipt.model_validate_json(
        (w6 / "lrat_kernel_receipt.json").read_text(encoding="utf-8")
    )
    kr6 = kr6.model_copy(
        update={
            "dual_kernel_receipt": kr6.dual_kernel_receipt.model_copy(
                update={"second_kernel_detail": "drifted"}
            )
        }
    )
    (w6 / "lrat_kernel_receipt.json").write_text(kr6.model_dump_json(), encoding="utf-8")
    pr6 = json.loads(rec6.read_text(encoding="utf-8"))
    pr6["checker_stdout_sha256"] = compute_sha256(w6 / "lrat_kernel_receipt.json")
    rec6.write_text(json.dumps(pr6), encoding="utf-8")
    assert verify_sat_drat_receipt(rec6, req6, scope, budget).status == "rejected"

    # 7. Missing unsat.drat
    w7, req7, rec7 = _run_case("missing_drat")
    (w7 / "unsat.drat").unlink()
    assert verify_sat_drat_receipt(rec7, req7, scope, budget).status == "rejected"

    # 8. Missing drat_trim.stdout.txt
    w8, req8, rec8 = _run_case("missing_dt")
    (w8 / "drat_trim.stdout.txt").unlink()
    assert verify_sat_drat_receipt(rec8, req8, scope, budget).status == "rejected"

    # 9. drat_trim.stdout.txt missing 's VERIFIED'
    _w9, req9, rec9 = _run_case("bad_dt_marker", drat_stdout="s NOT VERIFIED\n")
    assert verify_sat_drat_receipt(rec9, req9, scope, budget).status == "rejected"

    # 10. All 4 non-ok outcomes from verify_lrat_kernel_bundle
    _w10, req10, rec10 = _run_case("bundle_outcomes")
    outcomes = (
        (
            LratKernelVerifyOutcome(
                ok=False,
                timed_out=True,
                detail="timeout",
                statement_sha256=SHA_1,
                proof_sha256=SHA_1,
            ),
            "timeout",
        ),
        (
            LratKernelVerifyOutcome(
                ok=False,
                timed_out=False,
                detail="oom",
                statement_sha256=SHA_1,
                proof_sha256=SHA_1,
                resource_exceeded=True,
            ),
            "resource_limit",
        ),
        (
            LratKernelVerifyOutcome(
                ok=False,
                timed_out=False,
                detail="sigsegv",
                statement_sha256=SHA_1,
                proof_sha256=SHA_1,
                tool_crashed=True,
            ),
            "error",
        ),
        (
            LratKernelVerifyOutcome(
                ok=False,
                timed_out=False,
                detail="bad proof",
                statement_sha256=SHA_1,
                proof_sha256=SHA_1,
            ),
            "rejected",
        ),
    )
    for outcome, expected_status in outcomes:
        monkeypatch.setattr(
            rvf_mod, "verify_lrat_kernel_bundle", lambda *_a, _o=outcome, **_kw: _o
        )
        res_o = verify_sat_drat_receipt(rec10, req10, scope, budget)
        assert res_o.status == expected_status


def test_sat_lrat_producer_copies_valid_lrat_proof_path(tmp_path: Path) -> None:
    """stage_unsat_lrat_kernel_bundle copies a valid regular lrat_proof_path and proceeds."""
    stage = tmp_path / "stage"
    stage.mkdir()
    cnf_p = stage / "problem.cnf"
    cnf_p.write_text(TINY_CNF, encoding="utf-8")
    lrat_src = tmp_path / "input.lrat"
    lrat_src.write_text(TINY_LRAT, encoding="utf-8")
    req = SolverInput(
        run_id="r1",
        head_sha=HEAD_SHA,
        problem_key="p:1",
        statement_summary="s",
        work_dir=str(stage),
        payload_json="{}",
        timeout_seconds=10.0,
    )
    out = stage_unsat_lrat_kernel_bundle(
        req=req,
        stage=stage,
        cnf_path=cnf_p,
        combined_cnf_sha=TINY_CNF_SHA,
        num_vars=1,
        combined_clauses=TINY_CLAUSES,
        config=SatLratKernelConfig(lrat_proof_path=str(lrat_src)),
        runtime_digest=f"sha256:{SHA_1}",
        budget=MonotonicBudget.start(10.0),
        runner=lambda _cmd: CommandResult(exit_code=0, stdout="", stderr=""),
        tracer=TraceCollector(run_name="t", host="local"),
        nauty_note="",
        which_fn=lambda _b: None,
    )
    assert (stage / "unsat.lrat").is_file()
    assert out.ok is False
