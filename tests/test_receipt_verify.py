"""Exhaustive semantic receipt-to-request binding & re-verification tests across all 5 families."""

from __future__ import annotations

import contextlib
import os
import resource
import time
from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.catalog.models import SolverFamily
from math_engine.result_validation import validate_dispatched_result
from math_engine.solvers import (
    ClaimScope,
    ExactLpCertificateProblem,
    ExactRational,
    ExactRationalLpSolverPlugin,
    SolverInput,
    SolverOutcomeStatus,
    compute_payload_sha256,
    run_callable_in_process_group,
    verify_receipt_for_request_budgeted,
)

OPT_LEAN = Path("/opt/erdos-lean")
HEAD_SHA = "a" * 40


def _req(
    work_dir: Path, problem_key: str, payload_json: str, run_id: str = "sem-run"
) -> SolverInput:
    return SolverInput(
        run_id=run_id,
        head_sha=HEAD_SHA,
        problem_key=problem_key,
        statement_summary=f"Semantic check {problem_key}",
        work_dir=str(work_dir),
        timeout_seconds=90.0,
        payload_json=payload_json,
    )


def test_semantic_rebind_lp_target0_rejected_and_preserved_receipt_guards(tmp_path: Path) -> None:
    """Exact Codex Root Repro #1: genuine target=1 LP cert MUST be rejected for false target=0."""
    lp1 = ExactLpCertificateProblem(
        matrix_a=((ExactRational(num=1),),),
        rhs_b=(ExactRational(num=1),),
        obj_c=(ExactRational(num=1),),
        target_upper_bound=ExactRational(num=1),
        transfer_margin=ExactRational(num=0),
        transfer_theorem_note="unit LP",
        candidate_dual_y=(ExactRational(num=1),),
        use_highs_producer=False,
    )
    work = tmp_path / "lp_rebind"
    req1 = _req(work, "lp:unit", lp1.model_dump_json())
    res1 = ExactRationalLpSolverPlugin().solve(req1)
    assert res1.outcome is SolverOutcomeStatus.VERIFIED and res1.verified_receipt_path is not None

    # Positive check passes for original request
    assert (
        verify_receipt_for_request_budgeted(
            res1,
            req=req1,
            expected_solver_id="exact_rational_lp_cert",
            expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        ).verified
        is True
    )
    # Exact Codex Repro (4): inflated claim_scope=COMPLETE_THEOREM on genuine LP receipt -> REJECTED
    inflated = validate_dispatched_result(
        res1.model_copy(update={"claim_scope": ClaimScope.COMPLETE_THEOREM}),
        req=req1,
        expected_solver_id="exact_rational_lp_cert",
        expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        expected_host="local",
        require_host_match=False,
    )
    assert inflated.outcome is SolverOutcomeStatus.REJECTED
    assert "cannot claim scope" in inflated.detail

    # Now forge outer request to false bound target=0, updating payload_sha256 + sibling payload!
    lp0 = lp1.model_copy(update={"target_upper_bound": ExactRational(num=0)})
    req0 = _req(work, "lp:unit", lp0.model_dump_json())
    (work / "solver_input_payload.json").write_text(req0.payload_json, encoding="utf-8")
    p0_sha = compute_payload_sha256(req0.payload_json)
    forged_res = res1.model_copy(
        update={
            "payload_sha256": p0_sha,
            "artifact_hashes": {**res1.artifact_hashes, "payload_sha256": p0_sha},
        }
    )
    checked = validate_dispatched_result(
        forged_res,
        req=req0,
        expected_solver_id="exact_rational_lp_cert",
        expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        expected_host="local",
        require_host_match=False,
    )
    assert checked.outcome is SolverOutcomeStatus.REJECTED
    assert checked.independently_verified is False
    assert "do not match requested SolverInput" in checked.detail

    # Restore original payload and test PreservedReceipt & edge guards
    (work / "solver_input_payload.json").write_text(req1.payload_json, encoding="utf-8")
    assert (
        verify_receipt_for_request_budgeted(
            res1.model_copy(
                update={
                    "outcome": SolverOutcomeStatus.REJECTED,
                    "independently_verified": False,
                    "verified_receipt_path": None,
                    "receipt_sha256": None,
                }
            ),
            req=req1,
            expected_solver_id="exact_rational_lp_cert",
            expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        ).verified
        is False
    )
    assert (
        verify_receipt_for_request_budgeted(
            res1,
            req=req1,
            expected_solver_id="wrong_solver",
            expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        ).verified
        is False
    )
    assert (
        verify_receipt_for_request_budgeted(
            res1.model_copy(update={"solver_id": "unknown_solver"}),
            req=req1,
            expected_solver_id="unknown_solver",
            expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        ).verified
        is False
    )

    # Missing solver_input_payload.json rejected even if artifact_hashes omits it
    (work / "solver_input_payload.json").unlink()
    assert (
        verify_receipt_for_request_budgeted(
            res1.model_copy(update={"artifact_hashes": {}}),
            req=req1,
            expected_solver_id="exact_rational_lp_cert",
            expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        ).verified
        is False
    )
    (work / "solver_input_payload.json").write_text(req1.payload_json, encoding="utf-8")

    # PreservedReceipt field mismatches (verified=False, wrong kind, run_id, head_sha, problem_id)
    rec_path = Path(res1.verified_receipt_path)
    orig_rec = PreservedReceipt.model_validate_json(rec_path.read_text(encoding="utf-8"))
    for bad_update in (
        {"verified": False},
        {"kind": "sat_witness"},
        {"run_id": "other"},
        {"head_sha": "b" * 40},
        {"problem_id": "other:prob"},
    ):
        rec_path.write_text(
            orig_rec.model_copy(update=bad_update).model_dump_json(), encoding="utf-8"
        )
        assert (
            verify_receipt_for_request_budgeted(
                res1.model_copy(update={"receipt_sha256": compute_sha256(rec_path)}),
                req=req1,
                expected_solver_id="exact_rational_lp_cert",
                expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
            ).verified
            is False
        )
    # Corrupt JSON receipt triggers ValueError branch cleanly
    rec_path.write_text("{not-json", encoding="utf-8")
    assert (
        verify_receipt_for_request_budgeted(
            res1.model_copy(update={"receipt_sha256": compute_sha256(rec_path)}),
            req=req1,
            expected_solver_id="exact_rational_lp_cert",
            expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        ).verified
        is False
    )


def test_forked_callable_process_group_isolation_and_post_eof_deadline(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Verify forked callback containment: os._exit, stderr transport, and post-EOF WNOHANG cap."""
    from math_engine.solvers.contracts import _run_forked_child_body

    with pytest.raises(TimeoutError, match="exhausted"):
        run_callable_in_process_group(lambda: b"ok", timeout_seconds=0.0)
    with pytest.raises(RuntimeError, match="exceeded cap"):
        run_callable_in_process_group(lambda: b"a" * 512, timeout_seconds=5.0, max_output_bytes=64)
    with pytest.raises(RuntimeError, match="abnormally"):
        run_callable_in_process_group(lambda: os._exit(7), timeout_seconds=5.0)

    # Callback ValueError MUST NOT escape forked child into parent exception handlers
    escaped_marker = tmp_path / "child_escaped.txt"
    caught_runtime = False
    try:
        run_callable_in_process_group(
            lambda: (_ for _ in ()).throw(ValueError("child_boom")),
            timeout_seconds=5.0,
        )
    except ValueError:
        escaped_marker.write_text("CHILD_ESCAPED", encoding="utf-8")
    except RuntimeError as exc:
        caught_runtime = "ERR:ValueError:child_boom" in str(exc)
    assert caught_runtime is True and not escaped_marker.exists()

    # Exact post-EOF hang repro: child closes fd 3..255 then sleeps 0.35s under 0.04s budget
    def _close_fds_then_sleep() -> bytes:
        for fd in range(3, 256):
            with contextlib.suppress(OSError):
                os.close(fd)
        time.sleep(0.35)
        return b"late"

    t_eof_cb = time.monotonic()
    with pytest.raises(TimeoutError, match="pipe EOF"):
        run_callable_in_process_group(_close_fds_then_sleep, timeout_seconds=0.04)
    assert (time.monotonic() - t_eof_cb) < 0.25

    r_fd, w_fd = os.pipe()
    monkeypatch.setattr(os, "setsid", lambda: None)
    monkeypatch.setattr(resource, "setrlimit", lambda _k, _v: None)
    assert _run_forked_child_body(lambda: b"hello", w_fd, 256) == 0
    assert os.read(r_fd, 64) == b"hello"
    os.close(r_fd)
    r_fd2, w_fd2 = os.pipe()
    assert _run_forked_child_body(lambda: b"world", w_fd2, None) == 0
    assert os.read(r_fd2, 64) == b"world"
    os.close(r_fd2)
    r_fd3, w_fd3 = os.pipe()
    assert (
        _run_forked_child_body(lambda: (_ for _ in ()).throw(ValueError("e3")), w_fd3, None) == 1
    )
    assert b"ERR:ValueError:e3" in os.read(r_fd3, 128)
    os.close(r_fd3)

    # Cover fork()==0 child dispatch branch in-process cleanly
    class _ChildExit(BaseException):
        pass

    monkeypatch.setattr(os, "fork", lambda: 0)
    monkeypatch.setattr(os, "_exit", lambda _c: (_ for _ in ()).throw(_ChildExit()))
    with pytest.raises(_ChildExit):
        run_callable_in_process_group(lambda: b"", timeout_seconds=5.0)
    monkeypatch.undo()
