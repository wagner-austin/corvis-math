"""Boundary tests for replay/retention OSError and MemoryError classification."""

from __future__ import annotations

import errno
import json
from pathlib import Path
from typing import ClassVar

import pytest
from pydantic import BaseModel

from math_engine.catalog.models import SolverFamily
from math_engine.result_validation import validate_dispatched_result
from math_engine.solvers import receipt_verify_workers as rv_workers_mod
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverCapability,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    SolverSpec,
    compute_payload_sha256,
)
from math_engine.solvers.receipt_verify_workers import run_bounded_replay
from math_engine.solvers.registration import (
    ReceiptReplay,
    ReceiptReplayOutcome,
    SolverRegistration,
    SolverRegistry,
)
from math_engine.solvers.registry import build_default_solver_registry
from math_engine.solvers.sat_drat import SatProblemSpec
from math_engine.solvers.sat_lrat_models import (
    format_stderr_excerpt,
    is_resource_limit_failure,
)
from tests.test_sat_lrat_replay import (
    HEAD_SHA,
    TINY_CNF,
    TINY_DRAT,
    write_staged_lrat_bundle,
)


class _StubVerifiedSatPlugin:
    payload_model: ClassVar[type[BaseModel]] = SatProblemSpec

    def __init__(self, hashes_by_key: dict[str, dict[str, str]] | None = None) -> None:
        self._hashes_by_key = hashes_by_key or {}

    @property
    def spec(self) -> SolverSpec:
        return SolverSpec(
            solver_id="sat_drat_symmetry",
            family=SolverFamily.SAT_DRAT_SYMMETRY,
            capability=SolverCapability.CERTIFIER,
            native_tools=("lrat-check",),
            description="stub",
        )

    def solve(self, req: SolverInput, *, budget: MonotonicBudget | None = None) -> SolverResult:
        _ = budget
        work = Path(req.work_dir)
        _r, res, _rp = write_staged_lrat_bundle(work, with_drat=True)
        (work / "solver_input_payload.json").write_text(req.payload_json, encoding="utf-8")
        return res.model_copy(
            update={
                "run_id": req.run_id,
                "problem_key": req.problem_key,
                "payload_sha256": compute_payload_sha256(req.payload_json),
                "artifact_hashes": self._hashes_by_key.get(req.problem_key, {}),
            }
        )


def test_replay_os_and_memory_errors_through_validation_and_sweep(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """In-process & child OSError/MemoryError never classify as rejected across validate/sweep."""
    assert is_resource_limit_failure(1, "No space left on device", 0.0, 256)
    assert is_resource_limit_failure(1, "Disk quota exceeded", 0.0, 256)
    assert is_resource_limit_failure(1, "MemoryError", 0.0, 256)

    from erdos_verifier.lean_frontend_models import FrontendDiagnostic, FrontendResult

    oob_json = FrontendResult(
        status="out_of_budget",
        options=None,
        command_heartbeats=(),
        diagnostics=(),
        findings=(),
        errors=("timeout",),
        command_ast_sha256=(),
        elapsed_seconds=0.01,
        stdout="",
        stderr="",
    ).model_dump_json()
    rec_json = FrontendResult(
        status="invalid",
        options=None,
        command_heartbeats=(),
        diagnostics=(
            FrontendDiagnostic(
                severity="error",
                kind="lean",
                line=1,
                column=0,
                message="maximum recursion depth has been reached",
            ),
        ),
        findings=(),
        errors=(),
        command_ast_sha256=(),
        elapsed_seconds=0.01,
        stdout="",
        stderr="",
    ).model_dump_json()
    err_json = FrontendResult(
        status="invalid",
        options=None,
        command_heartbeats=(),
        diagnostics=(),
        findings=(),
        errors=("type mismatch",),
        command_ast_sha256=(),
        elapsed_seconds=0.01,
        stdout="",
        stderr="",
    ).model_dump_json()
    empty_json = FrontendResult(
        status="invalid",
        options=None,
        command_heartbeats=(),
        diagnostics=(),
        findings=(),
        errors=(),
        command_ast_sha256=(),
        elapsed_seconds=0.01,
        stdout="",
        stderr="",
    ).model_dump_json()
    assert is_resource_limit_failure(1, "", 0.0, 256, stdout=oob_json, tool="lean")
    assert is_resource_limit_failure(1, "", 0.0, 256, stdout=rec_json, tool="lean")
    assert not is_resource_limit_failure(1, "", 0.0, 256, stdout=err_json, tool="lean")
    assert not is_resource_limit_failure(1, "", 0.0, 256, stdout="{bad json", tool="lean")
    assert format_stderr_excerpt("", err_json) == "type mismatch"
    assert format_stderr_excerpt("", empty_json) == empty_json[:300]
    assert format_stderr_excerpt("", "{bad json") == "{bad json"

    def _run_validated_exc(exc: BaseException, tag: str) -> SolverResult:
        work = tmp_path / f"val_{tag}"
        req, raw_res, _rp = write_staged_lrat_bundle(work, with_drat=True)
        raw_res = raw_res.model_copy(update={"artifact_hashes": {"producer_sha": "a" * 64}})

        def _boom(*_a: object) -> ReceiptReplayOutcome:
            raise exc

        reg = SolverRegistry(
            (
                SolverRegistration(
                    plugin=_StubVerifiedSatPlugin(), replay=ReceiptReplay(verify=_boom)
                ),
            )
        )
        return validate_dispatched_result(
            raw_res,
            req=req,
            expected_solver_id="sat_drat_symmetry",
            expected_family=SolverFamily.SAT_DRAT_SYMMETRY,
            expected_host="local",
            require_host_match=False,
            budget=MonotonicBudget.start(30.0),
            registry=reg,
        )

    for tag, err_no, msg in (
        ("enospc", errno.ENOSPC, "No space left on device"),
        ("edquot", errno.EDQUOT, "Disk quota exceeded"),
        ("enomem", errno.ENOMEM, "Cannot allocate memory"),
    ):
        res_lim = _run_validated_exc(OSError(err_no, msg), tag)
        assert res_lim.outcome is SolverOutcomeStatus.ERROR
        assert res_lim.trace is not None and res_lim.trace.budget_exhausted is True
        assert res_lim.artifact_hashes["replay_resource_exceeded"] == "true"
        assert res_lim.artifact_hashes["replay_errno"] == str(err_no)
        assert res_lim.artifact_hashes["producer_sha"] == "a" * 64

    res_eio = _run_validated_exc(OSError(errno.EIO, "Input/output error"), "eio")
    assert res_eio.outcome is SolverOutcomeStatus.ERROR
    assert res_eio.trace is not None and res_eio.trace.budget_exhausted is False
    assert "replay_resource_exceeded" not in res_eio.artifact_hashes
    assert res_eio.artifact_hashes["replay_errno"] == str(errno.EIO)

    res_no_errno = _run_validated_exc(OSError("plain os error"), "no_errno")
    assert res_no_errno.outcome is SolverOutcomeStatus.ERROR
    assert res_no_errno.artifact_hashes["replay_errno"] == "none"

    for tag, mem_exc in (("mem_msg", MemoryError("oom")), ("mem_empty", MemoryError())):
        res_mem = _run_validated_exc(mem_exc, tag)
        assert res_mem.outcome is SolverOutcomeStatus.ERROR
        assert res_mem.trace is not None and res_mem.trace.budget_exhausted is True
        assert res_mem.artifact_hashes["replay_resource_exceeded"] == "true"
        assert res_mem.artifact_hashes["replay_errno"] == str(errno.ENOMEM)

    res_val = _run_validated_exc(ValueError("corrupt payload"), "valerr")
    assert res_val.outcome is SolverOutcomeStatus.REJECTED

    (tmp_path / "sw").mkdir()
    cnf_p = tmp_path / "sw" / "c.cnf"
    drat_p = tmp_path / "sw" / "c.drat"
    cnf_p.write_text(TINY_CNF, encoding="utf-8")
    drat_p.write_text(TINY_DRAT, encoding="utf-8")

    # Bounded child replay: long stderr (>200 chars before marker on last line) + JSON errno/OOM.
    long_tb = ("x" * 240 + "\nOSError: [Errno 28] No space left on device\n").encode("utf-8")
    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(
            rv_workers_mod,
            "_run_process_group_bounded_detailed",
            lambda *_a, **_k: (1, b"", long_tb, False),
        )
        out_tb = run_bounded_replay("sat_model", cnf_p, drat_p, MonotonicBudget.start(10.0), 256)
    assert out_tb.status == "resource_limit" and "No space left on device" in out_tb.detail

    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(
            rv_workers_mod,
            "_run_process_group_bounded_detailed",
            lambda *_a, **_k: (1, b"", b"ValueError: malformed witness\n", False),
        )
        out_rc1 = run_bounded_replay("sat_model", cnf_p, drat_p, MonotonicBudget.start(10.0), 256)
    assert out_rc1.status == "rejected" and "malformed witness" in out_rc1.detail

    for raw_json, exp_status, exp_errno in (
        (
            {"ok": False, "msg": "No space left on device", "errno": errno.ENOSPC},
            "resource_limit",
            "28",
        ),
        ({"ok": False, "msg": "I/O error", "errno": errno.EIO}, "error", str(errno.EIO)),
        ({"ok": False, "msg": "plain", "errno": None}, "error", "none"),
        (
            {"ok": False, "msg": "MemoryError", "memory_error": True},
            "resource_limit",
            str(errno.ENOMEM),
        ),
    ):
        payload_bytes = json.dumps(raw_json).encode("utf-8")
        with pytest.MonkeyPatch.context() as mp:
            mp.setattr(
                rv_workers_mod,
                "_run_process_group_bounded_detailed",
                lambda *_a, _b=payload_bytes, **_k: (0, _b, b"", False),
            )
            out_child = run_bounded_replay(
                "sat_model", cnf_p, drat_p, MonotonicBudget.start(10.0), 256
            )
        assert out_child.status == exp_status
        assert out_child.failure_metadata["errno"] == exp_errno

    # Real bounded child hitting real MemoryError under small RLIMIT_AS + child ENOSPC through
    # both validate_dispatched_result and run_lrat_kernel_sweep (production good).
    big_dir = tmp_path / "real_mem"
    big_dir.mkdir()
    big_art = big_dir / "sat_model_witness.json"
    big_art.write_text(
        '{"assignment":{"1":true},"pad":"' + ("a" * (48 << 20)) + '"}\n', encoding="utf-8"
    )
    sat_spec = SatProblemSpec(
        num_vars=1, base_clauses=((1,),), symmetry_justification="none", encoding_bridge_note="b"
    )
    big_pay = big_dir / "solver_input_payload.json"
    big_pay.write_text(sat_spec.model_dump_json(), encoding="utf-8")

    def _real_mem_replay(
        _rf: Path, _req: SolverInput, _sc: ClaimScope, b: MonotonicBudget
    ) -> ReceiptReplayOutcome:
        return run_bounded_replay("sat_model", big_art, big_pay, b, max_memory_mb=128)

    work_rm = tmp_path / "val_real_mem"
    req_rm, res_rm_raw, _ = write_staged_lrat_bundle(work_rm, with_drat=True)
    reg_rm = SolverRegistry(
        (
            SolverRegistration(
                plugin=_StubVerifiedSatPlugin(),
                replay=ReceiptReplay(verify=_real_mem_replay),
            ),
        )
    )
    res_rm = validate_dispatched_result(
        res_rm_raw,
        req=req_rm,
        expected_solver_id="sat_drat_symmetry",
        expected_family=SolverFamily.SAT_DRAT_SYMMETRY,
        expected_host="local",
        require_host_match=False,
        budget=MonotonicBudget.start(20.0),
        registry=reg_rm,
    )
    assert res_rm.outcome is SolverOutcomeStatus.ERROR
    assert res_rm.trace is not None and res_rm.trace.budget_exhausted is True
    assert res_rm.artifact_hashes["replay_resource_exceeded"] == "true"

    child_enospc_bytes = json.dumps(
        {"ok": False, "msg": "No space left on device", "errno": errno.ENOSPC}
    ).encode("utf-8")
    with monkeypatch.context() as mp:
        mp.setattr(
            rv_workers_mod,
            "_run_process_group_bounded_detailed",
            lambda *_a, **_k: (0, child_enospc_bytes, b"", False),
        )
        reg_ce = SolverRegistry(
            (
                SolverRegistration(
                    plugin=_StubVerifiedSatPlugin(),
                    replay=ReceiptReplay(
                        verify=lambda _rf, _rq, _sc, b: run_bounded_replay(
                            "sat_model", cnf_p, drat_p, b, 256
                        )
                    ),
                ),
            )
        )
        res_ce = validate_dispatched_result(
            res_rm_raw,
            req=req_rm,
            expected_solver_id="sat_drat_symmetry",
            expected_family=SolverFamily.SAT_DRAT_SYMMETRY,
            expected_host="local",
            require_host_match=False,
            budget=MonotonicBudget.start(20.0),
            registry=reg_ce,
        )
    assert res_ce.outcome is SolverOutcomeStatus.ERROR
    assert res_ce.artifact_hashes["replay_resource_exceeded"] == "true"
    assert res_ce.artifact_hashes["replay_errno"] == str(errno.ENOSPC)
    big_art.unlink()


def test_registered_replays_never_turn_os_or_memory_error_into_rejected(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """No real replay or ReplayMode in build_default_solver_registry swallows OSError/MemoryError.

    Covers the first file read reached by each registered replay and replay mode, not later reads.
    """
    default_reg = build_default_solver_registry()
    registrations = default_reg.registrations()
    assert len(registrations) >= 1

    dummy_art = tmp_path / "art.json"
    dummy_pay = tmp_path / "pay.json"
    dummy_art.write_text("{}", encoding="utf-8")
    dummy_pay.write_text("{}", encoding="utf-8")

    for reg in registrations:
        sid = reg.plugin.spec.solver_id
        work = tmp_path / f"reg_{sid}"
        work.mkdir()
        rec_p = work / "receipt.json"
        rec_p.write_text("{}", encoding="utf-8")
        payload_json = "{}"
        req = SolverInput(
            run_id="reg-run",
            head_sha=HEAD_SHA,
            problem_key=f"p:{sid}",
            statement_summary="s",
            work_dir=str(work),
            payload_json=payload_json,
        )
        for exc_cls, exc_inst in (
            (OSError, OSError(errno.ENOSPC, "No space left on device")),
            (OSError, OSError(errno.EIO, "Input/output error")),
            (MemoryError, MemoryError("oom")),
        ):
            reached_any_scope = False
            for scope in ClaimScope:
                read_reached = [False]

                def _boom_read(
                    *_a: object,
                    _e: BaseException = exc_inst,
                    _r: list[bool] = read_reached,
                    **_k: object,
                ) -> str:
                    _r[0] = True
                    raise _e

                with monkeypatch.context() as mp:
                    mp.setattr(Path, "read_text", _boom_read)
                    mp.setattr(Path, "read_bytes", _boom_read)
                    raised: BaseException | None = None
                    outcome: ReceiptReplayOutcome | None = None
                    try:
                        outcome = reg.replay.verify(
                            rec_p, req, scope, MonotonicBudget.start(10.0)
                        )
                    except exc_cls as caught:
                        raised = caught
                if read_reached[0]:
                    reached_any_scope = True
                    assert raised is exc_inst, (
                        f"{sid} ({scope.value}) swallowed {exc_inst!r} into {outcome!r}"
                    )
                else:
                    assert outcome is not None and outcome.status == "rejected", (
                        sid,
                        scope,
                        outcome,
                    )
            assert reached_any_scope, f"{sid} never reached a file read under any ClaimScope"

        for mode in reg.replay.modes:
            for exc_cls, exc_inst in (
                (OSError, OSError(errno.ENOSPC, "No space left on device")),
                (MemoryError, MemoryError("oom")),
            ):
                mode_read = [False]

                def _boom_mode(
                    *_a: object,
                    _e: BaseException = exc_inst,
                    _r: list[bool] = mode_read,
                    **_k: object,
                ) -> str:
                    _r[0] = True
                    raise _e

                with monkeypatch.context() as mp:
                    mp.setattr(Path, "read_text", _boom_mode)
                    mp.setattr(Path, "read_bytes", _boom_mode)
                    with pytest.raises(exc_cls) as exc_info:
                        mode.check(str(dummy_art), str(dummy_pay))
                assert mode_read[0] and exc_info.value is exc_inst
