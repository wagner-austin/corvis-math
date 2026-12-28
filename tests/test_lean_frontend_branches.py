"""Defensive branch coverage for lean_gate_cache and native lean_frontend."""

from __future__ import annotations

import contextlib
import io
import os
import runpy
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Literal

import pytest

from erdos_verifier import lean_frontend as lf
from erdos_verifier import lean_gate_cache as lgc
from erdos_verifier.lean_frontend_models import (
    FrontendEvent,
    FrontendOptions,
    FrontendRequest,
    FrontendResult,
    SignatureEquivRequest,
    SignatureEquivResult,
    SignatureEquivSpec,
    SourceSurveyRequest,
    SourceSurveyResult,
)
from erdos_verifier.lean_frontend_session import ApprovalSession
from erdos_verifier.lean_syntax_payload import WireSyntax

_EventPhase = Literal["done", "equal", "error"]


class _StubPopen:
    pid = 12345

    def __init__(self, rc: int, *, wait_timeout: bool = False) -> None:
        self.returncode = rc
        self._wait_timeout = wait_timeout

    def wait(self, timeout: float | None = None) -> int:
        _ = timeout
        if self._wait_timeout:
            raise subprocess.TimeoutExpired(["stub"], 1.0)
        return self.returncode

    def poll(self) -> int:
        return self.returncode

    def terminate(self) -> None:
        pass

    def kill(self) -> None:
        pass


class _ImmediateDoneSession(ApprovalSession):
    def __init__(self, request: FrontendRequest, done_event: FrontendEvent) -> None:
        super().__init__(
            request,
            policy="untrusted",
            allowed_local_imports=frozenset(),
            allow_hammer_tactics=False,
        )
        self._done_event = done_event

    def accept(self, raw: str) -> tuple[FrontendEvent, tuple[tuple[str, str, int, str], ...]]:
        _ = raw
        self.finished = True
        return self._done_event, ()


def _done_event(
    req_obj: FrontendRequest | SignatureEquivRequest | SourceSurveyRequest,
    *,
    phase: _EventPhase = "done",
    oob: bool = False,
) -> FrontendEvent:
    return FrontendEvent(
        request_id=req_obj.request_id,
        module=req_obj.module,
        source_sha256=req_obj.source_sha256,
        role=req_obj.role,
        index=1,
        phase=phase,
        ast="",
        options=FrontendOptions(max_heartbeats=400000, async_elaboration=False, trust_level=0),
        command_heartbeats=(),
        out_of_budget=oob,
        diagnostics=(),
        syntax=WireSyntax(
            parse_errors=("oob",) if phase == "error" else (),
            imports=(),
            header_kinds=(),
            commands=(),
            locked_syntax=(),
        ),
    )


def _make_stub_proc(
    monkeypatch: pytest.MonkeyPatch,
    *,
    advice_only: bool,
    lines: list[bytes],
    returncode: int = 0,
    keep_open: bool = False,
    wait_timeout: bool = False,
) -> tuple[lf.NativeFrontendProcess, _StubPopen, list[int]]:
    proc = object.__new__(lf.NativeFrontendProcess)
    proc.advice_only = advice_only
    proc._closed = False
    r_fd, w_fd = os.pipe()
    proc._event_read = r_fd
    extra_fds: list[int] = [r_fd]
    for chunk in lines:
        os.write(w_fd, chunk)
    if keep_open:
        extra_fds.append(w_fd)
    else:
        os.close(w_fd)
    monkeypatch.setattr(proc, "_writer", io.BytesIO(), raising=False)
    proc._stdout = io.BytesIO()
    proc._stderr = io.BytesIO()
    stub_p = _StubPopen(returncode, wait_timeout=wait_timeout)
    monkeypatch.setattr(proc, "_proc", stub_p, raising=False)
    proc._stack = contextlib.ExitStack()
    return proc, stub_p, extra_fds


def _close_fds(fds: list[int]) -> None:
    for fd in fds:
        os.close(fd)


def test_gate_cache_smt_and_private_dir_defensive_branches(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Cover non-regular SMT dynlib, mismatched hash, and bad-mode or symlink cache dir."""
    dpath = tmp_path / "dir_not_file"
    dpath.mkdir()
    monkeypatch.setattr(lgc, "PINNED_SMT_DYNLIB", dpath)
    with pytest.raises(lgc.LeanParserGateError, match="not a regular file"):
        lgc.open_verified_smt_dynlib()
    bad_so = tmp_path / "bad.so"
    bad_so.write_bytes(b"wrong")
    monkeypatch.setattr(lgc, "PINNED_SMT_DYNLIB", bad_so)
    with pytest.raises(lgc.LeanParserGateError, match="pinned hash"):
        lgc.open_verified_smt_dynlib()
    monkeypatch.undo()

    fake_tmp = tmp_path / "cache_root"
    fake_tmp.mkdir()
    monkeypatch.setattr(tempfile, "gettempdir", lambda: str(fake_tmp))
    bad_dir = fake_tmp / f"corvis_lean_frontend_v1_{os.getuid()}"
    bad_dir.mkdir(mode=0o755)
    os.chmod(bad_dir, 0o755)
    fd_fresh, path_fresh = lgc._open_private_cache_dir(os.getuid())
    os.close(fd_fresh)
    assert path_fresh != bad_dir
    bad_dir.rmdir()
    bad_dir.symlink_to(tmp_path)
    fd_fresh2, path_fresh2 = lgc._open_private_cache_dir(os.getuid())
    os.close(fd_fresh2)
    assert path_fresh2 != bad_dir


def test_native_frontend_init_and_exchange_defensive_branches(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Cover NativeFrontendProcess init cleanup, status edges, and exchange error checks."""
    with pytest.raises(ValueError, match="positive finite number of seconds or None"):
        lf._validate_timeout(0.0)
    lf._validate_timeout(None)
    lf._validate_timeout(300.0)
    monkeypatch.setattr(
        lf, "open_verified_gate_binary", lambda _c: (os.open(os.devnull, os.O_RDONLY), "h", "/sys")
    )
    monkeypatch.setattr(lf, "resolve_pinned_lean", lambda: "lean")
    monkeypatch.setattr(lf, "lean_lib_path", lambda: "")

    def _boom_smt() -> int:
        raise OSError("no smt")

    monkeypatch.setattr(lf, "open_verified_smt_dynlib", _boom_smt)
    with pytest.raises(OSError, match="no smt"):
        lf.NativeFrontendProcess(use_smt=True)
    monkeypatch.undo()

    p_closed, _, fds_closed = _make_stub_proc(monkeypatch, advice_only=True, lines=[])
    p_closed._closed = True
    with pytest.raises(lgc.LeanParserGateError, match="closed"):
        p_closed._require_ready(1.0)
    _close_fds(fds_closed)

    p_adv, _, fds_adv = _make_stub_proc(monkeypatch, advice_only=True, lines=[])
    with pytest.raises(lgc.LeanParserGateError, match="fresh counted process"):
        p_adv.run(
            "x", module="M", role="proof", policy="untrusted",
            output=tmp_path / "M.olean", timeout_seconds=None,
        )
    with pytest.raises(lgc.LeanParserGateError, match="fresh non-advice process"):
        p_adv.run_signature_equiv(
            SignatureEquivSpec(header="", signature=": True", canonical_name="T"),
            module="M", timeout_seconds=None,
        )
    inv_surv = p_adv.run_source_survey("-- \u200b\n", module="M", timeout_seconds=None)
    assert inv_surv.verdict == "refused"
    _close_fds(fds_adv)

    p_cnt, _, fds_cnt = _make_stub_proc(monkeypatch, advice_only=False, lines=[])
    with pytest.raises(lgc.LeanParserGateError, match="fresh artifact path"):
        p_cnt.run(
            "x", module="M", role="proof", policy="untrusted",
            output=tmp_path / "M.txt", timeout_seconds=None,
        )
    monkeypatch.setattr(p_cnt, "close", lambda: None)
    sig_inv = p_cnt.run_signature_equiv(
        SignatureEquivSpec(header="-- \u200b", signature=": True", canonical_name="T"),
        module="M", timeout_seconds=None,
    )
    assert sig_inv.verdict == "refused" and sig_inv.reason == "policy_refused"
    surv_inv = p_cnt.run_source_survey("-- \u200b", module="M", timeout_seconds=None)
    assert surv_inv.verdict == "refused"
    _close_fds(fds_cnt)

    p_eof, _, fds_eof = _make_stub_proc(monkeypatch, advice_only=False, lines=[])
    monkeypatch.setattr(p_eof, "close", lambda: None)
    r_eof = p_eof.run(
        "theorem t : True := trivial\n",
        module="M",
        role="proof",
        policy="untrusted",
        output=tmp_path / "Eof.olean",
        timeout_seconds=None,
    )
    assert r_eof.status == "protocol_error"
    _close_fds(fds_eof)

    p_stub, stub_p, fds_stub = _make_stub_proc(monkeypatch, advice_only=False, lines=[])
    monkeypatch.setattr(p_stub, "close", lambda: None)
    monkeypatch.setattr(
        p_stub, "_exchange", lambda req, _s, **_kw: (_done_event(req), (), (), "", "", "")
    )
    r_noart = p_stub.run(
        "theorem t : True := trivial\n",
        module="M",
        role="proof",
        policy="untrusted",
        output=tmp_path / "NoArt.olean",
        timeout_seconds=None,
    )
    assert r_noart.status == "protocol_error"
    stub_p.returncode = 1
    monkeypatch.setattr(
        p_stub,
        "_exchange",
        lambda req, _s, **_kw: (_done_event(req, phase="equal"), (), (), "", "", ""),
    )
    r_sigeq = p_stub.run_signature_equiv(
        SignatureEquivSpec(header="", signature=": True", canonical_name="T"),
        module="M", timeout_seconds=None,
    )
    assert r_sigeq.verdict == "refused" and r_sigeq.reason == "protocol_error"
    monkeypatch.setattr(
        p_stub,
        "_exchange",
        lambda req, _s, **_kw: (_done_event(req, phase="error", oob=True), (), (), "", "", ""),
    )
    r_sigoob = p_stub.run_signature_equiv(
        SignatureEquivSpec(header="", signature=": True", canonical_name="T"),
        module="M", timeout_seconds=None,
    )
    assert r_sigoob.verdict == "refused" and r_sigoob.reason == "out_of_budget"
    assert r_sigoob.budget_limit_kind == "heartbeats"
    assert r_sigoob.budget_limit_heartbeats == 400000
    monkeypatch.setattr(
        p_stub,
        "_exchange",
        lambda req, _s, **_kw: (_done_event(req, phase="done"), (), (), "", "", ""),
    )
    r_svnz = p_stub.run_source_survey(
        "theorem t : True := trivial\n", module="M", timeout_seconds=None
    )
    assert r_svnz.verdict == "protocol_error"
    monkeypatch.setattr(
        p_stub,
        "_exchange",
        lambda req, _s, **_kw: (_done_event(req, phase="error", oob=True), (), (), "", "", ""),
    )
    r_svoob = p_stub.run_source_survey(
        "theorem t : True := trivial\n", module="M", timeout_seconds=None
    )
    assert r_svoob.verdict == "out_of_budget"
    assert r_svoob.budget_limit_kind == "heartbeats"
    assert r_svoob.budget_limit_heartbeats == 400000
    # None terminal without failure must fail closed across all three entrypoints
    monkeypatch.setattr(p_stub, "_exchange", lambda *_a, **_kw: (None, (), (), "", "", ""))
    assert (
        p_stub.run(
            "theorem t : True := trivial\n",
            module="M",
            role="proof",
            policy="untrusted",
            output=tmp_path / "NoneTerm.olean",
            timeout_seconds=None,
        ).status
        == "protocol_error"
    )
    r_signone = p_stub.run_signature_equiv(
        SignatureEquivSpec(header="", signature=": True", canonical_name="T"),
        module="M", timeout_seconds=None,
    )
    assert r_signone.verdict == "refused" and r_signone.reason == "protocol_error"
    assert (
        p_stub.run_source_survey(
            "theorem t : True := trivial\n", module="M", timeout_seconds=None
        ).verdict
        == "protocol_error"
    )
    _close_fds(fds_stub)

    def _run_ex(
        *,
        lines: list[bytes],
        keep_open: bool = False,
        wait_timeout: bool = False,
        oversize: bool = False,
        timeout_seconds: float | None = 1.0,
    ) -> str:
        p, _, fds = _make_stub_proc(
            monkeypatch,
            advice_only=False,
            lines=lines,
            keep_open=keep_open,
            wait_timeout=wait_timeout,
        )
        req_s = FrontendRequest(
            request_id="0" * 32,
            module="M",
            source="x",
            source_sha256="2d711642b726b04401627ca9fbac32f5c8530fb1903cc4db02258717921a4881",
            role="proof",
            output="/tmp/M.olean",
            local_imports=(),
        )
        sess = _ImmediateDoneSession(req_s, _done_event(req_s))
        if oversize:
            monkeypatch.setattr(os, "read", lambda _fd, _n: b"a" * (16 * 1024 * 1024 + 1))
        _, _, _, fail, _, _ = p._exchange(
            req_s,
            sess,
            started=time.monotonic(),
            timeout_seconds=timeout_seconds,
            terminal_phases=frozenset({"done"}),
        )
        if oversize:
            monkeypatch.undo()
        _close_fds(fds)
        return fail

    assert _run_ex(lines=[b"{}\n"], timeout_seconds=None) == ""
    assert _run_ex(lines=[b"{}\nextra"]) == "protocol_error"
    assert _run_ex(lines=[b"{}\n"], keep_open=True) == "protocol_error"
    assert _run_ex(lines=[b"{}\n"], wait_timeout=True) == "out_of_budget"
    assert _run_ex(lines=[b"x"], oversize=True) == "protocol_error"

    p_tr, _, fds_tr = _make_stub_proc(monkeypatch, advice_only=False, lines=[b"{}\n"])
    req_t = FrontendRequest(
        request_id="0" * 32,
        module="M",
        source="x",
        source_sha256="2d711642b726b04401627ca9fbac32f5c8530fb1903cc4db02258717921a4881",
        role="proof",
        output="/tmp/M.olean",
        local_imports=(),
    )
    sess_t = _ImmediateDoneSession(req_t, _done_event(req_t))
    real_read = os.read
    reads = [0]

    def _read_then_trail(fd: int, n: int) -> bytes:
        reads[0] += 1
        return real_read(fd, n) if reads[0] == 1 else b"!"

    monkeypatch.setattr(os, "read", _read_then_trail)
    _, _, _, fail_tr, _, _ = p_tr._exchange(
        req_t,
        sess_t,
        started=time.monotonic(),
        timeout_seconds=1.0,
        terminal_phases=frozenset({"done"}),
    )
    assert fail_tr == "protocol_error"
    monkeypatch.undo()
    _close_fds(fds_tr)


def test_native_frontend_cli_dispatch_paths(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Cover _main CLI modes and argument-validation errors."""
    spec_file = tmp_path / "spec.json"
    spec_file.write_text(
        SignatureEquivSpec(header="", signature=": True", canonical_name="T").model_dump_json(),
        encoding="utf-8",
    )
    src_file = tmp_path / "Src.lean"
    src_file.write_text("theorem t : True := trivial\n", encoding="utf-8")
    ok_sig = SignatureEquivResult(
        verdict="equal",
        reason="equal",
        options=None,
        command_heartbeats=(),
        diagnostics=(),
        findings=(),
        errors=(),
        command_ast_sha256=(),
        elapsed_seconds=0.01,
        stdout="",
        stderr="",
    )
    ok_surv = SourceSurveyResult(
        verdict="elaborated",
        incomplete=False,
        options=None,
        survey_options=(),
        command_heartbeats=(),
        diagnostics=(),
        findings=(),
        errors=(),
        command_ast_sha256=(),
        elapsed_seconds=0.01,
        stdout="",
        stderr="",
    )
    ok_res = FrontendResult(
        status="passed",
        options=None,
        command_heartbeats=(),
        diagnostics=(),
        findings=(),
        errors=(),
        command_ast_sha256=(),
        elapsed_seconds=0.01,
        stdout="",
        stderr="",
    )
    monkeypatch.setattr(lf, "check_signature_equivalence", lambda *_a, **_kw: ok_sig)
    monkeypatch.setattr(lf, "survey_lean_source", lambda *_a, **_kw: ok_surv)
    monkeypatch.setattr(lf, "compile_lean_source", lambda *_a, **_kw: ok_res)

    class _FakeAdvCtx:
        def __init__(self, **_kw: object) -> None:
            pass

        def __enter__(self) -> _FakeAdvCtx:
            return self

        def __exit__(self, *_a: object) -> None:
            pass

        def run(self, *_a: object, **_kw: object) -> FrontendResult:
            return ok_res.model_copy(update={"status": "advice"})

    monkeypatch.setattr(lf, "NativeFrontendProcess", _FakeAdvCtx)

    for argv, expected_rc in (
        (["lf", "--module", "M", "--signature-equiv", str(spec_file)], 0),
        (["lf", "--module", "M", "--source", str(src_file), "--source-survey"], 0),
        (
            [
                "lf",
                "--module",
                "M",
                "--source",
                str(src_file),
                "--role",
                "proof",
                "--output",
                str(tmp_path / "O.olean"),
            ],
            0,
        ),
        (["lf", "--module", "M", "--source", str(src_file), "--role", "proof", "--advice"], 0),
    ):
        monkeypatch.setattr(sys, "argv", argv)
        assert lf._main() == expected_rc

    for bad_argv in (
        ["lf", "--module", "M", "--signature-equiv", str(spec_file), "--core"],
        ["lf", "--module", "M", "--source-survey"],
        ["lf", "--module", "M", "--advice"],
    ):
        monkeypatch.setattr(sys, "argv", bad_argv)
        with pytest.raises(SystemExit):
            lf._main()

    monkeypatch.setattr(sys, "argv", ["lf", "--module", "M", "--advice"])
    with pytest.raises(SystemExit):
        runpy.run_module("erdos_verifier.lean_frontend", run_name="__main__")


def test_approval_session_term_policy_state_machine_branches() -> None:
    """Cover namespace depth, stray end, post-def extra commands, and missing-def terminal."""
    from erdos_verifier.lean_syntax_payload import WireCommand

    opts = FrontendOptions(max_heartbeats=400000, async_elaboration=False, trust_level=0)

    def _mk_session() -> tuple[ApprovalSession, FrontendRequest]:
        req = FrontendRequest(
            request_id="1" * 32,
            module="M",
            source="x",
            source_sha256="2d711642b726b04401627ca9fbac32f5c8530fb1903cc4db02258717921a4881",
            role="proof",
            output="/dev/null",
            local_imports=(),
            operation="advice",
        )
        sess = ApprovalSession(
            req, policy="term", allowed_local_imports=frozenset(), allow_hammer_tactics=False
        )
        hdr = FrontendEvent(
            request_id=req.request_id, module=req.module, source_sha256=req.source_sha256,
            role=req.role, index=0, phase="header", ast="{}", options=opts,
            command_heartbeats=(), out_of_budget=False, diagnostics=(),
            syntax=WireSyntax(
                parse_errors=(), imports=("Init",), header_kinds=(), commands=(), locked_syntax=()
            ),
        )
        _, hits = sess.accept(hdr.model_dump_json())
        assert hits == ()
        return sess, req

    def _cmd_ev(req: FrontendRequest, idx: int, kind: str, decl_kind: str = "") -> str:
        cmd = WireCommand(
            line=idx + 1, kind=kind, decl_kind=decl_kind, text="", modifiers=(), attrs=(),
            tactics=(), set_options=(), idents=(), all_kinds=(kind,), term_kinds=(),
            mixfix_kinds=(), forbidden_scopes=(), decl_names=(), local_binders=(),
            has_open_in_config=False,
        )
        return FrontendEvent(
            request_id=req.request_id, module=req.module, source_sha256=req.source_sha256,
            role=req.role, index=idx, phase="command", ast="{}", options=opts,
            command_heartbeats=(), out_of_budget=False, diagnostics=(),
            syntax=WireSyntax(
                parse_errors=(), imports=(), header_kinds=(), commands=(cmd,), locked_syntax=()
            ),
        ).model_dump_json()

    def _done_ev(req: FrontendRequest, idx: int) -> str:
        return FrontendEvent(
            request_id=req.request_id, module=req.module, source_sha256=req.source_sha256,
            role=req.role, index=idx, phase="done", ast="", options=opts,
            command_heartbeats=(1,) * (idx - 1), out_of_budget=False, diagnostics=(),
            syntax=WireSyntax(
                parse_errors=(), imports=(), header_kinds=(), commands=(), locked_syntax=()
            ),
        ).model_dump_json()

    # Balanced pre-def namespace/end + open + wrapped namespace/def/end + done -> passes.
    s1, r1 = _mk_session()
    assert s1.accept(_cmd_ev(r1, 1, "Lean.Parser.Command.namespace"))[1] == ()
    assert s1.accept(_cmd_ev(r1, 2, "Lean.Parser.Command.end"))[1] == ()
    assert s1.accept(_cmd_ev(r1, 3, "Lean.Parser.Command.open"))[1] == ()
    assert s1.accept(_cmd_ev(r1, 4, "Lean.Parser.Command.namespace"))[1] == ()
    assert s1.accept(
        _cmd_ev(r1, 5, "Lean.Parser.Command.declaration", "Lean.Parser.Command.definition")
    )[1] == ()
    assert s1.accept(_cmd_ev(r1, 6, "Lean.Parser.Command.end"))[1] == ()
    assert s1.accept(_done_ev(r1, 7))[1] == ()

    # Stray end before any namespace -> FORBIDDEN_TERM_EXTRA_CMD.
    s2, r2 = _mk_session()
    assert any(
        f[0] == "FORBIDDEN_TERM_EXTRA_CMD"
        for f in s2.accept(_cmd_ev(r2, 1, "Lean.Parser.Command.end"))[1]
    )

    # Extra end after def when namespace depth is already 0 -> FORBIDDEN_TERM_EXTRA_CMD.
    s3, r3 = _mk_session()
    assert s3.accept(
        _cmd_ev(r3, 1, "Lean.Parser.Command.declaration", "Lean.Parser.Command.definition")
    )[1] == ()
    assert any(
        f[0] == "FORBIDDEN_TERM_EXTRA_CMD"
        for f in s3.accept(_cmd_ev(r3, 2, "Lean.Parser.Command.end"))[1]
    )

    # Unclosed namespace at done -> FORBIDDEN_TERM_MISSING_DEF.
    s4, r4 = _mk_session()
    assert s4.accept(_cmd_ev(r4, 1, "Lean.Parser.Command.namespace"))[1] == ()
    assert s4.accept(
        _cmd_ev(r4, 2, "Lean.Parser.Command.declaration", "Lean.Parser.Command.definition")
    )[1] == ()
    assert any(f[0] == "FORBIDDEN_TERM_MISSING_DEF" for f in s4.accept(_done_ev(r4, 3))[1])

    # Zero definitions at done -> FORBIDDEN_TERM_MISSING_DEF.
    s5, r5 = _mk_session()
    assert any(f[0] == "FORBIDDEN_TERM_MISSING_DEF" for f in s5.accept(_done_ev(r5, 1))[1])

    # Disallowed command kind (section) under term policy -> FORBIDDEN_COMMAND.
    s6, r6 = _mk_session()
    assert any(
        f[0] == "FORBIDDEN_COMMAND"
        for f in s6.accept(_cmd_ev(r6, 1, "Lean.Parser.Command.section"))[1]
    )
