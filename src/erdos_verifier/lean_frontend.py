"""Fresh-process Lean compiler: native parse, Python policy, identical-AST elaboration."""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import math
import os
import secrets
import select
import signal
import subprocess
import tempfile
import time
from pathlib import Path
from typing import IO

from erdos_verifier import lean_frontend_models as _models
from erdos_verifier.lean_frontend_command import LeanSourceRole
from erdos_verifier.lean_frontend_session import ApprovalSession
from erdos_verifier.lean_gate_cache import (
    LeanParserGateError,
    lean_lib_path,
    open_verified_gate_binary,
    open_verified_smt_dynlib,
    resolve_pinned_lean,
)
from erdos_verifier.lean_parser_models import GatePolicy
from erdos_verifier.lean_survey_profile import validate_survey_options
from erdos_verifier.lean_syntax_filter import scan_invisible_and_control_chars

_AnyRequest = (
    _models.FrontendRequest | _models.SignatureEquivRequest | _models.SourceSurveyRequest
)


def _validate_timeout(timeout_seconds: float | None) -> None:
    if timeout_seconds is not None and (not math.isfinite(timeout_seconds) or timeout_seconds <= 0):
        raise ValueError("Frontend deadline must be a positive finite number of seconds or None")


def _budget_fields(
    failure: str, terminal: _models.FrontendEvent | None, timeout_seconds: float | None,
) -> tuple[_models.BudgetLimitKind | None, float | None, int | None]:
    if failure == "out_of_budget":
        return "wall_clock", timeout_seconds, None
    if not failure and terminal is not None and terminal.out_of_budget:
        return "heartbeats", None, terminal.options.max_heartbeats
    return None, None, None


def _anonymous_temp_file() -> IO[bytes]:
    fd, path = tempfile.mkstemp(prefix="lean-frontend-")
    os.unlink(path)
    return os.fdopen(fd, "w+b")


class NativeFrontendProcess:
    """One native process; advice may reuse headers, counted compilation never does."""

    def __init__(
        self, *, libraries: tuple[Path, ...] = (), advice_only: bool = True,
        use_smt: bool = False,
    ) -> None:
        self.advice_only = advice_only
        self._closed = False
        binary, _, sysroot = open_verified_gate_binary(resolve_pinned_lean())
        request_read, request_write = os.pipe()
        self._event_read, event_write = os.pipe()
        self._stack = contextlib.ExitStack()
        self._stdout = self._stack.enter_context(_anonymous_temp_file())
        self._stderr = self._stack.enter_context(_anonymous_temp_file())
        env = dict(os.environ, LEAN_SYSROOT=sysroot,
            LEAN_PATH=":".join((*map(str, libraries), lean_lib_path())))
        dynlib = -1
        try:
            if use_smt:
                dynlib = open_verified_smt_dynlib()
            self._proc = subprocess.Popen(
                [f"/proc/self/fd/{binary}", str(request_read), str(event_write),
                 *([str(dynlib)] if use_smt else [])],
                pass_fds=(binary, request_read, event_write, *((dynlib,) if use_smt else ())),
                stdin=subprocess.DEVNULL,
                stdout=self._stdout, stderr=self._stderr, env=env, start_new_session=True,
            )
        except BaseException:
            for descriptor in (request_write, self._event_read):
                os.close(descriptor)
            self._stack.close()
            raise
        finally:
            for descriptor in (binary, request_read, event_write):
                os.close(descriptor)
            if dynlib >= 0:
                os.close(dynlib)
        self._writer = os.fdopen(request_write, "wb")

    @property
    def pid(self) -> int:
        return self._proc.pid

    @property
    def running(self) -> bool:
        """Whether this process can serve another advisory request."""
        return not self._closed and self._proc.poll() is None

    def __enter__(self) -> NativeFrontendProcess:
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()

    def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        with contextlib.suppress(ProcessLookupError):
            os.killpg(self._proc.pid, signal.SIGKILL)
        self._proc.wait()
        self._writer.close()
        os.close(self._event_read)
        self._stack.close()

    def _exchange(
        self, request: _AnyRequest,
        session: ApprovalSession, *, started: float, timeout_seconds: float | None,
        terminal_phases: frozenset[str],
    ) -> tuple[_models.FrontendEvent | None, tuple[tuple[str, str, int, str], ...],
               tuple[str, ...], str, str, str]:
        findings: tuple[tuple[str, str, int, str], ...] = ()
        errors: tuple[str, ...] = ()
        terminal: _models.FrontendEvent | None = None
        failure = ""
        stdout_start, stderr_start = self._stdout.tell(), self._stderr.tell()
        try:
            self._writer.write((request.model_dump_json() + "\n").encode())
            self._writer.flush()
            buffer = bytearray()
            while not session.finished:
                if timeout_seconds is None:
                    select.select([self._event_read], [], [])
                else:
                    rem = started + timeout_seconds - time.monotonic()
                    if rem <= 0 or not select.select([self._event_read], [], [], rem)[0]:
                        msg = _models.format_wall_clock_timeout(timeout_seconds)
                        raise TimeoutError(f"Native frontend approval deadline expired ({msg})")
                chunk = os.read(self._event_read, 65536)
                if not chunk:
                    raise ValueError("Native frontend closed before its terminal event")
                buffer.extend(chunk)
                if len(buffer) > 16 * 1024 * 1024:
                    raise ValueError("Frontend event exceeds the bounded channel size")
                while b"\n" in buffer:
                    line, _, rest = buffer.partition(b"\n")
                    buffer = bytearray(rest)
                    raw = line.decode("utf-8")
                    event, hits = session.accept(raw)
                    if hits:
                        findings = hits
                    if event.phase in terminal_phases:
                        if buffer:
                            raise ValueError("Frontend emitted trailing protocol data")
                        terminal, errors = event, event.syntax.parse_errors
                        break
                    self._writer.write((_models.FrontendApproval(
                        approve=not findings, event=raw).model_dump_json() + "\n").encode())
                    self._writer.flush()
            if (
                terminal is not None
                and not self.advice_only
                and terminal.phase in {"done", "equal"}
            ):
                wait_to = (None if timeout_seconds is None
                           else max(0.001, started + timeout_seconds - time.monotonic()))
                self._proc.wait(timeout=wait_to)
                if not select.select([self._event_read], [], [], 0)[0]:
                    raise ValueError("Frontend channel remained open after completion")
                if os.read(self._event_read, 1):
                    raise ValueError("Frontend emitted trailing protocol data")
        except (TimeoutError, subprocess.TimeoutExpired) as exc:
            errors, failure = (str(exc),), "out_of_budget"
        except (OSError, ValueError) as exc:
            errors, failure = (str(exc),), "protocol_error"
        self._stdout.seek(stdout_start)
        stdout = self._stdout.read(65536).decode("utf-8", errors="replace")
        self._stdout.seek(0, os.SEEK_END)
        self._stderr.seek(stderr_start)
        stderr = self._stderr.read(65536).decode("utf-8", errors="replace")
        self._stderr.seek(0, os.SEEK_END)
        return terminal, findings, errors, failure, stdout, stderr

    def _require_ready(self, timeout_seconds: float | None) -> None:
        if self._closed:
            raise LeanParserGateError("Native frontend process is closed")
        _validate_timeout(timeout_seconds)

    def run(
        self, source: str, *, module: str, role: LeanSourceRole, policy: GatePolicy,
        output: Path | None = None, allowed_local_imports: frozenset[str] = frozenset(),
        allow_hammer_tactics: bool = False, timeout_seconds: float | None,
    ) -> _models.FrontendResult:
        """Approve each command before elaboration; advice can never produce an artifact."""
        self._require_ready(timeout_seconds)
        if self.advice_only != (output is None):
            raise LeanParserGateError("Only a fresh counted process may receive an output path")
        artifacts = () if output is None else (
            output, output.with_suffix(".olean.private"), output.with_suffix(".olean.server"),
            output.with_suffix(".ir"), output.with_suffix(".ir.sig"),
        )
        if output is not None and (
            output.suffix != ".olean" or any(p.exists() or p.is_symlink() for p in artifacts)
        ):
            raise LeanParserGateError("Frontend output must be a fresh artifact path")
        started = time.monotonic()
        request = _models.FrontendRequest(
            request_id=secrets.token_hex(16), module=module, source=source,
            source_sha256=hashlib.sha256(source.encode()).hexdigest(), role=role,
            output=str(output.resolve()) if output is not None else "/dev/null",
            local_imports=tuple(sorted(allowed_local_imports)),
            operation="advice" if self.advice_only else "compile",
        )
        session = ApprovalSession(request, policy=policy,
            allowed_local_imports=allowed_local_imports, allow_hammer_tactics=allow_hammer_tactics)
        findings = tuple(scan_invisible_and_control_chars(source))
        if findings:
            return _models.FrontendResult(status="refused", options=None, command_heartbeats=(),
                diagnostics=(), findings=findings, errors=(), command_ast_sha256=(),
                elapsed_seconds=time.monotonic() - started, stdout="", stderr="")
        terminal, findings, errors, failure, stdout, stderr = self._exchange(
            request, session, started=started, timeout_seconds=timeout_seconds,
            terminal_phases=frozenset({"done", "error", "refused"}),
        )
        status: _models.FrontendStatus = "protocol_error"
        success = False
        if failure:
            status = "out_of_budget" if failure == "out_of_budget" else "protocol_error"
        elif terminal is not None:
            success = terminal.phase == "done" and not errors and not findings
            status = (
                "out_of_budget" if terminal.out_of_budget
                else ("refused" if (terminal.phase == "refused" or findings) else "invalid")
            )
            if success and not self.advice_only:
                success = self._proc.returncode == 0 and output is not None and output.is_file()
                if not success:
                    errors = ("Native completion did not produce a verified artifact",)
                    status = "protocol_error"
        if not success:
            for artifact in artifacts:
                artifact.unlink(missing_ok=True)
        b_kind, b_secs, b_hb = _budget_fields(failure, terminal, timeout_seconds)
        result = _models.FrontendResult(
            status=("advice" if self.advice_only else "passed") if success else status,
            options=session.options, command_heartbeats=session.command_heartbeats,
            diagnostics=session.diagnostics, findings=findings, errors=errors,
            command_ast_sha256=tuple(session.digests), elapsed_seconds=time.monotonic() - started,
            stdout=stdout, stderr=stderr, budget_limit_kind=b_kind,
            budget_limit_seconds=b_secs, budget_limit_heartbeats=b_hb,
        )
        if not self.advice_only or (not success and status in {"protocol_error", "out_of_budget"}):
            self.close()
        return result

    def run_signature_equiv(
        self, spec: _models.SignatureEquivSpec, *, module: str,
        allowed_local_imports: frozenset[str] = frozenset(),
        timeout_seconds: float | None,
    ) -> _models.SignatureEquivResult:
        """Check structured signature equivalence in a fresh process without writing artifacts."""
        self._require_ready(timeout_seconds)
        if self.advice_only:
            raise LeanParserGateError("Signature equivalence requires a fresh non-advice process")
        started = time.monotonic()
        raw_parts = (spec.header, *spec.context_commands, *spec.decl_prefixes, spec.signature)
        pre_findings = tuple(
            hit for part in raw_parts for hit in scan_invisible_and_control_chars(part)
        )
        if pre_findings:
            self.close()
            return _models.SignatureEquivResult(
                verdict="refused", reason="policy_refused", options=None, command_heartbeats=(),
                diagnostics=(), findings=pre_findings, errors=(), command_ast_sha256=(),
                elapsed_seconds=time.monotonic() - started, stdout="", stderr="",
            )
        request = _models.SignatureEquivRequest(
            request_id=secrets.token_hex(16), module=module, header=spec.header,
            context_commands=spec.context_commands, decl_prefixes=spec.decl_prefixes,
            signature=spec.signature, canonical_name=spec.canonical_name,
            universe_params=spec.universe_params,
            source_sha256=_models.signature_equiv_payload_sha256(
                header=spec.header, context_commands=spec.context_commands,
                decl_prefixes=spec.decl_prefixes, signature=spec.signature,
                canonical_name=spec.canonical_name, universe_params=spec.universe_params,
            ),
            local_imports=tuple(sorted(allowed_local_imports)),
        )
        session = ApprovalSession(
            request, policy="core", allowed_local_imports=allowed_local_imports,
            allow_hammer_tactics=False,
        )
        terminal, findings, errors, failure, stdout, stderr = self._exchange(
            request, session, started=started, timeout_seconds=timeout_seconds,
            terminal_phases=frozenset({"equal", "not_equal", "error", "refused"}),
        )
        verdict: _models.SignatureEquivVerdict = "refused"
        reason = failure or "protocol_error"
        if not failure and terminal is not None:
            if terminal.phase == "equal" and not errors and self._proc.returncode == 0:
                verdict, reason = "equal", "equal"
            elif terminal.phase == "equal":
                verdict, reason = "refused", "protocol_error"
                errors = (*errors, "Native signature equivalence exited non-zero")
            elif terminal.phase == "not_equal":
                verdict, reason = "not_equal", "not_equal"
            elif terminal.phase == "refused":
                verdict, reason = "refused", "policy_refused"
            elif terminal.out_of_budget:
                verdict, reason = "refused", "out_of_budget"
            else:
                verdict, reason = "refused", "parse_or_elab_error"
        self.close()
        b_kind, b_secs, b_hb = _budget_fields(failure, terminal, timeout_seconds)
        return _models.SignatureEquivResult(
            verdict=verdict, reason=reason, options=session.options,
            command_heartbeats=session.command_heartbeats, diagnostics=session.diagnostics,
            findings=findings, errors=errors, command_ast_sha256=tuple(session.digests),
            elapsed_seconds=time.monotonic() - started, stdout=stdout, stderr=stderr,
            budget_limit_kind=b_kind, budget_limit_seconds=b_secs, budget_limit_heartbeats=b_hb,
        )

    def run_source_survey(
        self, source: str, *, module: str, survey_options: tuple[str, ...] = (),
        allowed_local_imports: frozenset[str] = frozenset(),
        timeout_seconds: float | None,
    ) -> _models.SourceSurveyResult:
        """Audit and elaborate one public statement under a closed option profile (no `.olean`)."""
        self._require_ready(timeout_seconds)
        normalized_options = validate_survey_options(survey_options)
        started = time.monotonic()
        pre_findings = tuple(scan_invisible_and_control_chars(source))
        if pre_findings:
            if not self.advice_only:
                self.close()
            return _models.SourceSurveyResult(
                verdict="refused", incomplete=False, options=None,
                survey_options=normalized_options, command_heartbeats=(), diagnostics=(),
                findings=pre_findings, errors=(), command_ast_sha256=(),
                elapsed_seconds=time.monotonic() - started, stdout="", stderr="",
            )
        request = _models.SourceSurveyRequest(
            request_id=secrets.token_hex(16), module=module, source=source,
            source_sha256=hashlib.sha256(source.encode()).hexdigest(),
            local_imports=tuple(sorted(allowed_local_imports)),
            survey_options=normalized_options, reuse_header=self.advice_only,
        )
        session = ApprovalSession(
            request, policy="source_survey", allowed_local_imports=allowed_local_imports,
            allow_hammer_tactics=False,
        )
        terminal, findings, errors, failure, stdout, stderr = self._exchange(
            request, session, started=started, timeout_seconds=timeout_seconds,
            terminal_phases=frozenset({"done", "error", "refused"}),
        )
        verdict: _models.SourceSurveyVerdict = (
            "out_of_budget" if failure == "out_of_budget" else "protocol_error"
        )
        if not failure and terminal is not None:
            if terminal.phase == "done" and not errors and (
                self.advice_only or self._proc.returncode == 0
            ):
                verdict = "elaborated"
            elif terminal.phase == "done":
                errors = (*errors, "Native source survey exited non-zero")
            elif terminal.out_of_budget:
                verdict = "out_of_budget"
            else:
                verdict = "refused" if terminal.phase == "refused" else "invalid"
        if not self.advice_only or verdict in {"protocol_error", "out_of_budget"}:
            self.close()
        b_kind, b_secs, b_hb = _budget_fields(failure, terminal, timeout_seconds)
        return _models.SourceSurveyResult(
            verdict=verdict, incomplete=session.saw_sorry, options=session.options,
            survey_options=normalized_options, command_heartbeats=session.command_heartbeats,
            diagnostics=session.diagnostics, findings=findings, errors=errors,
            command_ast_sha256=tuple(session.digests), elapsed_seconds=time.monotonic() - started,
            stdout=stdout, stderr=stderr, budget_limit_kind=b_kind,
            budget_limit_seconds=b_secs, budget_limit_heartbeats=b_hb,
        )


def compile_lean_source(
    source: str, *, module: str, role: LeanSourceRole, policy: GatePolicy,
    output: Path, libraries: tuple[Path, ...] = (),
    allowed_local_imports: frozenset[str] = frozenset(),
    allow_hammer_tactics: bool = False, timeout_seconds: float | None,
    use_smt: bool = False,
) -> _models.FrontendResult:
    """Compile a counted module in a fresh native process, never an advice process."""
    _validate_timeout(timeout_seconds)
    with NativeFrontendProcess(libraries=libraries, advice_only=False, use_smt=use_smt) as process:
        return process.run(source, module=module, role=role, policy=policy, output=output,
            allowed_local_imports=allowed_local_imports,
            allow_hammer_tactics=allow_hammer_tactics, timeout_seconds=timeout_seconds)


def check_signature_equivalence(
    spec: _models.SignatureEquivSpec, *, module: str, libraries: tuple[Path, ...] = (),
    allowed_local_imports: frozenset[str] = frozenset(), timeout_seconds: float | None,
) -> _models.SignatureEquivResult:
    """Check one structured signature against its canonical Prop in a fresh native process."""
    _validate_timeout(timeout_seconds)
    with NativeFrontendProcess(libraries=libraries, advice_only=False) as process:
        return process.run_signature_equiv(
            spec, module=module, allowed_local_imports=allowed_local_imports,
            timeout_seconds=timeout_seconds,
        )


def survey_lean_source(
    source: str, *, module: str, survey_options: tuple[str, ...] = (),
    libraries: tuple[Path, ...] = (), allowed_local_imports: frozenset[str] = frozenset(),
    timeout_seconds: float | None,
) -> _models.SourceSurveyResult:
    """Survey one public statement in a fresh process under a closed option profile."""
    _validate_timeout(timeout_seconds)
    with NativeFrontendProcess(libraries=libraries, advice_only=False) as process:
        return process.run_source_survey(
            source, module=module, survey_options=survey_options,
            allowed_local_imports=allowed_local_imports, timeout_seconds=timeout_seconds,
        )


def _main() -> int:
    """Run the same compiler from the verifier's bounded command runner."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--module", required=True)
    op = parser.add_mutually_exclusive_group(required=True)
    op.add_argument("--output", type=Path)
    op.add_argument("--advice", action="store_true")
    op.add_argument("--signature-equiv", type=Path)
    op.add_argument("--source-survey", action="store_true")
    parser.add_argument("--role", choices=("statement", "proof"))
    policy = parser.add_mutually_exclusive_group()
    policy.add_argument("--core", action="store_true")
    policy.add_argument("--term", action="store_true")
    for flag in ("--hammer", "--smt"):
        parser.add_argument(flag, action="store_true")
    for flag in ("--local-import", "--survey-option"):
        parser.add_argument(flag, action="append", default=[])
    args = parser.parse_args()
    libs = tuple(Path(p) for p in os.environ.get("LEAN_PATH", "").split(":") if p)
    local_imports = frozenset(args.local_import)
    if args.signature_equiv is not None:
        if any((args.source, args.role, args.core, args.term, args.hammer, args.smt,
                args.survey_option)):
            parser.error("--signature-equiv does not accept compile or survey flags")
        spec = _models.SignatureEquivSpec.model_validate_json(
            args.signature_equiv.read_text("utf-8"))
        sig_res = check_signature_equivalence(spec, module=args.module, libraries=libs,
            allowed_local_imports=local_imports, timeout_seconds=None)
        print(sig_res.model_dump_json())
        return (0 if sig_res.verdict == "equal" else 124 if sig_res.reason == "out_of_budget"
                else 1 if sig_res.verdict == "not_equal" else 2)
    if args.source_survey:
        if args.source is None or any((args.role, args.core, args.term, args.hammer, args.smt)):
            parser.error("--source-survey requires --source and accepts only survey options")
        surv = survey_lean_source(args.source.read_text("utf-8"), module=args.module,
            survey_options=tuple(args.survey_option), libraries=libs,
            allowed_local_imports=local_imports, timeout_seconds=None)
        print(surv.model_dump_json())
        return (0 if surv.verdict == "elaborated" else 124 if surv.verdict == "out_of_budget"
                else 1 if surv.verdict == "invalid" else 2)
    if args.source is None or args.role is None or args.survey_option:
        parser.error("--source and --role are required for --output and --advice")
    pol: GatePolicy = "core" if args.core else ("term" if args.term else "untrusted")
    src = args.source.read_text("utf-8")
    if args.output is not None:
        res = compile_lean_source(src, module=args.module, role=args.role, policy=pol,
            output=args.output, libraries=libs, allowed_local_imports=local_imports,
            allow_hammer_tactics=args.hammer, timeout_seconds=None, use_smt=args.smt)
    else:
        with NativeFrontendProcess(libraries=libs, advice_only=True, use_smt=args.smt) as proc:
            res = proc.run(src, module=args.module, role=args.role, policy=pol, output=None,
                allowed_local_imports=local_imports, allow_hammer_tactics=args.hammer,
                timeout_seconds=None)
    print(res.model_dump_json())
    return 0 if res.status in {"passed", "advice"} else 124 if res.status == "out_of_budget" else 1

if __name__ == "__main__":
    raise SystemExit(_main())
