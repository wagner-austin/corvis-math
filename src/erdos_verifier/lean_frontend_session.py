"""Stateful per-request policy approval session for the native Lean frontend."""

from __future__ import annotations

import hashlib

from erdos_verifier.lean_frontend_models import (
    FrontendDiagnostic,
    FrontendEvent,
    FrontendOptions,
    FrontendRequest,
    SignatureEquivRequest,
    SourceSurveyRequest,
)
from erdos_verifier.lean_parser_models import GatePolicy
from erdos_verifier.lean_parser_policy import (
    evaluate_parsed_lean_syntax,
    has_forbidden_instance_class,
    has_local_instance_kind,
)


class ApprovalSession:
    """Bind each native event and retain cross-command policy context for one module."""

    def __init__(
        self,
        request: FrontendRequest | SignatureEquivRequest | SourceSurveyRequest,
        *,
        policy: GatePolicy,
        allowed_local_imports: frozenset[str],
        allow_hammer_tactics: bool,
    ) -> None:
        self.request = request
        self.policy = policy
        self.allowed_local_imports = allowed_local_imports
        self.allow_hammer_tactics = allow_hammer_tactics
        self.index = 0
        self._seen_forbidden_inst_class = False
        self._seen_local_inst = False
        self._seen_term_def = False
        self._term_ns_depth = 0
        self.digests: list[str] = []
        self.finished = False
        self.refusal_pending = False
        self.signature_seen = False
        self.saw_sorry = False
        self.options: FrontendOptions | None = None
        self.command_heartbeats: tuple[int, ...] = ()
        self.diagnostics: tuple[FrontendDiagnostic, ...] = ()

    def accept(self, raw: str) -> tuple[FrontendEvent, tuple[tuple[str, str, int, str], ...]]:
        if self.finished:
            raise ValueError("Frontend sent an event after completion")
        event = FrontendEvent.model_validate_json(raw)
        event.check_binding(self.request, self.index)
        if self.options is None:
            self.options = event.options
        elif self.options != event.options:
            raise ValueError("Frontend changed its fixed compilation options")
        is_sig_req = isinstance(self.request, SignatureEquivRequest)
        terminal_phases = (
            {"equal", "not_equal", "error", "refused"}
            if is_sig_req
            else {"done", "error", "refused"}
        )
        if event.phase in terminal_phases:
            expected_min_hb = max(0, self.index - 1)
            valid_hb = (
                len(event.command_heartbeats) >= max(0, self.index - 2)
                if is_sig_req
                else len(event.command_heartbeats) == expected_min_hb
            )
            if (
                (self.index == 0 and event.phase in {"done", "equal", "not_equal"})
                or (
                    is_sig_req
                    and event.phase in {"equal", "not_equal"}
                    and not self.signature_seen
                )
                or event.ast
                or event.syntax.commands
                or event.syntax.imports
                or event.syntax.header_kinds
                or event.syntax.locked_syntax
                or (event.phase == "error")
                != (bool(event.syntax.parse_errors) and event.phase != "not_equal")
                or (event.phase != "error" and event.out_of_budget)
                or (event.phase == "refused") != self.refusal_pending
                or not valid_hb
            ):
                raise ValueError("Frontend terminal event has invalid state")
            self.finished = True
            self.command_heartbeats = event.command_heartbeats
            self.diagnostics = event.diagnostics
            if self.policy == "term" and event.phase == "done" and (
                not self._seen_term_def or self._term_ns_depth != 0
            ):
                return event, (
                    ("FORBIDDEN_TERM_MISSING_DEF", "term_missing_def", 1, "missing_definition"),
                )
            return event, ()
        if is_sig_req and self.index > 0 and event.phase == "signature":
            if (
                self.signature_seen
                or not event.ast
                or event.command_heartbeats
                or event.out_of_budget
                or event.diagnostics
                or self.refusal_pending
            ):
                raise ValueError("Frontend signature sequence is invalid")
            parsed = event.syntax.parsed()
            if (
                parsed.parse_errors
                or parsed.locked_syntax
                or not parsed.commands
                or parsed.imports
                or parsed.header_kinds
            ):
                raise ValueError("Frontend signature contains errors or invalid structure")
            findings = evaluate_parsed_lean_syntax(
                parsed,
                policy="signature",
                role="statement",
                allowed_local_imports=self.allowed_local_imports,
                allow_hammer_tactics=False,
                prior_forbidden_inst_class=self._seen_forbidden_inst_class,
            )
            self.digests.append(hashlib.sha256(event.ast.encode()).hexdigest())
            self.signature_seen = True
            self.refusal_pending = bool(findings)
            if not findings:
                self.index += 1
            return event, findings
        expected_phase = "header" if self.index == 0 else "command"
        if (
            event.phase != expected_phase
            or not event.ast
            or event.command_heartbeats
            or event.out_of_budget
            or event.diagnostics
            or self.refusal_pending
            or self.signature_seen
        ):
            raise ValueError("Frontend command sequence is invalid")
        parsed = event.syntax.parsed()
        if parsed.parse_errors or parsed.locked_syntax:
            raise ValueError("Frontend approval event contains errors or recursive inputs")
        if event.phase == "command" and (
            not parsed.commands or parsed.imports or parsed.header_kinds
        ):
            raise ValueError("Frontend command contains an invalid header or empty AST")
        if event.phase == "header" and parsed.commands:
            raise ValueError("Frontend header contains commands")
        if any(has_forbidden_instance_class(c.idents) for c in parsed.commands):
            self._seen_forbidden_inst_class = True
        if any(has_local_instance_kind(c.all_kinds) for c in parsed.commands):
            self._seen_local_inst = True
        findings = evaluate_parsed_lean_syntax(
            parsed,
            policy=self.policy,
            role=self.request.role,
            allowed_local_imports=self.allowed_local_imports,
            allow_hammer_tactics=self.allow_hammer_tactics,
            prior_forbidden_inst_class=self._seen_forbidden_inst_class,
        )
        if self.policy == "term":
            findings += evaluate_parsed_lean_syntax(
                parsed,
                policy="untrusted",
                role=self.request.role,
                allowed_local_imports=self.allowed_local_imports,
                allow_hammer_tactics=False,
                prior_forbidden_inst_class=self._seen_forbidden_inst_class,
            )
            for cmd in parsed.commands:
                if self._seen_term_def:
                    if cmd.kind == "Lean.Parser.Command.end" and self._term_ns_depth > 0:
                        self._term_ns_depth -= 1
                    else:
                        findings = (
                            *findings,
                            (
                                "FORBIDDEN_TERM_EXTRA_CMD",
                                "term_extra_cmd",
                                cmd.line,
                                cmd.decl_kind or cmd.kind,
                            ),
                        )
                elif cmd.kind == "Lean.Parser.Command.namespace":
                    self._term_ns_depth += 1
                elif cmd.kind == "Lean.Parser.Command.end":
                    if self._term_ns_depth > 0:
                        self._term_ns_depth -= 1
                    else:
                        findings = (
                            *findings,
                            ("FORBIDDEN_TERM_EXTRA_CMD", "term_extra_cmd", cmd.line, cmd.kind),
                        )
                elif (
                    cmd.kind == "Lean.Parser.Command.declaration"
                    and cmd.decl_kind == "Lean.Parser.Command.definition"
                ):
                    self._seen_term_def = True
        if (
            self._seen_forbidden_inst_class
            and self._seen_local_inst
            and not any(rule == "FORBIDDEN_INSTANCE" for rule, _, _, _ in findings)
        ):
            findings = (
                *findings,
                ("FORBIDDEN_INSTANCE", "instance", parsed.commands[0].line, "local_instance"),
            )
        if isinstance(self.request, SourceSurveyRequest):
            if any(rule == "FORBIDDEN_SORRY" for rule, _, _, _ in findings):
                self.saw_sorry = True
            findings = tuple(hit for hit in findings if hit[0] != "FORBIDDEN_SORRY")
        elif isinstance(self.request, SignatureEquivRequest):
            findings = tuple(hit for hit in findings if hit[0] != "FORBIDDEN_SORRY")
        self.digests.append(hashlib.sha256(event.ast.encode()).hexdigest())
        self.refusal_pending = bool(findings)
        if not findings:
            self.index += 1
        return event, findings
