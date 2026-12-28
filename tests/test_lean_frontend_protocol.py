"""Protocol binding failures cannot authorize a different native command."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest
from pydantic import ValidationError

from erdos_verifier.lean_frontend import _validate_timeout, compile_lean_source
from erdos_verifier.lean_frontend_models import (
    FrontendOptions,
    FrontendRequest,
    append_wall_clock_timeout_bytes,
    format_budget_limit_detail,
    format_wall_clock_timeout,
    parse_wall_clock_timeout_seconds,
)
from erdos_verifier.lean_frontend_session import ApprovalSession
from erdos_verifier.lean_syntax_payload import WireSyntax


def _request() -> FrontendRequest:
    source = "theorem target : True := by trivial\n"
    return FrontendRequest(request_id="0" * 32, module="Protocol", source=source,
        source_sha256=hashlib.sha256(source.encode()).hexdigest(), role="proof",
        output="/tmp/Protocol.olean", local_imports=())


def _event(request: FrontendRequest) -> dict[str, object]:
    return {"request_id": request.request_id, "module": request.module,
        "source_sha256": request.source_sha256, "role": request.role, "index": 0,
        "phase": "header", "ast": "header-tree",
        "options": {"max_heartbeats": 400000, "async_elaboration": False, "trust_level": 0},
        "command_heartbeats": [], "out_of_budget": False, "diagnostics": [],
        "syntax": {"parse_errors": [], "imports": [], "header_kinds": [],
            "commands": [], "locked_syntax": []}}


@pytest.mark.parametrize("field,value", [
    ("request_id", "1" * 32), ("module", "Another"), ("source_sha256", "2" * 64),
    ("role", "statement"), ("index", 1), ("phase", "command"),
])
def test_event_binding_refuses_wrong_request_or_index(field: str, value: object) -> None:
    request = _request()
    session = ApprovalSession(request, policy="untrusted", allowed_local_imports=frozenset(),
                              allow_hammer_tactics=False)
    event = _event(request)
    event[field] = value
    with pytest.raises(ValueError):
        session.accept(json.dumps(event))


def test_replayed_header_cannot_approve_the_next_command() -> None:
    request = _request()
    session = ApprovalSession(request, policy="untrusted", allowed_local_imports=frozenset(),
                              allow_hammer_tactics=False)
    raw = json.dumps(_event(request))
    _, findings = session.accept(raw)
    assert not findings
    with pytest.raises(ValueError, match="another request or command"):
        session.accept(raw)


def test_missing_payload_arrays_are_never_defaulted_to_empty() -> None:
    with pytest.raises(ValidationError):
        WireSyntax.model_validate_json('{"parse_errors": [], "imports": []}')


@pytest.mark.parametrize("options", [
    '{"max_heartbeats": 400000, "async_elaboration": true, "trust_level": 0}',
    '{"max_heartbeats": 400000, "async_elaboration": 0, "trust_level": 0}',
    '{"max_heartbeats": 400000, "async_elaboration": false, "trust_level": false}',
    '{"max_heartbeats": 400000, "async_elaboration": false, "trust_level": 1}',
    '{"max_heartbeats": 0, "async_elaboration": false, "trust_level": 0}',
])
def test_native_option_record_cannot_claim_disabled_protection(options: str) -> None:
    with pytest.raises(ValidationError):
        FrontendOptions.model_validate_json(options)


def test_hash_binding_and_caller_budget_override_are_refused() -> None:
    request = _request()
    with pytest.raises(ValidationError, match="hash mismatch"):
        FrontendRequest.model_validate_json(
            request.model_dump_json().replace(request.source_sha256, "f" * 64),
        )
    with pytest.raises(ValidationError, match="Extra inputs"):
        FrontendRequest.model_validate_json(request.model_dump_json()[:-1] + ',"max_heartbeats":0}')


def test_budget_stop_is_not_a_wrong_proof() -> None:
    request = _request()
    session = ApprovalSession(request, policy="untrusted", allowed_local_imports=frozenset(),
                              allow_hammer_tactics=False)
    session.accept(json.dumps(_event(request)))
    failed = _event(request)
    failed.update(index=1, phase="error", ast="", out_of_budget=True,
        syntax={"parse_errors": ["heartbeat budget exhausted"], "imports": [],
                "header_kinds": [], "commands": [], "locked_syntax": []})
    event, findings = session.accept(json.dumps(failed))
    assert session.finished and event.out_of_budget and not findings
    with pytest.raises(ValueError, match="after completion"):
        session.accept(json.dumps(failed))


@pytest.mark.parametrize("seconds", [0.0, -1.0, float("inf"), float("nan")])
def test_caller_cannot_pass_nonpositive_or_nonfinite_timeout(
    tmp_path: Path, seconds: float
) -> None:
    with pytest.raises(ValueError, match="positive finite number of seconds or None"):
        compile_lean_source("", module="Cap", role="proof", policy="untrusted",
            output=tmp_path / "Cap.olean", timeout_seconds=seconds)


def test_timeout_accepts_large_budget_and_none_and_budget_helpers() -> None:
    _validate_timeout(None)
    _validate_timeout(300.0)
    assert format_wall_clock_timeout(45.5) == "wall_clock budget expired after 45.500s"
    assert format_wall_clock_timeout(-1.0) == "wall_clock budget expired after 0.000s"
    assert append_wall_clock_timeout_bytes(b"", 12.5) == b"wall_clock budget expired after 12.500s"
    assert (
        append_wall_clock_timeout_bytes(b"err", 12.5)
        == b"err\nwall_clock budget expired after 12.500s"
    )
    assert parse_wall_clock_timeout_seconds("wall_clock budget expired after 300.000s") == 300.0
    assert parse_wall_clock_timeout_seconds("no budget marker") is None
    assert format_budget_limit_detail(kind="wall_clock", seconds=12.5, heartbeats=None) == (
        "wall_clock (12.500s)"
    )
    assert format_budget_limit_detail(kind="wall_clock", seconds=None, heartbeats=None) == (
        "wall_clock"
    )
    assert format_budget_limit_detail(kind="heartbeats", seconds=None, heartbeats=400000) == (
        "heartbeats (400000)"
    )
    assert format_budget_limit_detail(kind="heartbeats", seconds=None, heartbeats=None) == (
        "heartbeats"
    )
    assert format_budget_limit_detail(kind=None, seconds=None, heartbeats=None) is None


def test_stored_shared_lean_report_serializes_byte_for_byte_identically() -> None:
    from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport

    receipt_path = (
        Path(__file__).resolve().parent.parent
        / "receipts"
        / "path_decomp_e5"
        / "erdos_583_connectivity_free_k3k3"
        / "lean_disproof_report.json"
    )
    raw_bytes = receipt_path.read_bytes()
    parsed = SharedLeanVerificationReport.model_validate_json(raw_bytes)
    assert parsed.budget_limit_kind is None
    assert (parsed.model_dump_json(indent=2) + "\n").encode("utf-8") == raw_bytes


def test_frontend_models_and_wire_payload_validators() -> None:
    from erdos_verifier.lean_frontend_models import (
        FrontendResult,
        SignatureEquivRequest,
        SignatureEquivSpec,
        SourceSurveyRequest,
        signature_equiv_payload_sha256,
    )
    from erdos_verifier.lean_syntax_payload import (
        WireAttribute,
        WireCommand,
        WireConfigFlag,
        WireTactic,
    )

    spec = SignatureEquivSpec(
        header="import Init\n",
        context_commands=("def x : Nat := 1",),
        decl_prefixes=(),
        signature=": True",
        canonical_name="canonicalProp",
        universe_params=("_fc_u_1",),
    )
    digest = signature_equiv_payload_sha256(
        header=spec.header,
        context_commands=spec.context_commands,
        decl_prefixes=spec.decl_prefixes,
        signature=spec.signature,
        canonical_name=spec.canonical_name,
        universe_params=spec.universe_params,
    )
    sig_req = SignatureEquivRequest(
        request_id="0" * 32,
        module="SigCheck",
        header=spec.header,
        context_commands=spec.context_commands,
        decl_prefixes=spec.decl_prefixes,
        signature=spec.signature,
        canonical_name=spec.canonical_name,
        universe_params=spec.universe_params,
        source_sha256=digest,
        local_imports=(),
    )
    assert sig_req.source_sha256 == digest
    with pytest.raises(ValidationError, match="Invalid universe parameter"):
        SignatureEquivSpec(
            header="", signature=": True", canonical_name="Target", universe_params=("1bad",)
        )
    with pytest.raises(ValidationError, match="Invalid universe parameter"):
        SignatureEquivSpec(
            header="", signature=": True", canonical_name="Target", universe_params=("bad-u",)
        )
    with pytest.raises(ValidationError, match="hash mismatch"):
        SignatureEquivRequest(
            request_id="0" * 32,
            module="SigCheck",
            header=spec.header,
            context_commands=spec.context_commands,
            decl_prefixes=spec.decl_prefixes,
            signature=spec.signature,
            canonical_name=spec.canonical_name,
            universe_params=spec.universe_params,
            source_sha256="f" * 64,
            local_imports=(),
        )

    src = "theorem t : True := trivial\n"
    src_sha = hashlib.sha256(src.encode()).hexdigest()
    survey_req = SourceSurveyRequest(
        request_id="0" * 32,
        module="Survey",
        source=src,
        source_sha256=src_sha,
        local_imports=(),
        survey_options=("autoImplicit=false",),
    )
    assert survey_req.source_sha256 == src_sha
    with pytest.raises(ValidationError, match="hash mismatch"):
        SourceSurveyRequest(
            request_id="0" * 32,
            module="Survey",
            source=src,
            source_sha256="f" * 64,
            local_imports=(),
        )
    with pytest.raises(ValidationError, match="canonically normalized"):
        SourceSurveyRequest(
            request_id="0" * 32,
            module="Survey",
            source=src,
            source_sha256=src_sha,
            local_imports=(),
            survey_options=("weak.autoImplicit=false",),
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
    assert ok_res.success is True

    wire = WireSyntax(
        parse_errors=(),
        imports=("Init",),
        header_kinds=("Lean.Parser.Module.import",),
        commands=(
            WireCommand(
                kind="Lean.Parser.Command.declaration",
                decl_kind="Lean.Parser.Command.theorem",
                modifiers=(),
                attrs=(WireAttribute(kind="Lean.Parser.Attr.simple", name="simp", text="simp"),),
                tactics=(
                    WireTactic(
                        kind="Lean.Parser.Tactic.simp",
                        name="simp",
                        subkinds=(),
                        text="simp",
                        has_do=False,
                        config_flags=(WireConfigFlag(key="maxSteps", val="num"),),
                    ),
                ),
                all_kinds=(),
                idents=(),
                term_kinds=(),
                mixfix_kinds=(),
                forbidden_scopes=(),
                text="theorem t : True := by simp",
                line=1,
                set_options=(),
                decl_names=("t",),
                local_binders=(),
                has_open_in_config=False,
            ),
        ),
        locked_syntax=(),
    )
    parsed = wire.parsed()
    assert parsed.commands[0].tactics[0].config_flags[0].key == "maxSteps"


def test_budget_limit_formatting_and_parsing_helpers() -> None:
    """Budget-limit helpers cover every branch for wall_clock, heartbeats, and None."""
    from erdos_verifier.lean_frontend_models import (
        append_wall_clock_timeout_bytes,
        format_budget_limit_detail,
        format_wall_clock_timeout,
        parse_wall_clock_timeout_seconds,
    )

    msg = format_wall_clock_timeout(12.5)
    assert msg == "wall_clock budget expired after 12.500s"
    assert format_wall_clock_timeout(-1.0) == "wall_clock budget expired after 0.000s"
    assert append_wall_clock_timeout_bytes(b"", 3.0) == b"wall_clock budget expired after 3.000s"
    assert append_wall_clock_timeout_bytes(b"child err", 3.0) == (
        b"child err\nwall_clock budget expired after 3.000s"
    )
    assert parse_wall_clock_timeout_seconds(msg) == pytest.approx(12.5)
    assert (
        parse_wall_clock_timeout_seconds(
            "wall_clock budget expired after 999.000s\nwall_clock budget expired after 1.000s"
        )
        == pytest.approx(1.0)
    )
    assert parse_wall_clock_timeout_seconds("unrelated stderr") is None
    assert (
        format_budget_limit_detail(kind="wall_clock", seconds=12.5, heartbeats=None)
        == "wall_clock (12.500s)"
    )
    assert (
        format_budget_limit_detail(kind="wall_clock", seconds=None, heartbeats=None)
        == "wall_clock"
    )
    assert (
        format_budget_limit_detail(kind="heartbeats", seconds=None, heartbeats=400000)
        == "heartbeats (400000)"
    )
    assert (
        format_budget_limit_detail(kind="heartbeats", seconds=None, heartbeats=None)
        == "heartbeats"
    )
    assert format_budget_limit_detail(kind=None, seconds=None, heartbeats=None) is None
