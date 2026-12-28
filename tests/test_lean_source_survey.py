"""Real native-driver regression tests for the read-only `source_survey` operation."""

from __future__ import annotations

import pytest

from erdos_verifier.lean_parser_models import ParsedCommand, ParsedLeanSyntax
from erdos_verifier.lean_parser_policy import evaluate_parsed_lean_syntax
from erdos_verifier.lean_survey_profile import (
    ALLOWED_SURVEY_OPTION_VALUES,
    is_allowed_survey_set_option_text,
    normalize_survey_option,
    validate_survey_options,
)


def test_survey_option_profile_closed_validation() -> None:
    assert normalize_survey_option("weak.linter.style.namespace=true") == (
        "linter.style.namespace=true"
    )
    assert validate_survey_options(
        ("autoImplicit=false", "weak.warn.sorry=false", "pp.unicode.fun=true")
    ) == ("autoImplicit=false", "warn.sorry=false", "pp.unicode.fun=true")
    assert is_allowed_survey_set_option_text("set_option autoImplicit true")
    assert is_allowed_survey_set_option_text("set_option weak.warn.sorry false")
    assert not is_allowed_survey_set_option_text("set_option debug.skipKernelTC true")
    assert not is_allowed_survey_set_option_text("set_option maxHeartbeats 0")
    assert not is_allowed_survey_set_option_text("set_option pp.proofs.withType true")
    assert not is_allowed_survey_set_option_text("set_option autoImplicit")
    for bad in (
        "autoImplicit",
        "debug.skipKernelTC=true",
        "maxHeartbeats=0",
        "Elab.async=true",
        "pp.proofs.withType=true",
        "warn.sorry=true",
        "autoImplicit=maybe",
    ):
        with pytest.raises(ValueError):
            normalize_survey_option(bad)
    assert "debug.skipKernelTC" not in ALLOWED_SURVEY_OPTION_VALUES
    assert "maxHeartbeats" not in ALLOWED_SURVEY_OPTION_VALUES


def test_source_survey_policy_allows_profile_set_option_and_refuses_others() -> None:
    allowed_cmd = ParsedCommand(
        kind="Lean.Parser.Command.set_option",
        decl_kind="",
        modifiers=(),
        attrs=(),
        tactics=(),
        all_kinds=(),
        idents=(),
        term_kinds=(),
        set_options=("set_option autoImplicit true",),
    )
    allowed_parsed = ParsedLeanSyntax(parse_errors=(), imports=(), commands=(allowed_cmd,))
    assert (
        evaluate_parsed_lean_syntax(allowed_parsed, policy="source_survey", role="statement") == ()
    )

    denied_cmd = ParsedCommand(
        kind="Lean.Parser.Command.set_option",
        decl_kind="",
        modifiers=(),
        attrs=(),
        tactics=(),
        all_kinds=(),
        idents=(),
        term_kinds=(),
        set_options=("set_option maxHeartbeats 0",),
    )
    denied_parsed = ParsedLeanSyntax(parse_errors=(), imports=(), commands=(denied_cmd,))
    findings = evaluate_parsed_lean_syntax(denied_parsed, policy="source_survey", role="statement")
    assert any(rule == "FORBIDDEN_SET_OPTION" for rule, _, _, _ in findings)
