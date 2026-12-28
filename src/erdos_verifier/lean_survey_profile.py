"""Closed option profile allowlist for read-only public source surveys."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from typing import Final

# Exact closed (option_name, allowed_values) table derived from the pinned upstream
# PutnamBench, miniF2F, CombiBench, and FormalConjectures Lake profiles.
ALLOWED_SURVEY_OPTION_VALUES: Final[Mapping[str, frozenset[str]]] = {
    "autoImplicit": frozenset({"true", "false"}),
    "relaxedAutoImplicit": frozenset({"true", "false"}),
    "pp.unicode.fun": frozenset({"true"}),
    "pp.proofs.withType": frozenset({"false"}),
    "warn.sorry": frozenset({"false"}),
    "linter.privateModule": frozenset({"true", "false"}),
    "linter.unusedVariables": frozenset({"true", "false"}),
    "linter.style.formal_proof_palomar": frozenset({"true", "false"}),
    "linter.style.copyright.formalConjectures": frozenset({"true", "false"}),
    "linter.style.namespace": frozenset({"true", "false"}),
    "linter.style.stubs": frozenset({"true", "false"}),
    "linter.style.openClassical": frozenset({"true", "false"}),
    "linter.style.ams_attribute": frozenset({"true", "false"}),
    "linter.style.category_attribute": frozenset({"true", "false"}),
    "linter.style.conditional_formal_proof": frozenset({"true", "false"}),
    "linter.style.moduleDocstring": frozenset({"true", "false"}),
    "linter.style.latex_docstring": frozenset({"true", "false"}),
    "linter.style.imports": frozenset({"true", "false"}),
}


def normalize_survey_option(raw: str) -> str:
    """Validate and normalize one `key=val` survey option against the closed profile table."""
    stripped = raw.strip()
    if "=" not in stripped:
        raise ValueError(f"Malformed survey option (expected key=value): {raw!r}")
    key, value = stripped.split("=", 1)
    key = key.strip().removeprefix("weak.")
    value = value.strip()
    allowed = ALLOWED_SURVEY_OPTION_VALUES.get(key)
    if allowed is None or value not in allowed:
        raise ValueError(f"Survey option outside closed profile allowlist: {raw!r}")
    return f"{key}={value}"


def validate_survey_options(options: Sequence[str]) -> tuple[str, ...]:
    """Validate every option in a survey profile, failing closed on any unlisted name or value."""
    return tuple(normalize_survey_option(opt) for opt in options)


def is_allowed_survey_set_option_text(opt_text: str) -> bool:
    """Return True iff `set_option <key> <val>` matches the closed survey profile table."""
    parts = opt_text.strip().split()
    if len(parts) != 3 or parts[0] != "set_option":
        return False
    key = parts[1].removeprefix("weak.")
    allowed = ALLOWED_SURVEY_OPTION_VALUES.get(key)
    return allowed is not None and parts[2] in allowed
