"""Source-only format checks; executable syntax decisions belong to the native frontend."""

from __future__ import annotations

import re
from typing import Final

from erdos_verifier.lean_config_allowlist import FORBIDDEN_UNTRUSTED_IMPORT_PREFIXES
from erdos_verifier.lean_source_preflight import LeanSourcePreflight, preflight_lean_source
from erdos_verifier.lean_syntax_filter import (
    scan_invisible_and_control_chars,
    strip_lean_comments_and_strings,
)

ALLOWED_MODEL_IMPORT_ROOTS: Final[frozenset[str]] = frozenset(
    {"Mathlib", "Init", "Std", "Batteries", "Aesop"}
)
_LEAN_MODULE_RE: Final[re.Pattern[str]] = re.compile(
    r"^[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*$"
)
_IMPORT_LINE_RE: Final[re.Pattern[str]] = re.compile(
    r"(?m)^\s*(?:public\s+)?import\s+([^\r\n]+)$"
)
_NEWLINE_CHARS: Final[frozenset[str]] = frozenset({"\n", "\r", "\u2028", "\u2029"})


class LeanSourceSafetyError(ValueError):
    """Raised fail-closed when untrusted Lean text violates syntax, import, or command safety."""


def find_forbidden_lean_construct(source: str) -> str | None:
    """Report source hygiene only; None is undecided and never execution approval."""
    result = preflight_lean_source("Candidate.lean", source)
    return result.findings[0].rule if result.findings else None


def validate_allowed_lean_import(
    module_name: str,
    *,
    allow_statement: bool = False,
    allowed_lemma_modules: frozenset[str] = frozenset(),
) -> str:
    """Validate one Lean module name against strict module regex and namespace allow-list."""
    if any(ch in _NEWLINE_CHARS for ch in module_name):
        raise LeanSourceSafetyError(f"Lean import cannot contain newlines: {module_name!r}")
    cleaned = module_name.strip()
    if not cleaned or _LEAN_MODULE_RE.fullmatch(cleaned) is None:
        raise LeanSourceSafetyError(f"Invalid Lean module import name: {module_name!r}")
    if allow_statement and cleaned == "Statement":
        return cleaned
    if cleaned in allowed_lemma_modules:
        return cleaned
    parts = cleaned.split(".")
    root = parts[0]
    if root not in ALLOWED_MODEL_IMPORT_ROOTS:
        raise LeanSourceSafetyError(
            f"Lean import root {root!r} not in allow-list {sorted(ALLOWED_MODEL_IMPORT_ROOTS)}"
        )
    if len(parts) >= 2 and (parts[0], parts[1]) in FORBIDDEN_UNTRUSTED_IMPORT_PREFIXES:
        raise LeanSourceSafetyError(f"Lean import {cleaned!r} is in a forbidden namespace prefix")
    return cleaned


def validate_single_line_statement_prop(statement_prop: str) -> str:
    """Validate the single-line transport format; native compilation audits its actual AST."""
    if scan_invisible_and_control_chars(statement_prop):
        raise LeanSourceSafetyError("statement_prop contains invisible or control characters")
    if any(ch in _NEWLINE_CHARS for ch in statement_prop):
        raise LeanSourceSafetyError("statement_prop must be a single line without newlines")
    cleaned = statement_prop.strip()
    if not cleaned:
        raise LeanSourceSafetyError("statement_prop cannot be empty")
    if "--" in cleaned or "/-" in cleaned:
        raise LeanSourceSafetyError("statement_prop cannot contain comments")
    return cleaned


def validate_untrusted_assembly_source(
    assembly_source: str,
    *,
    allowed_lemma_modules: frozenset[str],
) -> LeanSourcePreflight:
    """Check transport/import shape and return undecided pending actual native compilation."""
    if scan_invisible_and_control_chars(assembly_source):
        raise LeanSourceSafetyError("assembly_source contains invisible or control characters")
    stripped = strip_lean_comments_and_strings(assembly_source)
    for match in _IMPORT_LINE_RE.finditer(stripped):
        validate_allowed_lean_import(
            match.group(1).strip(),
            allow_statement=True,
            allowed_lemma_modules=allowed_lemma_modules,
        )

    return preflight_lean_source("Assembly.lean", assembly_source)
