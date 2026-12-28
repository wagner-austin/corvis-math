"""Stdlib-only Lean 4 source text preflight (zero Pydantic dependency)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from erdos_verifier.lean_syntax_filter import scan_invisible_and_control_chars

__all__ = [
    "LeanPreflightFinding",
    "LeanSourcePreflight",
    "preflight_lean_source",
]


@dataclass(frozen=True)
class LeanPreflightFinding:
    """Single source-text hygiene violation detected without loading Pydantic models."""

    file_path: str
    line: int
    rule: str
    token: str
    excerpt: str


@dataclass(frozen=True)
class LeanSourcePreflight:
    """Source-only inspection cannot approve syntax without the native environment."""

    status: Literal["refused", "undecided"]
    findings: tuple[LeanPreflightFinding, ...]


def preflight_lean_source(file_path: str, source: str) -> LeanSourcePreflight:
    """Inspect text hygiene; every undecided source still requires native command approval."""
    raw_lines = source.split("\n")
    matches = scan_invisible_and_control_chars(source)
    findings: list[LeanPreflightFinding] = []
    for rule_id, _short_name, line_no, token in matches:
        excerpt = raw_lines[line_no - 1].strip() or token
        findings.append(
            LeanPreflightFinding(
                file_path=file_path,
                line=line_no,
                rule=rule_id,
                token=token,
                excerpt=excerpt,
            )
        )
    return LeanSourcePreflight("refused" if findings else "undecided", tuple(findings))
