"""Comment-aware Lean 4 static audit and strict `#print axioms` parser."""

from __future__ import annotations

import re

from erdos_verifier.lean_source_preflight import (
    LeanPreflightFinding,
    LeanSourcePreflight,
    preflight_lean_source,
)
from erdos_verifier.lean_syntax_filter import strip_lean_comments_and_strings
from erdos_verifier.models import AxiomCheckResult

ALLOWED_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})

__all__ = [
    "ALLOWED_AXIOMS",
    "LeanAuditError",
    "LeanPreflightFinding",
    "LeanSourcePreflight",
    "parse_axioms_output",
    "preflight_lean_source",
    "strip_lean_comments_and_strings",
]


class LeanAuditError(ValueError):
    """Raised when Lean verification inputs or outputs violate audit invariants."""


def parse_axioms_output(
    *,
    declaration: str,
    lean_stdout: str,
    allowed_axioms: frozenset[str] = ALLOWED_AXIOMS,
    sentinel: str | None = None,
) -> AxiomCheckResult:
    """Parse Lean `#print axioms <declaration>` output strictly and reject spoofing/ambiguity."""
    region = lean_stdout
    if sentinel is not None:
        sentinel_matches = list(re.finditer(rf"(?m)^{re.escape(sentinel)}$", lean_stdout))
        if len(sentinel_matches) != 1:
            raise LeanAuditError(
                f"Expected verifier sentinel {sentinel!r} exactly once, "
                f"found {len(sentinel_matches)}"
            )
        region = lean_stdout[sentinel_matches[0].end() :]

    no_axioms_re = re.compile(
        rf"(?m)^'{re.escape(declaration)}' does not depend on any axioms$"
    )
    depends_re = re.compile(
        rf"(?m)^'{re.escape(declaration)}' depends on axioms:\s*\[([^\]]*)\]$"
    )

    no_matches = list(no_axioms_re.finditer(region))
    dep_matches = list(depends_re.finditer(region))
    total_matches = len(no_matches) + len(dep_matches)

    if total_matches == 0:
        raise LeanAuditError(
            f"Missing '#print axioms {declaration}' output in Lean stdout"
        )
    if total_matches > 1:
        raise LeanAuditError(
            f"Ambiguous '#print axioms {declaration}' output: found {total_matches} lines "
            "(possible log spoofing)"
        )

    if no_matches:
        return AxiomCheckResult(
            declaration=declaration,
            axioms=(),
            disallowed_axioms=(),
            passed=True,
        )

    raw_items = [item.strip() for item in dep_matches[0].group(1).split(",") if item.strip()]
    axioms = tuple(raw_items)
    disallowed = tuple(ax for ax in axioms if ax not in allowed_axioms)
    return AxiomCheckResult(
        declaration=declaration,
        axioms=axioms,
        disallowed_axioms=disallowed,
        passed=len(disallowed) == 0,
    )
