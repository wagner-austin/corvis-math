"""Narrow exact-signature matcher for the 4 verified finite-family templates.

Shares `erdos_verifier.lean_audit.strip_lean_comments_and_strings` with `fc_source.py` and
inspects only the declared theorem header plus direct same-namespace `def`/`abbrev` bodies
(does not claim general Lean elaboration or transitive definition closure). Any change to
quantifiers, domains, bounds, variants, or referenced direct local definitions is refused.
"""

from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from erdos_verifier.lean_audit import strip_lean_comments_and_strings
from math_engine.catalog.models import PublicProblemProjection
from math_engine.encoders.models import VerifiedFormalSource

CanonicalFamilyId = Literal[
    "tihany_chromatic_split",
    "strong_chromatic_index",
    "dissociated_signed_span",
    "monotone_ap_permutation",
]

_NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
_END_RE = re.compile(r"^\s*end\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
_DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_.']*)(?=\s|:|\(|\[|\{|$)"
)
_BOUNDARY_RE = re.compile(r"^\s*(?:namespace\b|end\b|section\b|@\[)")

_CANONICAL_ERDOS_628_SIG = (
    "(V : Type*) [Fintype V] (G : SimpleGraph V) (k : \u2115) "
    "(hG_chrom : G.chromaticNumber = (k : \u2115∞)) "
    "(hG_clique : G.CliqueFree k) "
    "(a b : \u2115) (ha : a ≥ 2) (hb : b ≥ 2) (hab : a + b = k + 1) : "
    "∃ (s : Set V), "
    "(G.induce s).chromaticNumber ≥ (a : \u2115∞) ∧ "
    "(G.induce sᶜ).chromaticNumber ≥ (b : \u2115∞)"
)
_CANONICAL_ERDOS_149_SIG = (
    ": ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], "
    "(G.strongChromaticIndex : \u211d) ≤ 5 / 4 * (G.maxDegree : \u211d) ^ 2"
)
_CANONICAL_ERDOS_963_PARTS_II_SIG = ": ∀ n : \u2115, 1 ≤ n → Nat.log 2 n ≤ f n"
_CANONICAL_ERDOS_963_DEF_F = (
    "noncomputable def f (n : \u2115) : \u2115 := "
    "sSup {k : \u2115 | ∀ A : Finset \u211d, A.card = n → "
    "∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set \u211d)}"
)
_CANONICAL_ERDOS_963_POSITIVE_SIG = (
    ": ∀ A : Finset \u211d, (∀ a ∈ A, 0 < a) → "
    "∃ B ⊆ A, Nat.log 2 A.card ≤ B.card ∧ AddDissociated (B : Set \u211d)"
)
_CANONICAL_ERDOS_195_SIG = (
    ": erdos_195.answer = sSup {k : \u2115 | ∀ f : \u2115 ≃ \u2124, HasMonotoneAP f k}"
)
_CANONICAL_ERDOS_195_DEF_ANSWER = "def erdos_195.answer : \u2115 := sorry"


@dataclass(frozen=True)
class _ParsedDecl:
    kind: str
    namespace: tuple[str, ...]
    local_name: str
    qualified_name: str
    header_rest: str
    body_text: str


@dataclass(frozen=True)
class ExtractedFormalSignature:
    """Whitespace-normalized formal signature and exact referenced same-namespace local defs."""

    signature: str
    referenced_defs: tuple[str, ...]


def _normalize_ws(text: str) -> str:
    return " ".join(text.split())


def _parse_declarations(stripped: str) -> tuple[_ParsedDecl, ...]:
    lines = stripped.splitlines()
    ns_stack: list[str] = []
    starts: list[tuple[int, str, tuple[str, ...], str, int]] = []
    for idx, line in enumerate(lines):
        m_ns = _NAMESPACE_RE.match(line)
        if m_ns is not None:
            ns_stack.extend(m_ns.group(1).split("."))
            continue
        m_end = _END_RE.match(line)
        if m_end is not None:
            parts = m_end.group(1).split(".")
            if len(parts) <= len(ns_stack) and ns_stack[-len(parts) :] == parts:
                del ns_stack[-len(parts) :]
            continue
        m_decl = _DECL_RE.match(line)
        if m_decl is not None:
            starts.append((idx, m_decl.group(1), tuple(ns_stack), m_decl.group(2), m_decl.end()))

    parsed: list[_ParsedDecl] = []
    for pos, (start_idx, kind, ns, local_name, name_end) in enumerate(starts):
        next_start = starts[pos + 1][0] if pos + 1 < len(starts) else len(lines)
        end_idx = next_start
        for scan in range(start_idx + 1, next_start):
            if _BOUNDARY_RE.match(lines[scan]):
                end_idx = scan
                break
        qualified = ".".join((*ns, local_name)) if ns else local_name
        block_lines = lines[start_idx:end_idx]
        first_rest = block_lines[0][name_end:]
        header_rest = "\n".join((first_rest, *block_lines[1:]))
        parsed.append(
            _ParsedDecl(
                kind=kind,
                namespace=ns,
                local_name=local_name,
                qualified_name=qualified,
                header_rest=header_rest,
                body_text="\n".join(block_lines),
            )
        )
    return tuple(parsed)


def extract_declared_signature(source: str, declaration: str) -> ExtractedFormalSignature | None:
    """Extract normalized theorem signature and referenced local defs via canonical comment strip.

    Proof bodies past `:=` are excluded. Returns `None` when `declaration` is absent or ambiguous.
    """
    decls = _parse_declarations(strip_lean_comments_and_strings(source))
    matches = [
        decl
        for decl in decls
        if decl.kind in {"theorem", "lemma"}
        and (decl.qualified_name == declaration or decl.local_name == declaration)
    ]
    if len(matches) != 1:
        return None
    target = matches[0]
    sig = _normalize_ws(target.header_rest.split(":=", 1)[0])
    referenced_defs: list[str] = []
    for decl in decls:
        if decl.kind not in {"def", "abbrev"} or decl.namespace != target.namespace:
            continue
        if re.search(rf"(?<![A-Za-z0-9_'.]){re.escape(decl.local_name)}(?![A-Za-z0-9_'.])", sig):
            referenced_defs.append(_normalize_ws(decl.body_text))
    return ExtractedFormalSignature(signature=sig, referenced_defs=tuple(referenced_defs))


def match_canonical_family(extracted: ExtractedFormalSignature) -> CanonicalFamilyId | None:
    """Return the exact verified finite-family ID matching `extracted`, or `None`."""
    if extracted.signature == _CANONICAL_ERDOS_628_SIG and not extracted.referenced_defs:
        return "tihany_chromatic_split"
    if extracted.signature == _CANONICAL_ERDOS_149_SIG and not extracted.referenced_defs:
        return "strong_chromatic_index"
    if (
        extracted.signature == _CANONICAL_ERDOS_963_PARTS_II_SIG
        and extracted.referenced_defs == (_CANONICAL_ERDOS_963_DEF_F,)
    ) or (
        extracted.signature == _CANONICAL_ERDOS_963_POSITIVE_SIG and not extracted.referenced_defs
    ):
        return "dissociated_signed_span"
    if (
        extracted.signature == _CANONICAL_ERDOS_195_SIG
        and extracted.referenced_defs == (_CANONICAL_ERDOS_195_DEF_ANSWER,)
    ):
        return "monotone_ap_permutation"
    return None


def verify_and_extract_formal_signature(
    problem: PublicProblemProjection,
    verified: VerifiedFormalSource,
) -> tuple[ExtractedFormalSignature | None, str | None]:
    """Re-verify provenance and on-disk SHA-256 before extracting exact theorem signature.

    Returns `(extracted, None)` on integrity pass, or `(None, error_reason)` on fail-closed
    integrity violation (never trusts cached hashes or symlinks).
    """
    if verified.problem_key != problem.problem_key:
        return (
            None,
            f"VerifiedFormalSource problem_key mismatch: "
            f"source={verified.problem_key!r} record={problem.problem_key!r}",
        )
    if verified.source_raw_body_sha256 != problem.raw_body_sha256:
        return (
            None,
            "VerifiedFormalSource source_raw_body_sha256 mismatch against pinned catalog: "
            f"source={verified.source_raw_body_sha256[:16]} "
            f"record={problem.raw_body_sha256[:16]}",
        )
    if (
        problem.lean_declaration is not None
        and verified.source_declaration != problem.lean_declaration
    ):
        return (
            None,
            "VerifiedFormalSource source_declaration mismatch against pinned catalog: "
            f"source={verified.source_declaration!r} record={problem.lean_declaration!r}",
        )
    source_path = Path(verified.source_file_path)
    if source_path.is_symlink() or not source_path.is_file():
        return None, f"VerifiedFormalSource file missing or symlinked: {verified.source_file_path}"
    raw_bytes = source_path.read_bytes()
    actual_sha = hashlib.sha256(raw_bytes).hexdigest()
    if actual_sha != verified.source_file_sha256:
        return (
            None,
            f"VerifiedFormalSource file SHA-256 mismatch on disk: "
            f"expected={verified.source_file_sha256[:16]} actual={actual_sha[:16]}",
        )
    extracted = extract_declared_signature(raw_bytes.decode("utf-8"), verified.source_declaration)
    if extracted is None:
        return (
            None,
            f"Declared theorem {verified.source_declaration!r} not found in verified "
            f"Lean source (file_sha256={verified.source_file_sha256[:16]})",
        )
    return extracted, None
