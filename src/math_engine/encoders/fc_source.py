"""Deterministic fail-closed extraction of upstream propositions and equivalence checks."""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Literal, Self

from pydantic import BaseModel, ConfigDict, Field, model_validator

from erdos_verifier.lean_audit import preflight_lean_source, strip_lean_comments_and_strings
from erdos_verifier.lean_frontend_models import SignatureEquivSpec
from math_engine.encoders.fc_import_rules import (
    TARGETED_IMPORT_RULES as _TARGETED_IMPORT_RULES,
)
from math_engine.encoders.fc_prefix_audit import (
    COMMAND_TOKEN_RE,
    audit_prefix_context_and_active_opens,
    contains_answer_placeholder,
    has_command_hash,
    references_any_decl,
    statement_scope,
)

# Every extraction refusal message starts with this prefix, so a caller holding only the message
# (the lock builder returns one string) can tell a refused construct from a failed Lean check.
EXTRACTOR_REFUSAL_PREFIX = "Rejected"
UNRESOLVED_VALUE_PREFIX = f"{EXTRACTOR_REFUSAL_PREFIX} (unresolved_value):"

_TYPE_STAR_RE = re.compile(r"\bType\*(?![A-Za-z0-9_'])")
_QUESTION_VALUE_RE = re.compile(r"\bquestion\s+value\b")


@dataclass(frozen=True)
class ExtractedStatementParts:
    """Deterministic result of fail-closed FormalConjectures statement extraction."""

    statement_source: str | None
    verbatim_sig: str
    lexical_lines: tuple[str, ...]
    orig_lexical_lines: tuple[str, ...]
    upstream_imports: tuple[str, ...]
    has_module: bool
    universe_params: tuple[str, ...]
    message: str
    refusal_kind: Literal["unresolved_value"] | None = None


def _reject_parts(
    message: str,
    *,
    refusal_kind: Literal["unresolved_value"] | None = None,
) -> ExtractedStatementParts:
    return ExtractedStatementParts(
        statement_source=None,
        verbatim_sig="",
        lexical_lines=(),
        orig_lexical_lines=(),
        upstream_imports=(),
        has_module=False,
        universe_params=(),
        message=message,
        refusal_kind=refusal_kind,
    )


def _split_binders_and_type(signature: str) -> tuple[str, str] | None:
    """Split a Lean theorem signature into `(binders, prop_type)` at the top-level `:`."""
    depth_paren = 0
    depth_brack = 0
    depth_brace = 0
    i = 0
    n = len(signature)
    while i < n:
        ch = signature[i]
        if ch == "(":
            depth_paren += 1
        elif ch == ")" and depth_paren > 0:
            depth_paren -= 1
        elif ch == "[":
            depth_brack += 1
        elif ch == "]" and depth_brack > 0:
            depth_brack -= 1
        elif ch == "{":
            depth_brace += 1
        elif ch == "}" and depth_brace > 0:
            depth_brace -= 1
        elif (
            ch == ":"
            and depth_paren == 0
            and depth_brack == 0
            and depth_brace == 0
            and (i + 1 >= n or signature[i + 1] != "=")
        ):
            binders = signature[:i].strip()
            prop_type = signature[i + 1 :].strip()
            if prop_type:
                return binders, prop_type
            return None
        i += 1
    return None


def _lift_type_star_universes(
    raw_sig: str, clean_sig: str,
) -> tuple[str, str, tuple[str, ...]]:
    """Replace each `Type*` in `(raw_sig, clean_sig)` with fresh `_fc_u_k` universe params."""
    matches = list(_TYPE_STAR_RE.finditer(clean_sig))
    if not matches:
        return raw_sig, clean_sig, ()
    params = tuple(f"_fc_u_{idx}" for idx in range(1, len(matches) + 1))
    raw_parts: list[str] = []
    clean_parts: list[str] = []
    cursor = 0
    for match, param in zip(matches, params, strict=True):
        raw_parts.append(raw_sig[cursor : match.start()])
        clean_parts.append(clean_sig[cursor : match.start()])
        replacement = f"Type {param}"
        raw_parts.append(replacement)
        clean_parts.append(replacement)
        cursor = match.end()
    raw_parts.append(raw_sig[cursor:])
    clean_parts.append(clean_sig[cursor:])
    return "".join(raw_parts), "".join(clean_parts), params


def extract_statement_parts(
    *,
    lean_text: str,
    declaration: str,
    canonical_prop_name: str = "canonicalProp",
    require_research_open: bool = True,
) -> ExtractedStatementParts:
    """Return deterministic statement parts or a fail-closed refusal."""
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", canonical_prop_name) is None:
        return _reject_parts("Rejected: canonical name must be a simple identifier")

    escaped_newlines: list[int] = []
    cleaned = strip_lean_comments_and_strings(lean_text, escaped_newlines=escaped_newlines)
    if len(cleaned) != len(lean_text) or escaped_newlines:
        return _reject_parts(
            "Rejected (unsupported_string_mask): escaped newline or non-positional lexical masking"
        )
    if require_research_open:
        decl_pat = re.compile(
            rf"@\[(?P<attrs>[^\[\]]*research\s+open[^\[\]]*)\]\s*"
            rf"(?:private\s+|protected\s+)?(?:theorem|lemma)\s+"
            rf"{re.escape(declaration)}(?=[\s:({{\[])(?P<sig>[\s\S]*?):=\s*by\b",
        )
    else:
        decl_pat = re.compile(
            rf"(?:private\s+|protected\s+)?(?:theorem|lemma)\s+"
            rf"{re.escape(declaration)}(?=[\s:({{\[])(?P<sig>[\s\S]*?):=\s*by\b",
        )
    m = decl_pat.search(cleaned)
    if m is None:
        return _reject_parts(
            f"Rejected: declaration {declaration!r} with @[category research open] not found"
            if require_research_open
            else f"Rejected: declaration {declaration!r} not found"
        )

    if require_research_open and _QUESTION_VALUE_RE.search(m.group("attrs")) is not None:
        return _reject_parts(
            f"{UNRESOLVED_VALUE_PREFIX} declaration {declaration!r} is tagged @[question value]",
            refusal_kind="unresolved_value",
        )

    reserved = r"\b(?:FCExtracted|_fcTypeOf|_fc_orig_decl|_fc_orig_equiv_check|_fc_u_\d+)\b"
    if re.search(reserved, cleaned[: m.end()]):
        return _reject_parts("Rejected: reserved extraction identifier")
    prefix_audit = audit_prefix_context_and_active_opens(
        cleaned[: m.start()], lean_text[: m.start()]
    )
    if prefix_audit.unresolved_value:
        return _reject_parts(
            f"{UNRESOLVED_VALUE_PREFIX} declaration {declaration!r} uses `answer(...)` placeholder",
            refusal_kind="unresolved_value",
        )
    if prefix_audit.active_opens is None:
        return _reject_parts(prefix_audit.message)

    raw_sig = lean_text[m.start("sig") : m.end("sig")]
    clean_sig = cleaned[m.start("sig") : m.end("sig")]
    verbatim_sig = raw_sig.strip()
    compact_sig = clean_sig.strip()

    checked_texts = (*prefix_audit.kept_def_clean, compact_sig)
    if contains_answer_placeholder(compact_sig):
        return _reject_parts(
            f"{UNRESOLVED_VALUE_PREFIX} declaration {declaration!r} uses `answer(...)` placeholder",
            refusal_kind="unresolved_value",
        )
    used_answer = references_any_decl(checked_texts, prefix_audit.unresolved_answer_decls)
    if used_answer is not None:
        return _reject_parts(
            f"{UNRESOLVED_VALUE_PREFIX} declaration {declaration!r} depends on unresolved "
            f"placeholder {used_answer!r}",
            refusal_kind="unresolved_value",
        )
    used_stripped = references_any_decl(checked_texts, prefix_audit.stripped_decls)
    if used_stripped is not None:
        return _reject_parts(
            f"Rejected: target or local definition depends on stripped declaration "
            f"{used_stripped!r}"
        )

    lifted_raw_sig, lifted_clean_sig, univ_params = _lift_type_star_universes(raw_sig, clean_sig)
    split = _split_binders_and_type(lifted_clean_sig.strip())
    if split is None:
        return _reject_parts(f"Rejected: no top-level type colon in {declaration!r}")
    clean_binders, clean_prop_type = split
    if "sorry" in clean_binders.lower() or "sorry" in clean_prop_type.lower():
        return _reject_parts(
            f"Rejected: `sorry` found inside statement signature for {declaration!r}"
        )

    if (
        COMMAND_TOKEN_RE.search(compact_sig)
        or has_command_hash(compact_sig)
        or any(token in compact_sig for token in ("`", "«", "»"))
    ):
        return _reject_parts("Rejected: statement signature outside term grammar")
    # Use the comment/string-preserving lifted signature so elaboration stays faithful.
    raw_split = _split_binders_and_type(lifted_raw_sig.strip())
    if raw_split is None:
        return _reject_parts("Rejected: ambiguous commented signature")
    binders, prop_type = raw_split
    imports: list[str] = list(prefix_audit.open_imports)
    for pattern, mod_name in _TARGETED_IMPORT_RULES:
        if re.search(pattern, compact_sig) is not None and mod_name not in imports:
            imports.append(mod_name)

    lines: list[str] = []
    if prefix_audit.has_module:
        lines.append("module")
    import_kw = "public import" if prefix_audit.has_module else "import"
    lines.extend(prefix_audit.upstream_imports or tuple(f"{import_kw} {mod}" for mod in imports))
    if lines:
        lines.append("")
    # A separate namespace lets the original check independently re-elaborate definitions.
    # Keep lexical order, including closed scopes and declaration-scoped opens.
    lines.append("namespace FCExtracted")
    lines.extend(prefix_audit.lexical_lines)

    u_suffix = f".{{{', '.join(univ_params)}}}" if univ_params else ""
    def_head = "@[expose] public def" if prefix_audit.has_module else "def"
    # Existing repair tactics unfold the public root target once. Its scoped body must
    # remain reducible so arithmetic tactics see the proposition behind that root alias.
    inner_head = "@[expose] public abbrev" if prefix_audit.has_module else "abbrev"
    if binders:
        lines.append(
            f"{inner_head} {canonical_prop_name}{u_suffix} : Prop := ∀ {binders}, ({prop_type})"
        )
    else:
        lines.append(f"{inner_head} {canonical_prop_name}{u_suffix} : Prop := {prop_type}")
    namespace, closes = statement_scope(prefix_audit.lexical_lines)
    lines.extend(closes)
    lines.append("end FCExtracted")
    lines.append(
        f"{def_head} {canonical_prop_name}{u_suffix} : Prop := "
        f"FCExtracted.{namespace}{canonical_prop_name}{u_suffix}"
    )
    source = "\n".join(lines) + "\n"
    findings = preflight_lean_source("Statement.lean", source).findings
    if findings:
        return _reject_parts(f"Rejected by static audit of extracted statement: {findings[0].rule}")
    return ExtractedStatementParts(
        statement_source=source,
        verbatim_sig=verbatim_sig,
        lexical_lines=prefix_audit.lexical_lines,
        orig_lexical_lines=prefix_audit.orig_lexical_lines,
        upstream_imports=prefix_audit.upstream_imports,
        has_module=prefix_audit.has_module,
        universe_params=univ_params,
        message="ok",
    )


_TRAILING_IN_RE = re.compile(r"\s+in(?=\s*(?:--.*)?$)")


class StructuredEquivSpec(BaseModel):
    """Typed, non-text equivalence specification retained as `OrigEquivSpec.json`."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    kind: Literal["signature_equiv", "original_constant"]
    signature_spec: SignatureEquivSpec | None = None
    upstream_module: str | None = None
    declaration: str | None = None
    canonical_name: str = Field(default="canonicalProp", pattern=r"^[A-Za-z_][A-Za-z0-9_']*$")

    @model_validator(mode="after")
    def _validate_variant(self) -> Self:
        if self.kind == "signature_equiv":
            if self.signature_spec is None:
                raise ValueError("signature_equiv requires signature_spec")
            if self.upstream_module is not None or self.declaration is not None:
                raise ValueError("signature_equiv forbids upstream_module and declaration")
            if self.signature_spec.canonical_name != self.canonical_name:
                raise ValueError("canonical_name must match signature_spec.canonical_name")
        else:
            if not self.upstream_module or not self.declaration:
                raise ValueError("original_constant requires upstream_module and declaration")
            if self.signature_spec is not None:
                raise ValueError("original_constant forbids signature_spec")
        return self


def _split_orig_context_and_prefixes(
    orig_lexical_lines: tuple[str, ...],
) -> tuple[tuple[str, ...], tuple[str, ...]]:
    """Split trailing declaration-scoped `open/set_option ... in` prefixes from context commands."""
    remaining = list(orig_lexical_lines)
    prefixes_rev: list[str] = []
    while remaining:
        raw_last = remaining[-1]
        clean_last = strip_lean_comments_and_strings(raw_last).strip()
        if not clean_last:
            remaining.pop()
            continue
        if (
            (clean_last.startswith("open ") or clean_last.startswith("set_option "))
            and re.search(r"\s+in$", clean_last) is not None
        ):
            remaining.pop()
            prefixes_rev.append(_TRAILING_IN_RE.sub("", raw_last, count=1).strip())
            continue
        break
    return tuple(remaining), tuple(reversed(prefixes_rev))


def build_signature_equiv_spec(
    *,
    verbatim_sig: str,
    lexical_scope_lines: tuple[str, ...],
    upstream_imports: tuple[str, ...],
    has_module_header: bool,
    canonical_prop_name: str = "canonicalProp",
    universe_params: tuple[str, ...] = (),
) -> SignatureEquivSpec:
    """Build a structured `SignatureEquivSpec` preserving verbatim upstream `module` & `import`s."""
    header_lines: list[str] = []
    if has_module_header:
        header_lines.append("module")
    header_lines.extend(upstream_imports)
    header_lines.append("public import Statement" if has_module_header else "import Statement")
    context_commands, decl_prefixes = _split_orig_context_and_prefixes(lexical_scope_lines)
    return SignatureEquivSpec(
        header="\n".join(header_lines) + "\n",
        context_commands=context_commands,
        decl_prefixes=decl_prefixes,
        signature=verbatim_sig,
        canonical_name=canonical_prop_name,
        universe_params=universe_params,
    )


def derive_expected_statement_and_equiv_spec(
    *,
    lean_text: str,
    declaration: str,
    canonical_prop_name: str = "canonicalProp",
    require_research_open: bool = True,
    upstream_module: str | None = None,
) -> tuple[str | None, StructuredEquivSpec | None, str]:
    """Deterministically derive `(Statement.lean, StructuredEquivSpec, msg)` from upstream bytes."""
    extracted = extract_statement_parts(
        lean_text=lean_text,
        declaration=declaration,
        canonical_prop_name=canonical_prop_name,
        require_research_open=require_research_open,
    )
    if extracted.statement_source is None:
        return None, None, extracted.message
    if upstream_module is not None:
        spec = StructuredEquivSpec(
            kind="original_constant",
            upstream_module=upstream_module,
            declaration=declaration,
            canonical_name=canonical_prop_name,
        )
    else:
        spec = StructuredEquivSpec(
            kind="signature_equiv",
            signature_spec=build_signature_equiv_spec(
                verbatim_sig=extracted.verbatim_sig,
                lexical_scope_lines=extracted.orig_lexical_lines,
                upstream_imports=extracted.upstream_imports,
                has_module_header=extracted.has_module,
                canonical_prop_name=canonical_prop_name,
                universe_params=extracted.universe_params,
            ),
            canonical_name=canonical_prop_name,
        )
    return extracted.statement_source, spec, "ok"


_MATHLIB_URL_PREFIX = "mathlib://v4.33.1/"


def mathlib_module_from_source_url(source_url: str) -> str | None:
    """Return the upstream Mathlib module name for a `mathlib://v4.33.1/*.lean` URL, else None."""
    if not source_url.startswith(_MATHLIB_URL_PREFIX):
        return None
    rel = source_url.removeprefix(_MATHLIB_URL_PREFIX).split("#", 1)[0]
    if not rel.endswith(".lean") or ".." in rel.split("/"):
        return None
    return rel.removesuffix(".lean").replace("/", ".")
