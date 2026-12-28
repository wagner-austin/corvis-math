"""Fail-closed positive-whitelist prefix auditing for FormalConjectures Lean files."""

from __future__ import annotations

import re
from dataclasses import dataclass

from erdos_verifier.lean_audit import preflight_lean_source, strip_lean_comments_and_strings
from erdos_verifier.lean_syntax_filter import strip_lean_comments
from math_engine.encoders.fc_import_rules import (
    OPEN_NAMESPACE_IMPORTS as _OPEN_NAMESPACE_IMPORTS,
)

_ALLOWED_IMPORT_RE = re.compile(
    r"^(?:public\s+)?import\s+"
    r"(?:FormalConjecturesUtil|FormalConjecturesForMathlib|"
    r"FormalConjectures\.Util\.ProblemImports|Mathlib(?:\.[A-Za-z0-9_]+)*)$"
)
_ALLOWED_MODULE_RE = re.compile(r"^module$")
_PUSH_SCOPE_RE = re.compile(
    r"^(?:@\[expose\]\s+public\s+)?(?:namespace\s+[A-Za-z0-9_.]+|section(?:\s+[A-Za-z0-9_.]+)?)$"
)
_POP_SCOPE_RE = re.compile(r"^end(?:\s+[A-Za-z0-9_.]+)?$")
_OPEN_STMT_RE = re.compile(
    r"^open(?P<scoped>\s+scoped)?\s+(?P<mods>[A-Za-z0-9_. ]+?)(?P<one>\s+in)?$"
)
# Options that only lint or bound elaboration resources. Kept verbatim on both sides of the
# `rfl` check, as upstream wrote them, like `open`.
_SET_OPTION_RE = re.compile(
    r"^set_option\s+(?:linter\.[A-Za-z0-9_.]+\s+(?:true|false)|"
    r"(?:maxHeartbeats|maxRecDepth)\s+[0-9]+)(?P<one>\s+in)?$"
)
# `#{...}` and `#(...)` are Finset cardinality notation. A `#` before anything else can begin a
# command (`#eval`, `#exit`) that Lean would run from a definition's continuation lines.
_COMMAND_HASH_RE = re.compile(r"#(?![{(])")
# Lean identifiers may be Greek or carry subscripts (`δ`, `v₀`); Lean itself rejects the rest.
_DEF_RE = re.compile(
    r"^(?:noncomputable\s+)?(?:def|abbrev)\s+[^\W\d_][\w'.₀-₉]*(?![\w'.₀-₉])"
)
_ANSWER_DEF_RE = re.compile(
    r"^(?:noncomputable\s+)?(?:def|abbrev)\s+"
    r"(?P<name>(?:[A-Za-z_][A-Za-z0-9_'.]*\.)?answer)(?=[\s:({\[])"
)
_ANSWER_SORRY_BODY_RE = re.compile(r":=\s*(?:by\s+)?sorry\s*$")
_ANSWER_RE = re.compile(r"\banswer\s*\(")
_STRIPPABLE_ATTR_ITEM_RE = re.compile(
    r"^(?:"
    r"category\s+(?:API|test|textbook|undergraduate|graduate|high_school|"
    r"research\s+(?:open|solved))"
    r"|AMS(?:\s+[0-9]+)+"
    r"|question(?:\s+value)?"
    r"|formal_proof\s+using\s+(?:formal_conjectures|lean4|other_system|coq|isabelle|agda|"
    r"hol_light|metamath|mizar)(?:\s+at)?"
    r")$"
)
_STRIPPABLE_THM_HEADER_RE = re.compile(
    r"^(?:private\s+|protected\s+)?(?:theorem|lemma)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)(?=[\s:({\[])"
)
_FORBIDDEN_CONTINUATION_CMD_RE = re.compile(
    r"^(?:axiom|opaque|constant|meta|unsafe|partial|instance|local|attribute|"
    r"macro|macro_rules|elab|elab_rules|syntax|initialize|builtin_initialize|"
    r"set_option|notation|infix|infixl|infixr|prefix|postfix|export|variable|"
    r"universe|universes|include|omit|namespace|section|end|import|module|"
    r"mutual|structure|inductive|class|def|abbrev|theorem|lemma|example|"
    r"open|run_tac|run_elab|sorryAx)\b|^@|^#(?![{(])"
)
COMMAND_TOKEN_RE = re.compile(
    r"\b(?:axiom|opaque|constant|meta|unsafe|partial|instance|local|attribute|"
    r"macro|macro_rules|elab|elab_rules|syntax|initialize|builtin_initialize|"
    r"set_option|notation|infix|infixl|infixr|prefix|postfix|export|variable|"
    r"universe|universes|include|omit|theorem|lemma|example|def|abbrev|"
    r"namespace|section|end|import|module|mutual|structure|inductive|class|"
    r"by|sorry|admit|sorryAx|run_tac|run_elab)\b"
)


@dataclass(frozen=True)
class ScopedDeclRef:
    """Namespace-qualified and declared name of a stripped or omitted prefix declaration."""

    qualified_name: str
    raw_name: str


@dataclass(frozen=True)
class PrefixAudit:
    """Result of auditing a FormalConjectures prefix under the positive whitelist.

    `lexical_lines` omits stripped metadata-only theorems and `*.answer := sorry` stubs for
    zero-sorry `Statement.lean`; `orig_lexical_lines` retains them verbatim (minus metadata-only
    `@[category ...]` tags) so `OrigEquivCheck.lean` elaborates `_fc_orig_decl` in the exact
    original name-resolution environment.
    """

    active_opens: tuple[str, ...] | None
    open_imports: tuple[str, ...]
    lexical_lines: tuple[str, ...]
    orig_lexical_lines: tuple[str, ...]
    upstream_imports: tuple[str, ...]
    has_module: bool
    kept_def_clean: tuple[str, ...]
    stripped_decls: tuple[ScopedDeclRef, ...]
    unresolved_answer_decls: tuple[ScopedDeclRef, ...]
    message: str
    unresolved_value: bool = False


def has_command_hash(text: str) -> bool:
    """True when `text` holds a `#` that is not the `#{`/`#(` cardinality notation."""
    return _COMMAND_HASH_RE.search(text) is not None


def _reject_prefix(message: str, *, unresolved_value: bool = False) -> PrefixAudit:
    return PrefixAudit(None, (), (), (), (), False, (), (), (), message, unresolved_value)


def contains_answer_placeholder(text: str) -> bool:
    """Recognize the upstream unresolved-value marker before attempting Lean parsing."""
    return _ANSWER_RE.search(text) is not None


def _is_metadata_only_attr_content(attr_body: str) -> bool:
    """Return True iff every attribute entry is a STATEMENTS.md metadata-only tag."""
    items = [" ".join(part.split()) for part in attr_body.split(",")]
    if not any(item.startswith("category ") for item in items):
        return False
    return all(_STRIPPABLE_ATTR_ITEM_RE.fullmatch(item) is not None for item in items)


def _consume_stripped_theorem(
    clean_lines: list[str],
    raw_lines: list[str],
    comment_free_lines: list[str],
    start_idx: int,
) -> tuple[int | None, str | None, str, str]:
    """Consume a metadata-only `@[category ...]` theorem/lemma block safely, failing closed.

    Returns `(next_index, decl_name, verbatim_decl_without_metadata_attr, message)`.
    """
    i = start_idx
    attr_chunks: list[str] = []
    tail_after_attr = ""
    raw_tail_after_attr = ""
    found_close = False
    while i < len(clean_lines):
        cur = clean_lines[i]
        raw_cur = raw_lines[i]
        if i > start_idx and cur.strip() and not cur[0].isspace():
            return None, None, "", "Rejected: unclosed metadata attribute before column-0 command"
        offset = cur.find("@[") + 2 if i == start_idx else 0
        segment = cur[offset:]
        close_pos = segment.find("]")
        before_close = segment if close_pos == -1 else segment[:close_pos]
        if "[" in before_close:
            return None, None, "", "Rejected: nested bracket inside prefix attribute block"
        if close_pos != -1:
            attr_chunks.append(before_close)
            tail_after_attr = segment[close_pos + 1 :].strip()
            raw_tail_after_attr = raw_cur[offset + close_pos + 1 :].strip()
            found_close = True
            i += 1
            break
        attr_chunks.append(segment)
        i += 1
    if not found_close:
        return None, None, "", "Rejected: unclosed prefix attribute block"

    attr_body = " ".join(" ".join(attr_chunks).split())
    if not _is_metadata_only_attr_content(attr_body):
        return (
            None,
            None,
            "",
            f"Rejected: prefix attribute outside metadata whitelist ({attr_body[:48]})",
        )

    header_line = tail_after_attr
    raw_header_line = raw_tail_after_attr
    if not header_line:
        while i < len(clean_lines) and not clean_lines[i].strip():
            i += 1
        if i >= len(clean_lines):
            return None, None, "", "Rejected: dangling metadata attribute before target"
        header_line = clean_lines[i].strip()
        raw_header_line = raw_lines[i]
        i += 1

    m_thm = _STRIPPABLE_THM_HEADER_RE.match(header_line)
    if m_thm is None:
        return (
            None,
            None,
            "",
            f"Rejected: metadata attribute not attached to theorem/lemma ({header_line[:48]})",
        )

    body_lines = [header_line]
    body_start = i - 1
    raw_body_lines = [raw_header_line]
    while i < len(clean_lines) and (not clean_lines[i].strip() or clean_lines[i][0].isspace()):
        stripped = clean_lines[i].strip()
        if stripped and _FORBIDDEN_CONTINUATION_CMD_RE.match(stripped) is not None:
            return (
                None,
                None,
                "",
                f"Rejected: forbidden command inside stripped theorem block ({stripped[:48]})",
            )
        body_lines.append(stripped)
        raw_body_lines.append(raw_lines[i])
        i += 1
    if ":=" not in "\n".join(body_lines):
        return None, None, "", "Rejected: incomplete stripped theorem missing body"
    last_code = i - 1
    while last_code > body_start and not comment_free_lines[last_code].strip():
        last_code -= 1
    trim_count = (i - 1) - last_code
    if trim_count > 0:
        del raw_body_lines[-trim_count:]
    verbatim_decl = "\n".join(raw_body_lines).strip()
    return i, m_thm.group("name"), verbatim_decl, "ok"


def _consume_unresolved_answer_def(
    clean_lines: list[str],
    raw_lines: list[str],
    comment_free_lines: list[str],
    start_idx: int,
    m_ans: re.Match[str],
) -> tuple[int | None, str | None, str, str]:
    """Recognize a pure `def *.answer ... := [by] sorry` stub, or signal fallthrough."""
    j = start_idx + 1
    while j < len(clean_lines) and (not clean_lines[j].strip() or clean_lines[j][0].isspace()):
        j += 1
    clean_ans = "\n".join(clean_lines[start_idx:j]).strip()
    if _ANSWER_SORRY_BODY_RE.search(clean_ans) is None:
        return None, None, "", "not_sorry_stub"
    for cont in clean_lines[start_idx + 1 : j]:
        cont_s = cont.strip()
        if cont_s and _FORBIDDEN_CONTINUATION_CMD_RE.match(cont_s) is not None:
            return (
                None,
                None,
                "",
                "Rejected: forbidden command inside unresolved answer placeholder",
            )
    sig_before_assign = clean_ans[m_ans.end() : clean_ans.rfind(":=")]
    if COMMAND_TOKEN_RE.search(sig_before_assign) or any(
        token in clean_ans for token in ("@", "#", "`", "«", "»")
    ):
        return None, None, "", "Rejected: unresolved answer placeholder outside term grammar"
    last_code = j - 1
    while last_code > start_idx and not comment_free_lines[last_code].strip():
        last_code -= 1
    verbatim_ans = "\n".join(raw_lines[start_idx : last_code + 1]).strip()
    return j, m_ans.group("name"), verbatim_ans, "ok"


def _active_namespace_parts(
    scope_stack: list[tuple[str, bool]],
) -> tuple[str, ...]:
    parts: list[str] = []
    for name, is_namespace in scope_stack:
        if is_namespace and name:
            parts.extend(name.split("."))
    return tuple(parts)


def _qualify_decl(scope_stack: list[tuple[str, bool]], raw_name: str) -> ScopedDeclRef:
    ns_parts = _active_namespace_parts(scope_stack)
    qualified = ".".join((*ns_parts, raw_name)) if ns_parts else raw_name
    return ScopedDeclRef(qualified_name=qualified, raw_name=raw_name)


def audit_prefix_context_and_active_opens(
    prefix: str, original_prefix: str,
) -> PrefixAudit:
    """Accept imports, scopes, opens, audited defs, metadata-only lemmas, and answer stubs."""
    frames: list[list[tuple[str, tuple[str, ...]]]] = [[]]
    scope_stack: list[tuple[str, bool]] = []
    lexical_lines: list[str] = []
    orig_lexical_lines: list[str] = []
    upstream_imports: list[str] = []
    kept_def_clean: list[str] = []
    stripped_decls: list[ScopedDeclRef] = []
    unresolved_answer_decls: list[ScopedDeclRef] = []
    has_module = False
    # Command-scoped `... in` lines waiting for the command they apply to; a stripped
    # declaration takes all of them out of `Statement.lean` with it.
    pending_scoped = 0
    clean_lines = prefix.splitlines()
    raw_lines = original_prefix.splitlines()
    comment_free_lines = strip_lean_comments(original_prefix).splitlines()
    i = 0
    while i < len(clean_lines):
        line = clean_lines[i].strip()
        raw_line = raw_lines[i].strip()
        i += 1
        if not line:
            continue
        if _ALLOWED_MODULE_RE.fullmatch(line):
            has_module = True
            pending_scoped = 0
            continue
        if _ALLOWED_IMPORT_RE.fullmatch(line):
            upstream_imports.append(raw_line)
            pending_scoped = 0
            continue
        if _PUSH_SCOPE_RE.fullmatch(line) and "_root_" not in line:
            plain = line.removeprefix("@[expose] public ")
            parts = plain.split()
            frames.append([])
            scope_stack.append((parts[1] if len(parts) > 1 else "", parts[0] == "namespace"))
            lexical_lines.append(raw_line)
            orig_lexical_lines.append(raw_line)
            pending_scoped = 0
            continue
        if _POP_SCOPE_RE.fullmatch(line):
            if len(frames) <= 1:
                return _reject_prefix(f"Rejected: unmatched scope close ({line[:48]})")
            frames.pop()
            scope_stack.pop()
            lexical_lines.append(raw_line)
            orig_lexical_lines.append(raw_line)
            pending_scoped = 0
            continue
        m_open = _OPEN_STMT_RE.fullmatch(line)
        if m_open is not None:
            tokens = tuple(m_open.group("mods").split())
            # With the upstream imports kept verbatim, both sides of the `rfl` check open the
            # same namespace and an unknown one fails to compile. Without them, each namespace
            # needs the import `fc_import_rules` pairs with it.
            unknown = [tok for tok in tokens if tok not in _OPEN_NAMESPACE_IMPORTS]
            if unknown and not upstream_imports:
                return _reject_prefix(f"Rejected: unsupported open namespace(s): {unknown}")
            # Keep command-scoped opens verbatim in orig; drop in Statement if decl is stripped.
            if not m_open.group("one"):
                frames[-1].append((line, tokens))
                pending_scoped = 0
            else:
                pending_scoped += 1
            lexical_lines.append(raw_line)
            orig_lexical_lines.append(raw_line)
            continue
        m_option = _SET_OPTION_RE.fullmatch(line)
        if m_option is not None:
            pending_scoped = pending_scoped + 1 if m_option.group("one") else 0
            lexical_lines.append(raw_line)
            orig_lexical_lines.append(raw_line)
            continue
        if line.startswith("@["):
            next_i, stripped_name, verbatim_decl, strip_msg = _consume_stripped_theorem(
                clean_lines, raw_lines, comment_free_lines, i - 1
            )
            if next_i is None or stripped_name is None:
                return _reject_prefix(strip_msg)
            del lexical_lines[len(lexical_lines) - pending_scoped :]
            pending_scoped = 0
            orig_lexical_lines.append(verbatim_decl)
            stripped_decls.append(_qualify_decl(scope_stack, stripped_name))
            i = next_i
            continue
        m_ans = _ANSWER_DEF_RE.match(line)
        if m_ans is not None:
            next_i, ans_name, verbatim_ans, ans_msg = _consume_unresolved_answer_def(
                clean_lines, raw_lines, comment_free_lines, i - 1, m_ans
            )
            if ans_msg != "not_sorry_stub":
                if next_i is None or ans_name is None:
                    return _reject_prefix(ans_msg)
                del lexical_lines[len(lexical_lines) - pending_scoped :]
                pending_scoped = 0
                orig_lexical_lines.append(verbatim_ans)
                unresolved_answer_decls.append(_qualify_decl(scope_stack, ans_name))
                i = next_i
                continue
        m_def = _DEF_RE.match(line)
        if m_def is not None:
            start = i - 1
            while i < len(clean_lines) and (
                not clean_lines[i].strip() or clean_lines[i][0].isspace()
            ):
                i += 1
            last_code = i - 1
            while last_code > start and not comment_free_lines[last_code].strip():
                last_code -= 1
            declaration = "\n".join(raw_lines[start:last_code + 1]).strip()
            clean_decl = "\n".join(clean_lines[start:i]).strip()
            remainder = clean_decl[m_def.end() :]
            if contains_answer_placeholder(clean_decl):
                return _reject_prefix(
                    "Rejected: unresolved answer(...) placeholder", unresolved_value=True,
                )
            findings = preflight_lean_source(
                "Prefix.lean", "\n".join([*lexical_lines, declaration]),
            ).findings
            if findings:
                return _reject_prefix(f"Rejected by static audit of prefix: {findings[0].rule}")
            if (
                ":=" not in remainder
                or COMMAND_TOKEN_RE.search(remainder)
                or has_command_hash(clean_decl)
                or any(token in clean_decl for token in ("@", "`", "«", "»"))
            ):
                return _reject_prefix("Rejected: local definition outside term grammar")
            lexical_lines.append(declaration)
            orig_lexical_lines.append(declaration)
            kept_def_clean.append(clean_decl)
            pending_scoped = 0
            continue
        return _reject_prefix(
            f"Rejected: enclosing prefix outside positive whitelist grammar ({line[:48]})"
        )

    active_opens: list[str] = []
    open_imports: list[str] = []
    for frame in frames:
        for open_line, tokens in frame:
            if open_line not in active_opens:
                active_opens.append(open_line)
            for tok in tokens:
                # Only an import-less source uses these; its namespaces were all checked above.
                req_mod = _OPEN_NAMESPACE_IMPORTS.get(tok)
                if req_mod is not None and req_mod not in open_imports:
                    open_imports.append(req_mod)
    return PrefixAudit(
        active_opens=tuple(active_opens),
        open_imports=tuple(open_imports),
        lexical_lines=tuple(lexical_lines),
        orig_lexical_lines=tuple(orig_lexical_lines),
        upstream_imports=tuple(upstream_imports),
        has_module=has_module,
        kept_def_clean=tuple(kept_def_clean),
        stripped_decls=tuple(stripped_decls),
        unresolved_answer_decls=tuple(unresolved_answer_decls),
        message="ok",
    )


def statement_scope(lexical_lines: tuple[str, ...]) -> tuple[str, tuple[str, ...]]:
    """Compute the active Lean namespace prefix and closing `end` commands for `lexical_lines`."""
    frames: list[tuple[str, bool]] = []
    for command in lexical_lines:
        line = strip_lean_comments_and_strings(command).strip()
        if _PUSH_SCOPE_RE.fullmatch(line):
            plain = line.removeprefix("@[expose] public ")
            parts = plain.split()
            frames.append((parts[1] if len(parts) > 1 else "", parts[0] == "namespace"))
        elif _POP_SCOPE_RE.fullmatch(line):
            frames.pop()
    namespace = ".".join(name for name, is_namespace in frames if is_namespace)
    closes = tuple(f"end {name}".strip() for name, _ in reversed(frames))
    return (namespace + "." if namespace else ""), closes


def references_any_decl(
    texts: tuple[str, ...],
    decls: tuple[ScopedDeclRef, ...],
) -> str | None:
    """Return the first stripped/omitted decl referenced (bare, dot-qualified, or shadowed)."""
    for decl in decls:
        # Match raw_name whether bare OR dot-qualified (e.g. Nat.foo, Outer.Nat.foo, x.foo).
        patterns = [rf"(?<![A-Za-z0-9_']){re.escape(decl.raw_name)}(?![A-Za-z0-9_'])"]
        if "." in decl.raw_name:
            leaf = decl.raw_name.rsplit(".", 1)[-1]
            # Catch dot-notation field projection (e.g. hA.exists_isLargerElement) without
            # false-matching unrelated short bound variables like `i` from `erdos_963.parts.i`.
            patterns.append(rf"\.{re.escape(leaf)}(?![A-Za-z0-9_'])")
        combined = re.compile("|".join(patterns))
        for text in texts:
            if combined.search(text) is not None:
                return decl.qualified_name
    return None
