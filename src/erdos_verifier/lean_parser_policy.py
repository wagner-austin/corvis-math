"""Allow-list policy evaluator over Lean 4.33.1 pure-parse AST payloads (B2, B8, v9)."""

from __future__ import annotations

import itertools
import re
from typing import Final

from erdos_verifier.lean_config_allowlist import (
    ALL_CONFIG_KEYS,
    ALLOWED_AESOP_HAMMER_SUBKINDS,
    ALLOWED_CORE_STATEMENT_IMPORTS,
    ALLOWED_HAMMER_IMPORT_ROOTS,
    ALLOWED_UNTRUSTED_IMPORT_ROOTS,
    FORBIDDEN_HEADER_KINDS_ALL,
    FORBIDDEN_HEADER_KINDS_UNTRUSTED,
    FORBIDDEN_UNTRUSTED_IMPORT_PREFIXES,
    classify_tactic_config_flag,
    is_forbidden_instance_class_leaf,
    is_forbidden_namespace_parts,
    is_quoted_or_syntax_kind,
)
from erdos_verifier.lean_frontend_command import LeanSourceRole
from erdos_verifier.lean_parser_models import (
    ALLOWED_MODIFIERS,
    ALLOWED_UNTRUSTED_ATTRIBUTES,
    CORE_EXTRA_CMD_KINDS,
    CORE_EXTRA_DECL_KINDS,
    CORE_SAFE_ATTR_NAMES,
    FORBIDDEN_GLOBAL_KIND_RULES,
    FORBIDDEN_KIND_SUBSTRINGS,
    META_ELAB_CMD_KINDS,
    META_EXEC_CMD_KINDS,
    UNTRUSTED_CMD_KINDS,
    UNTRUSTED_DECL_KINDS,
    GatePolicy,
    ParsedAttr,
    ParsedCommand,
    ParsedConfigFlag,
    ParsedLeanSyntax,
    ParsedTactic,
)
from erdos_verifier.lean_survey_profile import is_allowed_survey_set_option_text
from erdos_verifier.lean_syntax_filter import strip_lean_comments_and_strings
from erdos_verifier.lean_tactic_allowlist import ALLOWED_TACTIC_AND_CONV_KINDS
from erdos_verifier.lean_term_allowlist import ALLOWED_TERM_KINDS

__all__ = [
    "ALLOWED_UNTRUSTED_ATTRIBUTES",
    "GatePolicy",
    "ParsedAttr",
    "ParsedCommand",
    "ParsedConfigFlag",
    "ParsedLeanSyntax",
    "ParsedTactic",
    "evaluate_parsed_lean_syntax",
]

_UNTRUSTED_SAFE_SET_OPTION_RE: Final[re.Pattern[str]] = re.compile(
    r"^set_option\s+(?:autoImplicit|relaxedAutoImplicit)\s+false$"
)
_CORE_SAFE_SET_OPTION_RE: Final[re.Pattern[str]] = re.compile(
    r"^set_option\s+(?:(?:autoImplicit|relaxedAutoImplicit)\s+false"
    r"|maxRecDepth\s+[0-9]+"
    r"|(?:linter\.unusedVariables"
    r"|linter\.privateModule"
    r"|linter\.style\.formal_proof_palomar"
    r"|linter\.style\.copyright\.formalConjectures"
    r"|linter\.style\.namespace"
    r"|linter\.style\.stubs"
    r"|linter\.style\.openClassical"
    r"|linter\.style\.ams_attribute"
    r"|linter\.style\.category_attribute"
    r"|linter\.style\.conditional_formal_proof"
    r"|linter\.style\.moduleDocstring"
    r"|linter\.style\.latex_docstring"
    r"|linter\.style\.imports)\s+(?:true|false))$"
)
_COMPILER_AXIOM_LEAVES: Final[frozenset[str]] = frozenset(
    {"ofReduceBool", "ofReduceNat", "trustCompiler"}
)
_ENV_MUT_EVAL_PREFIXES: Final[tuple[str, ...]] = (
    "addDecl", "addConst", "evalExpr", "evalConst", "dbgTrace",
)
_ENV_MUT_EVAL_LEAVES: Final[frozenset[str]] = frozenset(
    {
        "addAndCompile", "commitConst", "commitCheckEnv", "ofKernelEnv",
        "setEnv", "modifyEnv", "replayConsts", "setBool", "unsafeCast", "dbgSleep",
    }
)
_IO_ROOTS: Final[frozenset[str]] = frozenset(
    {"IO", "System", "EIO", "BaseIO", "EST", "FS", "Process"}
)
_IO_MACRO_OR_ST_LEAVES: Final[frozenset[str]] = frozenset(
    {"runST", "RealWorld", "print!", "println!", "eprint!", "eprintln!"}
)
_FORBIDDEN_IDENT_EXACT: Final[frozenset[str]] = frozenset(
    {"NormNumExt", "PositivityExt", "RuleTac", "MetaM", "TacticM", "CoreM",
     "CommandElabM", "TermElabM"}
)
_BOOL_LITERAL_NAMES: Final[frozenset[str]] = frozenset({"true", "false"})
_DERIVING_KINDS: Final[frozenset[str]] = frozenset(
    {"Lean.Parser.Command.derivingClass", "Lean.Parser.Command.deriving"}
)
_TERM_ALLOWED_CMDS: Final[frozenset[str]] = frozenset(
    {"Lean.Parser.Command.open", "Lean.Parser.Command.namespace",
     "Lean.Parser.Command.end", "Lean.Parser.Command.declaration"}
)
_LOCAL_INST_KINDS: Final[frozenset[str]] = frozenset({
    "Lean.Parser.Term.letI", "Lean.Parser.Term.haveI",
    "Lean.Parser.Tactic.tacticLetI__", "Lean.Parser.Tactic.tacticHaveI__",
    "Mathlib.Linter.HaveILetI.tacticLetI__", "Mathlib.Linter.HaveILetI.tacticHaveI__",
})
_UNSAFE_CAMEL_RE: Final[re.Pattern[str]] = re.compile(r"^unsafe[A-Z][A-Za-z0-9_]*$")
_UNCLOSED_ERROR_MARKERS: Final[tuple[str, ...]] = ("unterminated", "expected '}'")


def _norm_ident_parts(ident: str) -> list[str]:
    parts = [p for p in ident.split(".") if p]
    while parts and parts[0] == "_root_":
        parts = parts[1:]
    return parts


def has_forbidden_instance_class(idents: tuple[str, ...]) -> bool:
    """Return True if any identifier names a forbidden literal/coercion instance class."""
    return any(
        (p := _norm_ident_parts(ident)) and is_forbidden_instance_class_leaf(p[-1])
        for ident in idents
    )


def has_local_instance_kind(all_kinds: tuple[str, ...]) -> bool:
    """Return True if any syntax kind introduces a local instance (`letI`/`haveI`)."""
    return any(k in _LOCAL_INST_KINDS for k in all_kinds)


def _classify_ident(ident: str, *, untrusted: bool) -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    parts = _norm_ident_parts(ident)
    if not parts:
        return out
    leaf = parts[-1]
    if leaf in _COMPILER_AXIOM_LEAVES:
        out.append(("FORBIDDEN_COMPILER_AXIOM", "compiler_axiom"))
    if leaf in _ENV_MUT_EVAL_LEAVES or leaf.startswith(_ENV_MUT_EVAL_PREFIXES):
        out.append(("FORBIDDEN_ADD_DECL", "add_decl"))
    if leaf in {"sorryAx", "sorry"}:
        out.append(("FORBIDDEN_SORRY", "sorry"))
    elif leaf == "admit":
        out.append(("FORBIDDEN_ADMIT", "admit"))
    has_st_io = any(
        a == "ST" and b in {"Ref", "Prim", "Out"} for a, b in itertools.pairwise(parts)
    )
    if any(p in _IO_ROOTS for p in parts) or has_st_io or leaf in _IO_MACRO_OR_ST_LEAVES:
        out.append(("FORBIDDEN_IO_OR_SYSTEM", "io_or_system"))
    elif is_forbidden_namespace_parts(parts):
        out.append(("FORBIDDEN_LEAN_META", "lean_meta"))
    if leaf == "unsafe" or _UNSAFE_CAMEL_RE.fullmatch(leaf) or (
        untrusted and leaf.startswith("unsafe")
    ):
        out.append(("FORBIDDEN_UNSAFE", "unsafe"))
    elif leaf in _FORBIDDEN_IDENT_EXACT or (untrusted and leaf.startswith("builtin_")):
        out.append(("FORBIDDEN_IDENT", "forbidden_ident"))
    return out


def _classify_import(
    imp: str,
    *,
    policy: GatePolicy,
    role: LeanSourceRole,
    allow_hammer: bool,
    allowed_local_imports: frozenset[str],
) -> tuple[str, str] | None:
    if imp in allowed_local_imports:
        return None
    if (
        policy in {"core", "source_survey"}
        and role == "statement"
        and imp in ALLOWED_CORE_STATEMENT_IMPORTS
    ):
        return None
    parts = [p for p in imp.split(".") if p]
    allowed_roots = ALLOWED_UNTRUSTED_IMPORT_ROOTS | (
        ALLOWED_HAMMER_IMPORT_ROOTS if allow_hammer else frozenset()
    )
    if not parts or parts[0] not in allowed_roots:
        return ("FORBIDDEN_IMPORT", "import")
    if len(parts) >= 2 and (parts[0], parts[1]) in FORBIDDEN_UNTRUSTED_IMPORT_PREFIXES:
        return ("FORBIDDEN_IMPORT", "import")
    return None


def _classify_set_option(
    opt_text: str, *, policy: GatePolicy, allow_safe_options: bool
) -> tuple[str, str] | None:
    if "debug.skipKernelTC" in opt_text:
        return ("FORBIDDEN_SKIP_KERNEL", "skip_kernel")
    if "smt.trust" in opt_text:
        return ("FORBIDDEN_SMT_TRUST", "smt_trust")
    if policy in {"term", "signature"}:
        return ("FORBIDDEN_SET_OPTION", "set_option")
    if policy == "source_survey":
        if is_allowed_survey_set_option_text(opt_text) or _CORE_SAFE_SET_OPTION_RE.fullmatch(
            opt_text.strip()
        ):
            return None
        return ("FORBIDDEN_SET_OPTION", "set_option")
    opt_re = _UNTRUSTED_SAFE_SET_OPTION_RE if policy == "untrusted" else _CORE_SAFE_SET_OPTION_RE
    if allow_safe_options and opt_re.fullmatch(opt_text.strip()):
        return None
    return ("FORBIDDEN_SET_OPTION", "set_option")


def _classify_parsed_config(tac: ParsedTactic, *, is_smt: bool) -> tuple[str, str] | None:
    for flag in tac.config_flags:
        hit = classify_tactic_config_flag(tac.kind, flag.key, flag.val, is_smt=is_smt)
        if hit is not None:
            return hit
    return None


def _classify_tactic(
    tac: ParsedTactic, *, untrusted: bool, allow_hammer: bool
) -> tuple[str, str] | None:
    if tac.has_do or any("doSeq" in sk or "doElem" in sk for sk in tac.subkinds):
        return ("FORBIDDEN_META_EXEC", "meta_exec")
    if tac.kind == "Lean.Parser.Tactic.tacticSorry" or tac.name == "sorry":
        return ("FORBIDDEN_SORRY", "sorry")
    if tac.kind == "Lean.Parser.Tactic.tacticAdmit" or tac.name == "admit":
        return ("FORBIDDEN_ADMIT", "admit")
    if tac.kind in {
        "Lean.Parser.Tactic.tacticNative_decide", "Lean.Parser.Tactic.nativeDecide",
        "Lean.Parser.Tactic.decideCbv", "Lean.Parser.Tactic.decide_cbv",
        "Lean.Parser.Tactic.bvDecide", "Lean.Parser.Tactic.bvDecideMacro",
    } or tac.name in {"native_decide", "decide_cbv", "bv_decide"}:
        return ("FORBIDDEN_NATIVE_DECIDE", "native_decide")
    if tac.kind in {
        "Lean.Parser.Tactic.runTac", "Lean.Parser.Tactic.evalTactic",
        "Lean.Parser.Tactic.bvCheck", "Mathlib.Tactic.Conv.convRun_conv_",
    } or tac.name in {"run_tac", "run_conv", "by_elab", "eval", "bv_check"}:
        return ("FORBIDDEN_META_EXEC", "meta_exec")
    is_smt = tac.kind == "Smt.Tactic.smt" or tac.name == "smt"
    cfg_hit = _classify_parsed_config(tac, is_smt=is_smt)
    if cfg_hit is not None:
        return cfg_hit
    if tac.kind == "Lean.Parser.Tactic.decide" or tac.name == "decide":
        return None
    if is_smt:
        return None if (allow_hammer or not untrusted) else ("FORBIDDEN_TACTIC", "tactic")
    if tac.kind in {"Hammer.hammer", "Duper.duper"} or tac.name in {"hammer", "duper"}:
        if "smt.trust" in strip_lean_comments_and_strings(tac.text):
            return ("FORBIDDEN_SMT_TRUST", "+trust")
        return None if (allow_hammer or not untrusted) else ("FORBIDDEN_TACTIC", "tactic")
    if tac.kind == "Aesop.Frontend.Parser.aesopTactic":
        aesop_sub = [
            sk for sk in tac.subkinds
            if sk.startswith("Aesop.Frontend.Parser.") and sk != "Aesop.Frontend.Parser.aesopTactic"
        ]
        if not aesop_sub:
            return None
        if (
            allow_hammer
            and all(sk in ALLOWED_AESOP_HAMMER_SUBKINDS for sk in aesop_sub)
            and "tactic" not in strip_lean_comments_and_strings(tac.text)
        ):
            return None
        return ("FORBIDDEN_TACTIC", "tactic")
    return None if tac.kind in ALLOWED_TACTIC_AND_CONV_KINDS else ("FORBIDDEN_TACTIC", "tactic")


def _classify_attr(attr: ParsedAttr, *, untrusted: bool) -> tuple[str, str] | None:
    if attr.name == "implemented_by":
        return ("FORBIDDEN_IMPLEMENTED_BY", "implemented_by")
    if attr.name == "extern":
        return ("FORBIDDEN_EXTERN", "extern")
    simple = attr.kind in {"Lean.Parser.Attr.simp", "Lean.Parser.Attr.simple"}
    if untrusted:
        return None if (attr.text in ALLOWED_UNTRUSTED_ATTRIBUTES and simple) else (
            "FORBIDDEN_ATTRIBUTE", "attribute",
        )
    return None if (attr.name in CORE_SAFE_ATTR_NAMES and simple) else (
        "FORBIDDEN_ATTRIBUTE", "attribute",
    )


def _classify_command(
    cmd: ParsedCommand,
    *,
    policy: GatePolicy,
    allow_safe_options: bool,
    allowed_cmds: frozenset[str],
    allowed_decls: frozenset[str],
) -> tuple[str, str, str] | None:
    if cmd.kind in META_EXEC_CMD_KINDS:
        return ("FORBIDDEN_META_EXEC", "meta_exec", cmd.kind)
    if cmd.kind in META_ELAB_CMD_KINDS:
        return ("FORBIDDEN_META_ELAB", "meta_elab", cmd.kind)
    if cmd.kind not in allowed_cmds:
        return ("FORBIDDEN_COMMAND", "command", cmd.kind)
    if cmd.kind == "Lean.Parser.Command.declaration":
        if cmd.decl_kind not in allowed_decls:
            if cmd.decl_kind == "Lean.Parser.Command.axiom":
                return ("FORBIDDEN_AXIOM_DECL", "axiom", cmd.decl_kind)
            return ("FORBIDDEN_DECLARATION", "declaration", cmd.decl_kind)
        if cmd.decl_kind == "Lean.Parser.Command.instance" and (
            "Lean.Parser.Command.namedPrio" in cmd.all_kinds
            or has_forbidden_instance_class(cmd.idents)
        ):
            return ("FORBIDDEN_INSTANCE", "instance", cmd.decl_kind)
    if cmd.kind == "Lean.Parser.Command.set_option" and not cmd.set_options:
        opt_hit = _classify_set_option(
            cmd.text, policy=policy, allow_safe_options=allow_safe_options
        )
        if opt_hit is not None:
            return (opt_hit[0], opt_hit[1], cmd.text[:80])
    return None


def _classify_modifier(mod: str) -> tuple[str, str] | None:
    if mod in ALLOWED_MODIFIERS:
        return None
    if mod == "Lean.Parser.Command.unsafe":
        return ("FORBIDDEN_UNSAFE", "unsafe")
    if mod == "Lean.Parser.Command.partial":
        return ("FORBIDDEN_PARTIAL", "partial")
    return ("FORBIDDEN_MODIFIER", "modifier")


def evaluate_parsed_lean_syntax(
    parsed: ParsedLeanSyntax,
    *,
    policy: GatePolicy,
    role: LeanSourceRole,
    allow_safe_options: bool = True,
    allow_hammer_tactics: bool = False,
    allowed_local_imports: frozenset[str] = frozenset(),
    prior_forbidden_inst_class: bool = False,
) -> tuple[tuple[str, str, int, str], ...]:
    """Enforce explicit allow-list over parsed Lean AST nodes; returns typed findings."""
    findings: list[tuple[str, str, int, str]] = []
    untrusted = policy in {"untrusted", "term", "signature"}

    for dependency in parsed.locked_syntax:
        findings.extend(evaluate_parsed_lean_syntax(
            dependency, policy="core", role="statement",
            allow_safe_options=allow_safe_options,
            allow_hammer_tactics=allow_hammer_tactics,
        ))
    if parsed.parse_errors:
        for err in parsed.parse_errors:
            if err.startswith("FORBIDDEN_MIXFIX_"):
                findings.append((err, "mixfix", 1, err))
            elif any(m in err.lower() for m in _UNCLOSED_ERROR_MARKERS):
                findings.append(("FORBIDDEN_UNCLOSED_LITERAL", "unclosed_literal", 1, err[:120]))
            else:
                findings.append(("FORBIDDEN_PARSE_ERROR", "parse_error", 1, err[:120]))
        return tuple(findings)

    for hkind in parsed.header_kinds:
        if hkind in FORBIDDEN_HEADER_KINDS_ALL or (
            untrusted and hkind in FORBIDDEN_HEADER_KINDS_UNTRUSTED
        ):
            findings.append(("FORBIDDEN_IMPORT", "import", 1, hkind))

    if policy in {"untrusted", "core", "source_survey"}:
        for imp in parsed.imports:
            imp_hit = _classify_import(
                imp,
                policy=policy,
                role=role,
                allow_hammer=allow_hammer_tactics,
                allowed_local_imports=allowed_local_imports,
            )
            if imp_hit is not None:
                findings.append((imp_hit[0], imp_hit[1], 1, imp))

    file_has_forbidden_inst_class = prior_forbidden_inst_class or any(
        has_forbidden_instance_class(c.idents) for c in parsed.commands
    )

    allowed_cmds = (
        UNTRUSTED_CMD_KINDS if untrusted else (UNTRUSTED_CMD_KINDS | CORE_EXTRA_CMD_KINDS)
    ) - {"Lean.Parser.Command.notation", "Lean.Parser.Command.syntaxAbbrev"}
    if role == "proof":
        allowed_cmds = allowed_cmds - {
            "Lean.Parser.Command.mixfix", "Lean.Parser.Command.notation",
            "Lean.Parser.Command.syntaxAbbrev",
        }
    allowed_decls = (
        UNTRUSTED_DECL_KINDS if untrusted else (UNTRUSTED_DECL_KINDS | CORE_EXTRA_DECL_KINDS)
    )

    for cmd in parsed.commands:
        ln = cmd.line
        for scope in cmd.forbidden_scopes:
            findings.append(("FORBIDDEN_SCOPE", "unreviewed_scope", ln, scope))
        if cmd.has_open_in_config:
            findings.append(("FORBIDDEN_OPEN_IN_CONFIG", "open_in_config", ln, "open_in_config"))
        for dname in cmd.decl_names:
            dparts = _norm_ident_parts(dname)
            if dparts and (
                dparts[-1] in _BOOL_LITERAL_NAMES or (untrusted and dparts[-1] in ALL_CONFIG_KEYS)
            ):
                findings.append(("FORBIDDEN_SHADOWED_LITERAL", "shadowed_literal", ln, dname))
        for bname in cmd.local_binders:
            bparts = _norm_ident_parts(bname)
            if bparts and bparts[-1] in _BOOL_LITERAL_NAMES:
                findings.append(("FORBIDDEN_SHADOWED_LITERAL", "shadowed_literal", ln, bname))
        for opt_text in cmd.set_options:
            opt_hit = _classify_set_option(
                opt_text, policy=policy, allow_safe_options=allow_safe_options
            )
            if opt_hit is not None:
                findings.append((opt_hit[0], opt_hit[1], ln, opt_text[:80]))
        if policy == "term":
            if cmd.kind not in _TERM_ALLOWED_CMDS:
                findings.append(("FORBIDDEN_COMMAND", "command", ln, cmd.kind))
            elif cmd.kind == "Lean.Parser.Command.declaration" and (
                cmd.decl_kind != "Lean.Parser.Command.definition"
            ):
                findings.append(("FORBIDDEN_DECLARATION", "declaration", ln, cmd.decl_kind))
            if "Lean.Parser.Term.byTactic" in cmd.all_kinds or cmd.tactics:
                findings.append(("FORBIDDEN_TERM_TACTIC", "term_tactic", ln, "by"))
            if cmd.attrs:
                findings.append(("FORBIDDEN_ATTRIBUTE", "attribute", ln, cmd.attrs[0].text))
        elif policy == "signature":
            if cmd.kind != "Lean.Parser.Command.declSig":
                findings.append(("FORBIDDEN_COMMAND", "command", ln, cmd.kind))
            if cmd.modifiers:
                findings.append(("FORBIDDEN_MODIFIER", "modifier", ln, cmd.modifiers[0]))
            if cmd.attrs:
                findings.append(("FORBIDDEN_ATTRIBUTE", "attribute", ln, cmd.attrs[0].text))
            for tac in cmd.tactics:
                tac_hit = _classify_tactic(tac, untrusted=True, allow_hammer=False)
                if tac_hit is not None:
                    findings.append((tac_hit[0], tac_hit[1], ln, f"{tac.kind}:{tac.name}"))
            if "Lean.Parser.Command.openRenaming" in cmd.all_kinds:
                findings.append(
                    ("FORBIDDEN_COMMAND", "command", ln, "Lean.Parser.Command.openRenaming")
                )
            if file_has_forbidden_inst_class and any(
                k in _LOCAL_INST_KINDS for k in cmd.all_kinds
            ):
                findings.append(("FORBIDDEN_INSTANCE", "instance", ln, "local_instance"))
        else:
            cmd_hit = _classify_command(
                cmd,
                policy=policy,
                allow_safe_options=allow_safe_options,
                allowed_cmds=allowed_cmds,
                allowed_decls=allowed_decls,
            )
            if cmd_hit is not None:
                findings.append((cmd_hit[0], cmd_hit[1], ln, cmd_hit[2]))
            for mod in cmd.modifiers:
                mod_hit = _classify_modifier(mod)
                if mod_hit is not None:
                    findings.append((mod_hit[0], mod_hit[1], ln, mod))
            for attr in cmd.attrs:
                attr_hit = _classify_attr(attr, untrusted=untrusted)
                if attr_hit is not None:
                    findings.append((attr_hit[0], attr_hit[1], ln, attr.text[:80]))
            for tac in cmd.tactics:
                tac_hit = _classify_tactic(
                    tac, untrusted=untrusted, allow_hammer=allow_hammer_tactics
                )
                if tac_hit is not None:
                    findings.append((tac_hit[0], tac_hit[1], ln, f"{tac.kind}:{tac.name}"))
            if untrusted and "Lean.Parser.Command.openRenaming" in cmd.all_kinds:
                findings.append(
                    ("FORBIDDEN_COMMAND", "command", ln, "Lean.Parser.Command.openRenaming")
                )
            if file_has_forbidden_inst_class and any(
                k in _LOCAL_INST_KINDS for k in cmd.all_kinds
            ):
                findings.append(("FORBIDDEN_INSTANCE", "instance", ln, "local_instance"))

        for kind in cmd.all_kinds:
            g_hit = FORBIDDEN_GLOBAL_KIND_RULES.get(kind)
            if g_hit is not None:
                findings.append((g_hit[0], g_hit[1], ln, kind))
            elif is_quoted_or_syntax_kind(kind):
                findings.append(("FORBIDDEN_QUOTED_NAME", "quoted_name", ln, kind))
            elif untrusted and kind in _DERIVING_KINDS:
                findings.append(("FORBIDDEN_DERIVING", "deriving", ln, kind))
            elif any(s in kind for s in FORBIDDEN_KIND_SUBSTRINGS):
                findings.append(("FORBIDDEN_META_SYNTAX", "meta_syntax", ln, kind))
        for ident in cmd.idents:
            for rule, desc in _classify_ident(ident, untrusted=untrusted):
                findings.append((rule, desc, ln, ident))
        for kind in cmd.term_kinds:
            if kind not in ALLOWED_TERM_KINDS and kind not in cmd.mixfix_kinds:
                findings.append(("FORBIDDEN_TERM_SYNTAX", "term_syntax", ln, kind))

    return tuple(dict.fromkeys(findings))
