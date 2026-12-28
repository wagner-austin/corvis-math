"""Typed AST dataclasses and static command/modifier/kind policy tables for Lean parser gate."""

from __future__ import annotations

import hashlib
from dataclasses import dataclass
from typing import Final, Literal, Self

from pydantic import BaseModel, ConfigDict, Field, model_validator

__all__ = [
    "ALLOWED_MODIFIERS",
    "ALLOWED_UNTRUSTED_ATTRIBUTES",
    "CORE_EXTRA_CMD_KINDS",
    "CORE_EXTRA_DECL_KINDS",
    "CORE_SAFE_ATTR_NAMES",
    "FORBIDDEN_GLOBAL_KIND_RULES",
    "FORBIDDEN_KIND_SUBSTRINGS",
    "META_ELAB_CMD_KINDS",
    "META_EXEC_CMD_KINDS",
    "UNTRUSTED_CMD_KINDS",
    "UNTRUSTED_DECL_KINDS",
    "GatePolicy",
    "LockedLeanSource",
    "ParsedAttr",
    "ParsedCommand",
    "ParsedConfigFlag",
    "ParsedLeanSyntax",
    "ParsedTactic",
]

GatePolicy = Literal["core", "untrusted", "term", "signature", "source_survey"]


class LockedLeanSource(BaseModel):
    """Exact locked module bytes supplied explicitly to a parser request."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    module: str = Field(min_length=1)
    source: str
    sha256: str = Field(pattern=r"^[0-9a-f]{64}$")

    @model_validator(mode="after")
    def verify_source_hash(self) -> Self:
        """A claimed lock digest must match the bytes the parser will read."""
        if hashlib.sha256(self.source.encode("utf-8")).hexdigest() != self.sha256:
            raise ValueError("Locked Lean source hash mismatch")
        return self


ALLOWED_UNTRUSTED_ATTRIBUTES: Final[frozenset[str]] = frozenset({"simp", "reducible"})

UNTRUSTED_CMD_KINDS: Final[frozenset[str]] = frozenset(
    {
        "Lean.Parser.Command.declaration",
        "lemma",
        "Lean.Parser.Command.namespace",
        "Lean.Parser.Command.end",
        "Lean.Parser.Command.section",
        "Lean.Parser.Command.open",
        "Lean.Parser.Command.variable",
        "Lean.Parser.Command.noncomputable",
        "Lean.Parser.Command.moduleDoc",
        "Lean.Parser.Command.attribute",
        "Lean.Parser.Command.set_option",
    }
)
CORE_EXTRA_CMD_KINDS: Final[frozenset[str]] = frozenset(
    {
        "Lean.Parser.Command.universe",
        "Lean.Parser.Command.mixfix",
        "Lean.Parser.Command.notation",
        "Lean.Parser.Command.syntaxAbbrev",
        "Lean.Parser.Command.export",
        "Lean.Parser.Command.openOnly",
        "Lean.Parser.Command.openHiding",
        "Lean.Parser.Command.openRenaming",
    }
)
UNTRUSTED_DECL_KINDS: Final[frozenset[str]] = frozenset(
    {
        "Lean.Parser.Command.theorem",
        "Lean.Parser.Command.definition",
        "Lean.Parser.Command.example",
        "Lean.Parser.Command.abbrev",
        "lemma",
    }
)
CORE_EXTRA_DECL_KINDS: Final[frozenset[str]] = frozenset(
    {
        "Lean.Parser.Command.structure",
        "Lean.Parser.Command.inductive",
        "Lean.Parser.Command.classInductive",
        "Lean.Parser.Command.instance",
        "Lean.Parser.Command.opaque",
    }
)
ALLOWED_MODIFIERS: Final[frozenset[str]] = frozenset(
    {
        "Lean.Parser.Command.docComment",
        "Lean.Parser.Term.attributes",
        "Lean.Parser.Command.private",
        "Lean.Parser.Command.protected",
        "Lean.Parser.Command.noncomputable",
        "Lean.Parser.Command.public",
    }
)
CORE_SAFE_ATTR_NAMES: Final[frozenset[str]] = frozenset(
    {
        "simp", "reducible", "irreducible", "semireducible", "expose", "ext",
        "coe", "inline", "instance", "default_instance", "instance_reducible",
        "norm_cast", "measurability", "fun_prop", "category", "AMS", "gcongr",
        "deprecated", "inherit_doc", "pp_dot",
    }
)
META_EXEC_CMD_KINDS: Final[frozenset[str]] = frozenset(
    {
        "Lean.Parser.Command.eval",
        "Lean.Parser.Command.runCmd",
        "Lean.runCmd",
        "Lean.Parser.Command.runElab",
        "Lean.runElab",
        "Lean.Parser.Command.reduce",
    }
)
META_ELAB_CMD_KINDS: Final[frozenset[str]] = frozenset(
    {
        "Lean.Parser.Command.elab",
        "Lean.Parser.Command.elab_rules",
        "Lean.Parser.Command.macro",
        "Lean.Parser.Command.macro_rules",
        "Lean.Parser.Command.syntax",
        "Lean.Parser.Command.declare_syntax_cat",
        "Lean.Parser.Command.initialize",
        "Lean.Parser.Command.builtin_initialize",
    }
)
FORBIDDEN_GLOBAL_KIND_RULES: Final[dict[str, tuple[str, str]]] = {
    "Lean.byElab": ("FORBIDDEN_META_ELAB", "by_elab"),
    "Mathlib.Meta.eval_expr": ("FORBIDDEN_META_EXEC", "eval%"),
    "Lean.Parser.Term.sorry": ("FORBIDDEN_SORRY", "sorry"),
    "Lean.Parser.Tactic.tacticSorry": ("FORBIDDEN_SORRY", "sorry"),
    "Lean.Parser.Tactic.Grind.sorry": ("FORBIDDEN_SORRY", "sorry"),
    "Lean.Parser.Tactic.Grind.grindSeq": ("FORBIDDEN_TACTIC", "grind_interactive"),
    "Lean.Parser.Tactic.tacticAdmit": ("FORBIDDEN_ADMIT", "admit"),
    "Lean.Parser.Tactic.tacticNative_decide": ("FORBIDDEN_NATIVE_DECIDE", "native_decide"),
    "Lean.Parser.Tactic.nativeDecide": ("FORBIDDEN_NATIVE_DECIDE", "native_decide"),
    "Lean.Parser.Tactic.decideCbv": ("FORBIDDEN_NATIVE_DECIDE", "native_decide"),
    "Lean.Parser.Tactic.decide_cbv": ("FORBIDDEN_NATIVE_DECIDE", "native_decide"),
    "Lean.Parser.Tactic.bvDecide": ("FORBIDDEN_NATIVE_DECIDE", "bv_decide"),
    "Lean.Parser.Tactic.bvDecideMacro": ("FORBIDDEN_NATIVE_DECIDE", "bv_decide"),
    "Lean.Parser.Tactic.bvCheck": ("FORBIDDEN_META_EXEC", "bv_check"),
    "Lean.Parser.Tactic.runTac": ("FORBIDDEN_META_EXEC", "run_tac"),
    "Lean.Parser.Tactic.evalTactic": ("FORBIDDEN_META_EXEC", "eval_tactic"),
    "Mathlib.Tactic.Conv.convRun_conv_": ("FORBIDDEN_META_EXEC", "run_conv"),
    "Lean.Parser.Term.do": ("FORBIDDEN_META_EXEC", "do"),
    "Lean.Parser.Term.dbgTrace": ("FORBIDDEN_META_EXEC", "dbg_trace"),
    "Lean.Parser.Tactic.dbgTrace": ("FORBIDDEN_META_EXEC", "dbg_trace"),
    "Lean.Parser.Term.idbg": ("FORBIDDEN_META_EXEC", "idbg"),
    "Lean.termM!_": ("FORBIDDEN_LEAN_META", "m!"),
    "termPrintln!__": ("FORBIDDEN_IO_OR_SYSTEM", "println!"),
    "Lean.Parser.Term.panic": ("FORBIDDEN_IO_OR_SYSTEM", "panic!"),
    "Lean.Parser.Term.assert": ("FORBIDDEN_IO_OR_SYSTEM", "assert!"),
    "Aesop.Frontend.Parser.addRules": ("FORBIDDEN_META_ELAB", "add_aesop_rules"),
    "Aesop.Frontend.Parser.eraseRules": ("FORBIDDEN_META_ELAB", "erase_aesop_rules"),
}
FORBIDDEN_KIND_SUBSTRINGS: Final[tuple[str, ...]] = (
    "byElab", "eval_expr", "simproc", "Simproc", "Command.registerSimpAttr",
    "runTac", "runCmd", "runElab", "evalTactic", "convRun_conv", "dbgTrace", "eraseAttr",
    "doSeq", "doElem", "Println!", "Print!",
)


@dataclass(frozen=True)
class ParsedAttr:
    kind: str
    name: str
    text: str


@dataclass(frozen=True)
class ParsedConfigFlag:
    key: str
    val: str


@dataclass(frozen=True)
class ParsedTactic:
    kind: str
    name: str
    subkinds: tuple[str, ...]
    text: str = ""
    has_do: bool = False
    config_flags: tuple[ParsedConfigFlag, ...] = ()

@dataclass(frozen=True)
class ParsedCommand:
    kind: str
    decl_kind: str
    modifiers: tuple[str, ...]
    attrs: tuple[ParsedAttr, ...]
    tactics: tuple[ParsedTactic, ...]
    all_kinds: tuple[str, ...]
    idents: tuple[str, ...]
    term_kinds: tuple[str, ...]
    mixfix_kinds: tuple[str, ...] = ()
    forbidden_scopes: tuple[str, ...] = ()
    text: str = ""
    line: int = 1
    set_options: tuple[str, ...] = ()
    decl_names: tuple[str, ...] = ()
    local_binders: tuple[str, ...] = ()
    has_open_in_config: bool = False


@dataclass(frozen=True)
class ParsedLeanSyntax:
    parse_errors: tuple[str, ...]
    imports: tuple[str, ...]
    commands: tuple[ParsedCommand, ...]
    header_kinds: tuple[str, ...] = ()
    locked_syntax: tuple[ParsedLeanSyntax, ...] = ()
