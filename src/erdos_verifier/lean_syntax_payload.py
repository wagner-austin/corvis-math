"""Strict wire decoder shared by syntax inspection and the audited native compiler."""

from __future__ import annotations

from pydantic import BaseModel, ConfigDict, Field

from erdos_verifier.lean_parser_models import (
    ParsedAttr,
    ParsedCommand,
    ParsedConfigFlag,
    ParsedLeanSyntax,
    ParsedTactic,
)


class WireAttribute(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    kind: str
    name: str
    text: str


class WireConfigFlag(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    key: str
    val: str


class WireTactic(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    kind: str
    name: str
    subkinds: tuple[str, ...]
    text: str
    has_do: bool
    config_flags: tuple[WireConfigFlag, ...]

    def parsed(self) -> ParsedTactic:
        return ParsedTactic(
            self.kind, self.name, self.subkinds, self.text, self.has_do,
            tuple(ParsedConfigFlag(flag.key, flag.val) for flag in self.config_flags),
        )


class WireCommand(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    kind: str
    decl_kind: str
    modifiers: tuple[str, ...]
    attrs: tuple[WireAttribute, ...]
    tactics: tuple[WireTactic, ...]
    all_kinds: tuple[str, ...]
    idents: tuple[str, ...]
    term_kinds: tuple[str, ...]
    mixfix_kinds: tuple[str, ...]
    forbidden_scopes: tuple[str, ...]
    text: str
    line: int = Field(ge=1)
    set_options: tuple[str, ...]
    decl_names: tuple[str, ...]
    local_binders: tuple[str, ...]
    has_open_in_config: bool

    def parsed(self) -> ParsedCommand:
        return ParsedCommand(
            kind=self.kind, decl_kind=self.decl_kind, modifiers=self.modifiers,
            attrs=tuple(ParsedAttr(a.kind, a.name, a.text) for a in self.attrs),
            tactics=tuple(t.parsed() for t in self.tactics), all_kinds=self.all_kinds,
            idents=self.idents, term_kinds=self.term_kinds, mixfix_kinds=self.mixfix_kinds,
            forbidden_scopes=self.forbidden_scopes, text=self.text, line=self.line,
            set_options=self.set_options, decl_names=self.decl_names,
            local_binders=self.local_binders, has_open_in_config=self.has_open_in_config,
        )


class WireSyntax(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    parse_errors: tuple[str, ...]
    imports: tuple[str, ...]
    header_kinds: tuple[str, ...]
    commands: tuple[WireCommand, ...]
    locked_syntax: tuple[WireSyntax, ...]

    def parsed(self) -> ParsedLeanSyntax:
        return ParsedLeanSyntax(
            parse_errors=self.parse_errors, imports=self.imports,
            header_kinds=self.header_kinds,
            commands=tuple(command.parsed() for command in self.commands),
            locked_syntax=tuple(syntax.parsed() for syntax in self.locked_syntax),
        )
