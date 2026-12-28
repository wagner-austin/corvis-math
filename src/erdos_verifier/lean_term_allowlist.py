"""Reviewed term parser kinds for the pinned Lean and Mathlib environment.

Membership permits syntax inspection, not execution: global identifier, quotation,
configuration, tactic and command refusals still apply to every descendant.
"""

from pathlib import Path
from typing import Final, Literal, Self

from pydantic import BaseModel, ConfigDict, model_validator


class ReviewedTermKind(BaseModel):
    """A pinned declaration and the review basis for its grammar registration."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    kind: str
    source: str
    module: str
    line: int
    end_line: int
    declaration_sha256: str
    classification: Literal[
        "notation",
        "structural_macro",
        "parser_combinator",
        "forbidden_elaborator",
        "core_term",
        "safe_elaborator",
        "quotation",
        "parser_auxiliary",
    ]
    reason: str


class PercentSpelling(BaseModel):
    """A named percent token declared in the pinned source closure."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    value: str
    source: str
    line: int


class ScopedSyntax(BaseModel):
    """Scoped grammar declaration from the complete pinned Mathlib environment."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    scope: str
    kind: str
    module: str
    line: int
    category: str
    tokens: tuple[str, ...]


class ReviewedScopedKind(BaseModel):
    """A source-bound decision for grammar that shares a token with the base parser."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    scope: str
    kind: str
    source: str
    module: str
    line: int
    end_line: int
    declaration_sha256: str
    classification: Literal["declarative", "structural macro", "own elaborator", "macro with code"]
    decision: Literal["admit", "refuse_scope"]
    reason: str


class TermKindInventory(BaseModel):
    """The existing parser contract plus explicitly reviewed extension declarations."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    reviewed: tuple[ReviewedTermKind, ...]
    percent_tokens: tuple[PercentSpelling, ...]
    scoped_syntax: tuple[ScopedSyntax, ...]
    scoped_review: tuple[ReviewedScopedKind, ...]

    @model_validator(mode="after")
    def unique_declarations(self) -> Self:
        """An ambiguous policy declaration refuses loading instead of choosing a side."""
        kinds = [entry.kind for entry in self.reviewed]
        tokens = [entry.value for entry in self.percent_tokens]
        scoped = [entry.kind for entry in self.scoped_review]
        if len(scoped) != len(set(scoped)):
            raise ValueError("Duplicate scoped review")
        if len(kinds) != len(set(kinds)) or len(tokens) != len(set(tokens)):
            raise ValueError("Duplicate term kind or percent spelling")
        return self


TERM_KIND_INVENTORY: Final[TermKindInventory] = TermKindInventory.model_validate_json(
    Path(__file__).with_name("lean_term_kinds.json").read_bytes()
)
ALLOWED_TERM_KINDS: Final[frozenset[str]] = frozenset(
    {entry.kind for entry in TERM_KIND_INVENTORY.reviewed
     if entry.classification not in {"forbidden_elaborator", "quotation"}}
    | {entry.kind for entry in TERM_KIND_INVENTORY.scoped_review if entry.decision == "admit"}
)
