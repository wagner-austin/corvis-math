from __future__ import annotations

import re
from typing import Final, Literal

from pydantic import BaseModel, Field, model_validator

from math_engine.exec_core.contracts import STRICT_CONFIG

STANDARD_LEAN_AXIOMS: Final[frozenset[str]] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)
ResultKind = Literal["search result", "kernel proof"]
GraphToolName = Literal["lrat_catcher", "leansms", "flag_algebras"]
RunPlace = Literal["fleet", "hpc3"]

_HEX40_RE: Final[re.Pattern[str]] = re.compile(r"^[0-9a-f]{40}$")
_DIGEST_RE: Final[re.Pattern[str]] = re.compile(r"^sha256:[0-9a-f]{64}$")
_STEP_NAME_RE: Final[re.Pattern[str]] = re.compile(r"^[a-z0-9][a-z0-9_.-]{0,127}$")
_AXIOM_RE: Final[re.Pattern[str]] = re.compile(r"^[A-Za-z0-9_.'-]+$")


def result_kind_of(*, exit_code: int, axioms: tuple[str, ...] | None) -> ResultKind:
    if exit_code == 0 and axioms is not None and frozenset(axioms) <= STANDARD_LEAN_AXIOMS:
        return "kernel proof"
    return "search result"


def parse_print_axioms(stdout: str, theorem_name: str) -> tuple[str, ...] | None:
    escaped = re.escape(theorem_name)
    no_ax = re.search(rf"'{escaped}' does not depend on any axioms\b", stdout)
    if no_ax is not None:
        return ()
    dep = re.search(rf"'{escaped}' depends on axioms:\s*\[([^\]]*)\]", stdout)
    if dep is None:
        return None
    raw = dep.group(1).strip()
    if not raw:
        return ()
    return tuple(item.strip() for item in raw.split(",") if item.strip())


class ToolStep(BaseModel):
    model_config = STRICT_CONFIG

    name: str = Field(pattern=_STEP_NAME_RE.pattern)
    exit_code: int
    wall_ms: float = Field(ge=0.0)
    peak_memory_mb: float = Field(ge=0.0)
    axioms: tuple[str, ...] | None
    expected: Literal["accepted", "refused"]
    result_kind: ResultKind

    @model_validator(mode="after")
    def _enforce_step_invariants(self) -> ToolStep:
        if self.axioms is not None:
            for axiom in self.axioms:
                if not _AXIOM_RE.fullmatch(axiom):
                    raise ValueError(f"Invalid Lean axiom identifier: {axiom!r}")
        derived = result_kind_of(exit_code=self.exit_code, axioms=self.axioms)
        if self.result_kind != derived:
            raise ValueError(
                f"result_kind={self.result_kind!r} does not match derived {derived!r}"
            )
        if self.expected == "accepted" and self.exit_code != 0:
            raise ValueError(
                f"accepted step {self.name!r} exited with non-zero code {self.exit_code}"
            )
        if self.expected == "refused" and self.exit_code == 0:
            raise ValueError(f"refused step {self.name!r} unexpectedly exited with code 0")
        return self


class GraphToolReceipt(BaseModel):
    model_config = STRICT_CONFIG

    tool: GraphToolName
    place: RunPlace
    upstream_commit: str = Field(pattern=_HEX40_RE.pattern)
    upstream_tree: str = Field(pattern=_HEX40_RE.pattern)
    spdx_license: str = Field(min_length=1)
    lean_version: str = Field(min_length=1)
    image_digest: str = Field(pattern=_DIGEST_RE.pattern)
    image_size_bytes: int = Field(gt=0)
    wall_ms: float = Field(ge=0.0)
    peak_memory_mb: float = Field(ge=0.0)
    steps: tuple[ToolStep, ...] = Field(min_length=1)
