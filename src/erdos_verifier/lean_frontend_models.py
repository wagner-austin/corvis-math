"""Bound messages for one fresh, policy-audited Lean compilation."""

from __future__ import annotations

import hashlib
import json
from typing import Literal, Self

from pydantic import BaseModel, ConfigDict, Field, NonNegativeInt, model_validator

from erdos_verifier.lean_frontend_command import LeanSourceRole
from erdos_verifier.lean_survey_profile import validate_survey_options
from erdos_verifier.lean_syntax_payload import WireSyntax
from erdos_verifier.process_tree import (
    append_wall_clock_timeout_bytes as append_wall_clock_timeout_bytes,
)
from erdos_verifier.process_tree import (
    format_wall_clock_timeout as format_wall_clock_timeout,
)
from erdos_verifier.process_tree import (
    parse_wall_clock_timeout_seconds as parse_wall_clock_timeout_seconds,
)

_SIMPLE_IDENT_RE = r"^[A-Za-z_][A-Za-z0-9_']*$"


def signature_equiv_payload_sha256(
    *, header: str, context_commands: tuple[str, ...], decl_prefixes: tuple[str, ...],
    signature: str, canonical_name: str, universe_params: tuple[str, ...],
) -> str:
    """Deterministic SHA-256 binding every structured field of a signature equivalence request."""
    blob = json.dumps(
        {
            "canonical_name": canonical_name,
            "context_commands": list(context_commands),
            "decl_prefixes": list(decl_prefixes),
            "header": header,
            "signature": signature,
            "universe_params": list(universe_params),
        },
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
    )
    return hashlib.sha256(blob.encode("utf-8")).hexdigest()


class FrontendRequest(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    request_id: str = Field(pattern=r"^[0-9a-f]{32}$")
    module: str = Field(pattern=r"^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$")
    source: str
    source_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    role: LeanSourceRole
    output: str = Field(min_length=1)
    local_imports: tuple[str, ...]
    operation: Literal["compile", "advice"] = "compile"

    @model_validator(mode="after")
    def verify_hash(self) -> Self:
        if hashlib.sha256(self.source.encode()).hexdigest() != self.source_sha256:
            raise ValueError("Frontend source hash mismatch")
        return self


class SignatureEquivSpec(BaseModel):
    """Structured input for kernel signature-to-canonicalProp rfl verification (no axiom text)."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    header: str
    context_commands: tuple[str, ...] = ()
    decl_prefixes: tuple[str, ...] = ()
    signature: str = Field(min_length=1)
    canonical_name: str = Field(pattern=_SIMPLE_IDENT_RE)
    universe_params: tuple[str, ...] = ()

    @model_validator(mode="after")
    def validate_universe_params(self) -> Self:
        for param in self.universe_params:
            if not param or (not param[0].isalpha() and param[0] != "_"):
                raise ValueError(f"Invalid universe parameter: {param!r}")
            if any(not (ch.isalnum() or ch in "_'") for ch in param):
                raise ValueError(f"Invalid universe parameter: {param!r}")
        return self


class SignatureEquivRequest(BaseModel):
    """Fresh-process structured signature equivalence request sent to the native driver."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    request_id: str = Field(pattern=r"^[0-9a-f]{32}$")
    module: str = Field(pattern=r"^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$")
    header: str
    context_commands: tuple[str, ...]
    decl_prefixes: tuple[str, ...]
    signature: str = Field(min_length=1)
    canonical_name: str = Field(pattern=_SIMPLE_IDENT_RE)
    universe_params: tuple[str, ...]
    source_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    role: Literal["statement"] = "statement"
    local_imports: tuple[str, ...]
    operation: Literal["signature_equiv"] = "signature_equiv"

    @model_validator(mode="after")
    def verify_hash(self) -> Self:
        expected = signature_equiv_payload_sha256(
            header=self.header, context_commands=self.context_commands,
            decl_prefixes=self.decl_prefixes, signature=self.signature,
            canonical_name=self.canonical_name, universe_params=self.universe_params,
        )
        if expected != self.source_sha256:
            raise ValueError("Signature equivalence payload hash mismatch")
        return self


class SourceSurveyRequest(BaseModel):
    """Read-only public statement survey request with closed Lake option profile."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    request_id: str = Field(pattern=r"^[0-9a-f]{32}$")
    module: str = Field(pattern=r"^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$")
    source: str
    source_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    role: Literal["statement"] = "statement"
    local_imports: tuple[str, ...]
    survey_options: tuple[str, ...] = ()
    reuse_header: bool = False
    operation: Literal["source_survey"] = "source_survey"

    @model_validator(mode="after")
    def verify_hash_and_options(self) -> Self:
        if hashlib.sha256(self.source.encode()).hexdigest() != self.source_sha256:
            raise ValueError("Source survey hash mismatch")
        if validate_survey_options(self.survey_options) != self.survey_options:
            raise ValueError("Survey options must be canonically normalized")
        return self


class FrontendOptions(BaseModel):
    """Native driver constants, echoed on every event and retained with every compile."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    max_heartbeats: int = Field(gt=0)
    async_elaboration: bool
    trust_level: int = Field(ge=0, le=0)

    @model_validator(mode="after")
    def synchronous_only(self) -> Self:
        if self.async_elaboration:
            raise ValueError("Asynchronous elaboration cannot certify a proof")
        return self


class FrontendDiagnostic(BaseModel):
    """A native Lean message with its original source position and complete text."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    severity: Literal["information", "warning", "error"]
    kind: str
    line: int = Field(ge=1)
    column: int = Field(ge=0)
    message: str


class FrontendEvent(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    request_id: str
    module: str
    source_sha256: str
    role: LeanSourceRole
    index: int = Field(ge=0)
    phase: Literal[
        "header", "command", "signature", "done", "equal", "not_equal", "error", "refused"
    ]
    syntax: WireSyntax
    ast: str
    options: FrontendOptions
    command_heartbeats: tuple[NonNegativeInt, ...]
    out_of_budget: bool
    diagnostics: tuple[FrontendDiagnostic, ...]

    def check_binding(
        self, request: FrontendRequest | SignatureEquivRequest | SourceSurveyRequest, index: int
    ) -> None:
        if (
            self.request_id != request.request_id or self.module != request.module
            or self.source_sha256 != request.source_sha256 or self.role != request.role
            or self.index != index
        ):
            raise ValueError("Frontend event belongs to another request or command")


class FrontendApproval(BaseModel):
    """Echo the entire event, including its AST, rather than a collision-prone short key."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    approve: bool
    event: str


FrontendStatus = Literal[
    "passed", "advice", "refused", "invalid", "out_of_budget", "protocol_error"
]
BudgetLimitKind = Literal["wall_clock", "heartbeats"]


def format_budget_limit_detail(
    *,
    kind: BudgetLimitKind | None,
    seconds: float | None,
    heartbeats: int | None,
) -> str | None:
    """Render which budget limit ended a compile for human-readable failure messages."""
    if kind == "wall_clock":
        return f"wall_clock ({seconds:.3f}s)" if seconds is not None else "wall_clock"
    if kind == "heartbeats":
        return f"heartbeats ({heartbeats})" if heartbeats is not None else "heartbeats"
    return None


class FrontendResult(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    status: FrontendStatus
    options: FrontendOptions | None
    command_heartbeats: tuple[NonNegativeInt, ...]
    diagnostics: tuple[FrontendDiagnostic, ...]
    findings: tuple[tuple[str, str, int, str], ...]
    errors: tuple[str, ...]
    command_ast_sha256: tuple[str, ...]
    elapsed_seconds: float
    stdout: str
    stderr: str
    budget_limit_kind: BudgetLimitKind | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    budget_limit_seconds: float | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    budget_limit_heartbeats: int | None = Field(
        default=None, exclude_if=lambda v: v is None
    )

    @property
    def success(self) -> bool:
        return self.status == "passed"


SignatureEquivVerdict = Literal["equal", "not_equal", "refused"]


class SignatureEquivResult(BaseModel):
    """Dedicated result for structured signature equivalence; never a proof verdict."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    verdict: SignatureEquivVerdict
    reason: str
    options: FrontendOptions | None
    command_heartbeats: tuple[NonNegativeInt, ...]
    diagnostics: tuple[FrontendDiagnostic, ...]
    findings: tuple[tuple[str, str, int, str], ...]
    errors: tuple[str, ...]
    command_ast_sha256: tuple[str, ...]
    elapsed_seconds: float
    stdout: str
    stderr: str
    budget_limit_kind: BudgetLimitKind | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    budget_limit_seconds: float | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    budget_limit_heartbeats: int | None = Field(
        default=None, exclude_if=lambda v: v is None
    )


SourceSurveyVerdict = Literal["elaborated", "invalid", "refused", "out_of_budget", "protocol_error"]


class SourceSurveyResult(BaseModel):
    """Dedicated result for read-only public source surveys; never a proof verdict."""

    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    verdict: SourceSurveyVerdict
    incomplete: bool
    options: FrontendOptions | None
    survey_options: tuple[str, ...]
    command_heartbeats: tuple[NonNegativeInt, ...]
    diagnostics: tuple[FrontendDiagnostic, ...]
    findings: tuple[tuple[str, str, int, str], ...]
    errors: tuple[str, ...]
    command_ast_sha256: tuple[str, ...]
    elapsed_seconds: float
    stdout: str
    stderr: str
    budget_limit_kind: BudgetLimitKind | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    budget_limit_seconds: float | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    budget_limit_heartbeats: int | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
