"""Typed contracts for multi-catalog Problem-to-Solver Auto-Encoders.

Every `ReductionScope` emitted by an encoder is an auditable **encoder scope claim**, NEVER a
proof certificate. Certification comes strictly from independent trusted verifiers (dual-kernel
Lean 4.33.1 + leanchecker + nanoda_bin, drat-trim, exact FLINT/GMP, or exact witness evaluators).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import StrEnum
from typing import Literal, Protocol

from pydantic import BaseModel, Field, model_validator

from math_engine.catalog.models import (
    CatalogId,
    CatalogStatus,
    PublicProblemProjection,
    SolverFamily,
)
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.solvers.contracts import compute_payload_sha256

ENCODER_SCHEMA_VERSION = "1.0.0"


class RoutePolicyDispatchError(ValueError):
    """Typed fail-closed refusal when an arm override cannot encode a problem spec."""


ImplicationDirection = Literal[
    "exact_iff",
    "refutation_only",
    "bounded_obstruction_only",
    "none",
]


class ReductionScope(StrEnum):
    """Explicit epistemic scope claim of an automated problem-to-solver translation."""

    EXACT_EQUIVALENT = "exact_equivalent"
    FINITE_FALSIFICATION_REDUCTION = "finite_falsification_reduction"
    BOUNDED_OBSTRUCTION_CHECK = "bounded_obstruction_check"
    UNSUPPORTED = "unsupported"


class PinnedSourceIdentity(BaseModel):
    """Immutable upstream source identity preserved through encoding and batch dispatch."""

    model_config = STRICT_CONFIG

    problem_key: str = Field(min_length=1)
    catalog_id: CatalogId
    source_id: str = Field(min_length=1)
    source_url: str = Field(min_length=1)
    source_catalog_status: CatalogStatus
    raw_body_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    statement_part_id: str | None = None
    statement_locator: str | None = None
    lean_source_url: str | None = None
    lean_declaration: str | None = None
    arxiv_version: str | None = None


class OriginalStatementContract(BaseModel):
    """Verbatim source summary, domain, quantifiers, bounds, direction & scope claim."""

    model_config = STRICT_CONFIG

    original_summary: str = Field(min_length=1)
    canonical_target: str = Field(min_length=1)
    domain_description: str = Field(min_length=1)
    quantifier_structure: str = Field(min_length=1)
    parameter_bounds: str = Field(min_length=1)
    implication_direction: ImplicationDirection
    reduction_scope: ReductionScope
    mapping_justification: str = Field(min_length=1)
    reduction_disclosure: str = Field(min_length=1)


class EncodedSolverJob(BaseModel):
    """Auditable translation of one catalog problem into either an executable job or UNSUPPORTED."""

    model_config = STRICT_CONFIG

    encoder_id: str = Field(min_length=1)
    encoder_version: str = Field(default=ENCODER_SCHEMA_VERSION, min_length=1)
    source: PinnedSourceIdentity
    statement_contract: OriginalStatementContract
    supported: bool
    solver_id: str | None = None
    target_family: SolverFamily | None = None
    payload_json: str | None = None
    payload_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    unsupported_reason: str | None = None
    route_template_id: str | None = None
    fallback_families: tuple[SolverFamily, ...] = ()

    @model_validator(mode="after")
    def _validate_supported_invariants(self) -> EncodedSolverJob:
        if self.supported:
            if (
                self.solver_id is None
                or self.target_family is None
                or self.payload_json is None
                or self.payload_sha256 is None
            ):
                raise ValueError(
                    "supported=True requires solver_id, target_family, payload_json, payload_sha256"
                )
            if self.statement_contract.reduction_scope is ReductionScope.UNSUPPORTED:
                raise ValueError("supported=True cannot have reduction_scope=UNSUPPORTED")
            if self.statement_contract.implication_direction == "none":
                raise ValueError("supported=True cannot have implication_direction='none'")
            expected_sha = compute_payload_sha256(self.payload_json)
            if self.payload_sha256 != expected_sha:
                raise ValueError(
                    f"payload_sha256 mismatch: expected {expected_sha[:16]} "
                    f"got {self.payload_sha256[:16]}"
                )
        else:
            if self.statement_contract.reduction_scope is not ReductionScope.UNSUPPORTED:
                raise ValueError("supported=False must have reduction_scope=UNSUPPORTED")
            if self.statement_contract.implication_direction != "none":
                raise ValueError("supported=False must have implication_direction='none'")
            if not self.unsupported_reason:
                raise ValueError("supported=False requires non-empty unsupported_reason")
            if self.solver_id is not None or self.payload_json is not None:
                raise ValueError("supported=False must not carry solver_id or payload_json")
        return self


class EncodedBatchManifest(BaseModel):
    """Auditable manifest of encoded multi-catalog jobs persisted beside a batch screen."""

    model_config = STRICT_CONFIG

    schema_version: int = Field(default=1, ge=1)
    queue_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    calibration_profile_id: str | None = None
    calibration_profile_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    generated_utc: str = Field(min_length=1)
    excluded_problem_keys: tuple[str, ...] = ()
    calibration_problem_keys: tuple[str, ...] = ()
    total_considered: int = Field(ge=0)
    unique_problem_keys: int = Field(ge=0)
    supported_count: int = Field(ge=0)
    unsupported_count: int = Field(ge=0)
    per_catalog_counts: dict[str, int] = Field(default_factory=dict)
    per_catalog_executable_counts: dict[str, int] = Field(default_factory=dict)
    per_solver_counts: dict[str, int] = Field(default_factory=dict)
    per_reduction_scope_counts: dict[str, int] = Field(default_factory=dict)
    jobs: tuple[EncodedSolverJob, ...] = ()


class SourceEquivalenceReceipt(BaseModel):
    """Immutable hash-bound evidence linking an upstream formal statement to a sealed lock."""

    model_config = STRICT_CONFIG

    schema_version: int = Field(default=1, ge=1)
    evidence_kind: Literal["kernel_upstream_env_rfl", "manual_semantic_readback"]
    problem_key: str = Field(min_length=1)
    source_declaration: str = Field(min_length=1)
    source_url: str = Field(min_length=1)
    source_raw_body_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    encoder_id: str = Field(min_length=1)
    encoder_version: str = Field(min_length=1)
    upstream_has_module_header: bool = False
    upstream_imports: tuple[str, ...] = ()
    upstream_env_dir: str = Field(min_length=1)
    upstream_env_revision: str = Field(min_length=1)
    upstream_env_closure_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    statement_lock_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    statement_file_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    lock_closure_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    upstream_source_path: str | None = None
    equiv_check_lean_path: str | None = None
    equiv_check_lean_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    equiv_check_spec_path: str | None = None
    equiv_check_spec_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    readback_reviewer: str | None = None
    readback_audit_path: str | None = None
    readback_audit_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    lean_toolchain: str = Field(min_length=1)
    prep_budget_seconds: float = Field(gt=0.0)
    prep_wall_ms: float = Field(ge=0.0)

    @model_validator(mode="after")
    def _validate_evidence_fields(self) -> SourceEquivalenceReceipt:
        if self.evidence_kind == "kernel_upstream_env_rfl":
            if self.schema_version == 1:
                if (
                    not self.upstream_source_path
                    or not self.equiv_check_lean_path
                    or self.equiv_check_lean_sha256 is None
                ):
                    raise ValueError(
                        "kernel_upstream_env_rfl schema v1 requires upstream_source_path, "
                        "equiv_check_lean_path, and equiv_check_lean_sha256"
                    )
                if (
                    self.equiv_check_spec_path is not None
                    or self.equiv_check_spec_sha256 is not None
                ):
                    raise ValueError(
                        "kernel_upstream_env_rfl schema v1 forbids equiv_check_spec fields"
                    )
            elif self.schema_version == 2:
                if (
                    not self.upstream_source_path
                    or not self.equiv_check_spec_path
                    or self.equiv_check_spec_sha256 is None
                ):
                    raise ValueError(
                        "kernel_upstream_env_rfl schema v2 requires upstream_source_path, "
                        "equiv_check_spec_path, and equiv_check_spec_sha256"
                    )
                if (
                    self.equiv_check_lean_path is not None
                    or self.equiv_check_lean_sha256 is not None
                ):
                    raise ValueError(
                        "kernel_upstream_env_rfl schema v2 forbids equiv_check_lean fields"
                    )
            else:
                raise ValueError(
                    f"Unsupported SourceEquivalenceReceipt schema_version={self.schema_version}"
                )
        else:
            if (
                not self.readback_reviewer
                or not self.readback_audit_path
                or self.readback_audit_sha256 is None
            ):
                raise ValueError(
                    "manual_semantic_readback requires readback_reviewer, "
                    "readback_audit_path, and readback_audit_sha256"
                )
            norm = self.readback_audit_path.replace("\\", "/")
            if not norm.startswith("audit/") or ".." in norm.split("/"):
                raise ValueError(
                    "manual_semantic_readback readback_audit_path must be a relative path "
                    "under 'audit/' with no parent traversal"
                )
        return self


class LeanLockBinding(BaseModel):
    """Verified local StatementLock context bound to exact upstream source & equivalence proof."""

    model_config = STRICT_CONFIG

    problem_key: str = Field(min_length=1)
    lock_path: str = Field(min_length=1)
    statement_root: str = Field(min_length=1)
    proof_module: str = Field(min_length=1)
    proof_declaration: str = Field(min_length=1)
    initial_proof_source: str = Field(min_length=1)
    source_raw_body_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    lock_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    source_declaration: str = Field(min_length=1)
    source_equivalence_receipt_path: str = Field(min_length=1)
    source_equivalence_receipt_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    prep_budget_seconds: float | None = Field(default=None, gt=0.0)
    prep_wall_ms: float | None = Field(default=None, ge=0.0)
    lean_base_dir: str = Field(default="/opt/erdos-lean", min_length=1)
    max_iterations: int = Field(ge=1, le=20, default=3)
    tactic_ladder: tuple[str, ...] = ("rfl", "trivial", "decide", "omega", "simp", "grind")
    excluded_premises: tuple[str, ...] = Field(default=(), exclude_if=lambda v: not v)
    retrieval_extra_imports: tuple[str, ...] = Field(default=(), exclude_if=lambda v: not v)


class LeanLockBindingCatalog(BaseModel):
    """Serializable collection of verified LeanLockBindings for CLI/container handoff."""

    model_config = STRICT_CONFIG

    schema_version: int = Field(default=1, ge=1)
    bindings: tuple[LeanLockBinding, ...] = ()


EncodingStrategy = Literal["lock_first", "finite_first", "finite_only"]


class VerifiedFormalSource(BaseModel):
    """Hash-bound verified formal Lean source linked to a catalog entry (never a proof)."""

    model_config = STRICT_CONFIG

    problem_key: str = Field(min_length=1)
    source_declaration: str = Field(min_length=1)
    source_raw_body_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    source_file_path: str = Field(min_length=1)
    source_file_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    source_kind: Literal["preparation_capture", "statement_lock"]
    upstream_revision: str | None = None
    requires_semantic_readback: Literal[True] = True
    certifies_mathematics: Literal[False] = False
    certifies_novelty: Literal[False] = False


@dataclass(frozen=True)
class EncoderContext:
    """Optional typed configuration passed into ProblemEncoderPlugins."""

    max_finite_order: int = 4
    atp_slice_seconds: float = 2.0
    lean_locks: dict[str, LeanLockBinding] = field(default_factory=dict)
    verified_sources: dict[str, VerifiedFormalSource] = field(default_factory=dict)
    encoding_strategy: EncodingStrategy = "lock_first"
    tihany_vertices: int = 7
    strong_edge_colors: int = 4
    dissociated_set_size: int = 8
    dissociated_box_max: int = 25
    monotone_ap_n: int = 10
    monotone_ap_k: int = 4
    enable_premise_retrieval: bool = False
    max_retrieved_premises: int = 12
    preferred_arm_id: str | None = None


class ProblemEncoderPlugin(Protocol):
    """Strict protocol for catalog-specific Problem-to-Solver Auto-Encoders."""

    @property
    def catalog_id(self) -> CatalogId: ...

    @property
    def encoder_id(self) -> str: ...

    @property
    def encoder_version(self) -> str: ...

    def encode(
        self,
        problem: PublicProblemProjection,
        *,
        context: EncoderContext | None = None,
    ) -> EncodedSolverJob: ...


def pinned_source_from_problem(problem: PublicProblemProjection) -> PinnedSourceIdentity:
    """Extract immutable upstream provenance from a catalog PublicProblemProjection."""
    return PinnedSourceIdentity(
        problem_key=problem.problem_key,
        catalog_id=problem.catalog_id,
        source_id=problem.source_id,
        source_url=problem.source_url,
        source_catalog_status=problem.catalog_status,
        raw_body_sha256=problem.raw_body_sha256,
        statement_part_id=problem.statement_part_id,
        statement_locator=problem.statement_locator,
        lean_source_url=problem.lean_source_url,
        lean_declaration=problem.lean_declaration,
        arxiv_version=problem.arxiv_version,
    )


def make_unsupported_job(
    problem: PublicProblemProjection,
    *,
    encoder_id: str,
    encoder_version: str = ENCODER_SCHEMA_VERSION,
    domain_description: str,
    quantifier_structure: str,
    reason: str,
) -> EncodedSolverJob:
    """Construct an honest UNSUPPORTED EncodedSolverJob preserving full source provenance."""
    return EncodedSolverJob(
        encoder_id=encoder_id,
        encoder_version=encoder_version,
        source=pinned_source_from_problem(problem),
        statement_contract=OriginalStatementContract(
            original_summary=problem.statement_summary,
            canonical_target=f"UNENCODED:{problem.problem_key}",
            domain_description=domain_description,
            quantifier_structure=quantifier_structure,
            parameter_bounds="none (unsupported)",
            implication_direction="none",
            reduction_scope=ReductionScope.UNSUPPORTED,
            mapping_justification=f"Fail-closed refusal: {reason}",
            reduction_disclosure=(
                f"Encoder scope claim = UNSUPPORTED ({reason}). No solver payload emitted; "
                "requires semantic readback or verified local lock before automated dispatch."
            ),
        ),
        supported=False,
        unsupported_reason=reason,
    )
