"""Multi-catalog Problem-to-Solver Auto-Encoders preserving source identity & scope claims."""

from __future__ import annotations

from math_engine.encoders.binding_verify import (
    validate_encoded_job_binding,
)
from math_engine.encoders.catalog_encoders import (
    build_arxiv_encoder,
    build_conjectures_io_encoder,
    build_erdos_encoder,
    build_formal_conjectures_encoder,
    build_opg_encoder,
)
from math_engine.encoders.env_closure import (
    DEFAULT_UPSTREAM_FC_ENV_DIR,
    compute_upstream_env_closure_sha256,
    discover_upstream_lean_library_paths,
    resolve_upstream_env_revision,
)
from math_engine.encoders.equiv_replay import (
    replay_source_equivalence_check,
)
from math_engine.encoders.fc_source import (
    StructuredEquivSpec,
    derive_expected_statement_and_equiv_spec,
)
from math_engine.encoders.formal_conjectures_lock import (
    build_verified_formal_conjecture_lock,
)
from math_engine.encoders.models import (
    ENCODER_SCHEMA_VERSION,
    EncodedBatchManifest,
    EncodedSolverJob,
    EncoderContext,
    EncodingStrategy,
    ImplicationDirection,
    LeanLockBinding,
    LeanLockBindingCatalog,
    OriginalStatementContract,
    PinnedSourceIdentity,
    ProblemEncoderPlugin,
    ReductionScope,
    SourceEquivalenceReceipt,
    VerifiedFormalSource,
    make_unsupported_job,
    pinned_source_from_problem,
)
from math_engine.encoders.registry import (
    EncoderRegistry,
    build_default_encoder_registry,
    build_encoder_context_from_paths,
    encode_ranked_queue,
    load_lean_lock_bindings,
    load_verified_sources_from_locks,
    load_verified_sources_from_preparation,
    write_encoded_manifest,
    write_lean_lock_bindings,
)

__all__ = [
    "DEFAULT_UPSTREAM_FC_ENV_DIR",
    "ENCODER_SCHEMA_VERSION",
    "EncodedBatchManifest",
    "EncodedSolverJob",
    "EncoderContext",
    "EncoderRegistry",
    "EncodingStrategy",
    "ImplicationDirection",
    "LeanLockBinding",
    "LeanLockBindingCatalog",
    "OriginalStatementContract",
    "PinnedSourceIdentity",
    "ProblemEncoderPlugin",
    "ReductionScope",
    "SourceEquivalenceReceipt",
    "StructuredEquivSpec",
    "VerifiedFormalSource",
    "build_arxiv_encoder",
    "build_conjectures_io_encoder",
    "build_default_encoder_registry",
    "build_encoder_context_from_paths",
    "build_erdos_encoder",
    "build_formal_conjectures_encoder",
    "build_opg_encoder",
    "build_verified_formal_conjecture_lock",
    "compute_upstream_env_closure_sha256",
    "derive_expected_statement_and_equiv_spec",
    "discover_upstream_lean_library_paths",
    "encode_ranked_queue",
    "load_lean_lock_bindings",
    "load_verified_sources_from_locks",
    "load_verified_sources_from_preparation",
    "make_unsupported_job",
    "pinned_source_from_problem",
    "replay_source_equivalence_check",
    "resolve_upstream_env_revision",
    "validate_encoded_job_binding",
    "write_encoded_manifest",
    "write_lean_lock_bindings",
]
