"""Typed registry and batch manifest builder for multi-catalog Problem-to-Solver Auto-Encoders."""

from __future__ import annotations

import hashlib
from collections import Counter
from datetime import UTC, datetime
from pathlib import Path

from math_engine.catalog.models import (
    CatalogId,
    PublicProblemProjection,
    RankedCatalogQueue,
)
from math_engine.encoders.binding_verify import resolve_repo_path
from math_engine.encoders.catalog_encoders import (
    build_arxiv_encoder,
    build_conjectures_io_encoder,
    build_erdos_encoder,
    build_formal_conjectures_encoder,
    build_opg_encoder,
)
from math_engine.encoders.models import (
    ENCODER_SCHEMA_VERSION,
    EncodedBatchManifest,
    EncodedSolverJob,
    EncoderContext,
    EncodingStrategy,
    LeanLockBinding,
    LeanLockBindingCatalog,
    ProblemEncoderPlugin,
    SourceEquivalenceReceipt,
    VerifiedFormalSource,
    make_unsupported_job,
)
from math_engine.encoders.source_prepare_models import PreparationManifest


class EncoderRegistry:
    """Explicit registry mapping each CatalogId to one typed ProblemEncoderPlugin."""

    def __init__(self) -> None:
        self._by_catalog: dict[CatalogId, ProblemEncoderPlugin] = {}

    def register(self, plugin: ProblemEncoderPlugin) -> None:
        if plugin.catalog_id in self._by_catalog:
            raise ValueError(f"Duplicate encoder registered for catalog: {plugin.catalog_id.value}")
        self._by_catalog[plugin.catalog_id] = plugin

    def get(self, catalog_id: CatalogId) -> ProblemEncoderPlugin | None:
        return self._by_catalog.get(catalog_id)

    def catalog_ids(self) -> tuple[CatalogId, ...]:
        return tuple(sorted(self._by_catalog, key=lambda c: c.value))

    def encode(
        self,
        problem: PublicProblemProjection,
        *,
        context: EncoderContext | None = None,
    ) -> EncodedSolverJob:
        plugin = self._by_catalog.get(problem.catalog_id)
        if plugin is None:
            return make_unsupported_job(
                problem,
                encoder_id="unregistered_catalog_fallback",
                encoder_version=ENCODER_SCHEMA_VERSION,
                domain_description=f"Catalog {problem.catalog_id.value}",
                quantifier_structure="Unregistered catalog schema",
                reason=f"No ProblemEncoderPlugin registered for catalog {problem.catalog_id.value}",
            )
        return plugin.encode(problem, context=context)


def build_default_encoder_registry() -> EncoderRegistry:
    """Build the canonical 5-catalog Problem-to-Solver Auto-Encoder registry."""
    reg = EncoderRegistry()
    reg.register(build_erdos_encoder())
    reg.register(build_formal_conjectures_encoder())
    reg.register(build_conjectures_io_encoder())
    reg.register(build_opg_encoder())
    reg.register(build_arxiv_encoder())
    return reg


def load_lean_lock_bindings(path: Path) -> dict[str, LeanLockBinding]:
    """Strictly load a LeanLockBindingCatalog JSON file into a problem_key -> binding map."""
    catalog = LeanLockBindingCatalog.model_validate_json(path.read_text(encoding="utf-8"))
    result: dict[str, LeanLockBinding] = {}
    for binding in catalog.bindings:
        if binding.problem_key in result:
            raise ValueError(f"Duplicate LeanLockBinding for problem_key {binding.problem_key!r}")
        result[binding.problem_key] = binding
    return result


def write_lean_lock_bindings(bindings: tuple[LeanLockBinding, ...], out_path: Path) -> None:
    """Persist a LeanLockBindingCatalog as deterministic UTF-8 JSON."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    catalog = LeanLockBindingCatalog(bindings=bindings)
    out_path.write_text(catalog.model_dump_json(indent=2) + "\n", encoding="utf-8")


def _verified_regular_file_sha256(path: Path, *, expected_sha256: str, label: str) -> str:
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"{label} missing or symlinked: {path}")
    actual_sha = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual_sha != expected_sha256:
        raise ValueError(
            f"{label} SHA-256 mismatch for {path}: "
            f"expected={expected_sha256[:16]} actual={actual_sha[:16]}"
        )
    return actual_sha


def load_verified_sources_from_preparation(
    preparation_path: Path,
) -> dict[str, VerifiedFormalSource]:
    """Load hash-verified formal Lean captures from a canonical `preparation.json` manifest."""
    manifest = PreparationManifest.model_validate_json(preparation_path.read_text(encoding="utf-8"))
    capture_dir = preparation_path.parent / "capture"
    result: dict[str, VerifiedFormalSource] = {}
    for entry in manifest.entries:
        if entry.selection.lean.status_code != 200:
            continue
        capture_file = capture_dir / entry.selection.lean.body_file
        actual_sha = _verified_regular_file_sha256(
            capture_file,
            expected_sha256=entry.selection.lean.body_sha256,
            label=f"Captured Lean source for {entry.original.problem_key}",
        )
        resolved = str(capture_file.resolve())
        orig_key = entry.original.problem_key
        result[orig_key] = VerifiedFormalSource(
            problem_key=orig_key,
            source_declaration=entry.selection.declaration,
            source_raw_body_sha256=entry.original.raw_body_sha256,
            source_file_path=resolved,
            source_file_sha256=actual_sha,
            source_kind="preparation_capture",
            upstream_revision=manifest.upstream_revision,
        )
        if entry.formal is not None and entry.formal.problem_key not in result:
            formal_key = entry.formal.problem_key
            result[formal_key] = VerifiedFormalSource(
                problem_key=formal_key,
                source_declaration=entry.selection.declaration,
                source_raw_body_sha256=entry.formal.raw_body_sha256,
                source_file_path=resolved,
                source_file_sha256=actual_sha,
                source_kind="preparation_capture",
                upstream_revision=manifest.upstream_revision,
            )
    return result


def load_verified_sources_from_locks(
    locks: dict[str, LeanLockBinding],
    *,
    repo_root: Path | None = None,
) -> dict[str, VerifiedFormalSource]:
    """Load hash-verified retained upstream Lean sources from verified `LeanLockBinding` records.

    Reads the retained `UpstreamSource.lean` referenced by `source_equivalence_receipt.json`
    (never the generated `Statement.lean`), skipping locks that carry no retained upstream source
    (e.g., `manual_semantic_readback`) so valid Lean lock fallback is preserved.
    """
    result: dict[str, VerifiedFormalSource] = {}
    for key, binding in locks.items():
        lock_path = resolve_repo_path(binding.lock_path, repo_root)
        _verified_regular_file_sha256(
            lock_path,
            expected_sha256=binding.lock_sha256,
            label=f"StatementLock for {key}",
        )
        receipt_path = resolve_repo_path(binding.source_equivalence_receipt_path, repo_root)
        _verified_regular_file_sha256(
            receipt_path,
            expected_sha256=binding.source_equivalence_receipt_sha256,
            label=f"SourceEquivalenceReceipt for {key}",
        )
        eq_rec = SourceEquivalenceReceipt.model_validate_json(
            receipt_path.read_text(encoding="utf-8")
        )
        if (
            eq_rec.problem_key != key
            or eq_rec.source_raw_body_sha256 != binding.source_raw_body_sha256
            or eq_rec.source_declaration != binding.source_declaration
        ):
            raise ValueError(f"SourceEquivalenceReceipt metadata mismatch for {key}")
        if eq_rec.upstream_source_path is None:
            continue
        if (
            "/" in eq_rec.upstream_source_path
            or "\\" in eq_rec.upstream_source_path
            or ".." in eq_rec.upstream_source_path
        ):
            raise ValueError(
                f"SourceEquivalenceReceipt upstream_source_path must be a lock-dir filename: "
                f"{eq_rec.upstream_source_path!r}"
            )
        upstream_path = receipt_path.parent / eq_rec.upstream_source_path
        actual_sha = _verified_regular_file_sha256(
            upstream_path,
            expected_sha256=binding.source_raw_body_sha256,
            label=f"Retained UpstreamSource for {key}",
        )
        result[key] = VerifiedFormalSource(
            problem_key=key,
            source_declaration=binding.source_declaration,
            source_raw_body_sha256=binding.source_raw_body_sha256,
            source_file_path=str(upstream_path.resolve()),
            source_file_sha256=actual_sha,
            source_kind="statement_lock",
        )
    return result


def build_encoder_context_from_paths(
    *,
    lean_locks_path: Path | None = None,
    preparation_path: Path | None = None,
    encoding_strategy: EncodingStrategy = "lock_first",
    max_finite_order: int = 4,
    atp_slice_seconds: float = 2.0,
    dissociated_set_size: int = 8,
    dissociated_box_max: int = 25,
    enable_premise_retrieval: bool = False,
    max_retrieved_premises: int = 12,
    repo_root: Path | None = None,
) -> EncoderContext:
    """Build a verified `EncoderContext` from optional `lean_locks.json` and `preparation.json`."""
    locks = load_lean_lock_bindings(lean_locks_path) if lean_locks_path is not None else {}
    verified: dict[str, VerifiedFormalSource] = (
        load_verified_sources_from_preparation(preparation_path)
        if preparation_path is not None
        else {}
    )
    if locks:
        for key, source in load_verified_sources_from_locks(locks, repo_root=repo_root).items():
            verified.setdefault(key, source)
    return EncoderContext(
        max_finite_order=max_finite_order,
        atp_slice_seconds=atp_slice_seconds,
        lean_locks=locks,
        verified_sources=verified,
        encoding_strategy=encoding_strategy,
        dissociated_set_size=dissociated_set_size,
        dissociated_box_max=dissociated_box_max,
        enable_premise_retrieval=enable_premise_retrieval,
        max_retrieved_premises=max_retrieved_premises,
    )


def encode_ranked_queue(
    queue: RankedCatalogQueue,
    *,
    limit: int,
    excluded_problem_keys: tuple[str, ...] = (),
    calibration_problem_keys: tuple[str, ...] = (),
    registry: EncoderRegistry | None = None,
    context: EncoderContext | None = None,
) -> EncodedBatchManifest:
    """Translate top-N non-excluded problems from RankedCatalogQueue into an auditable manifest."""
    active_reg = registry if registry is not None else build_default_encoder_registry()
    excluded_set = frozenset(excluded_problem_keys)
    selected = tuple(e for e in queue.entries if e.problem.problem_key not in excluded_set)[:limit]
    jobs = tuple(
        active_reg.encode(entry.problem, context=context).model_copy(
            update={
                "route_template_id": entry.route_template_id,
                "fallback_families": entry.fallback_families,
            }
        )
        for entry in selected
    )
    supported_count = sum(1 for j in jobs if j.supported)
    unique_keys = len({j.source.problem_key for j in jobs})
    per_cat = dict(sorted(Counter(j.source.catalog_id.value for j in jobs).items()))
    per_cat_exec = dict(
        sorted(Counter(j.source.catalog_id.value for j in jobs if j.supported).items())
    )
    per_solver = dict(
        sorted(Counter(j.solver_id for j in jobs if j.solver_id is not None).items())
    )
    per_scope = dict(
        sorted(Counter(j.statement_contract.reduction_scope.value for j in jobs).items())
    )
    return EncodedBatchManifest(
        queue_sha256=queue.queue_sha256,
        calibration_profile_id=queue.calibration_profile_id,
        calibration_profile_sha256=queue.calibration_profile_sha256,
        generated_utc=datetime.now(UTC).isoformat(),
        excluded_problem_keys=excluded_problem_keys,
        calibration_problem_keys=calibration_problem_keys,
        total_considered=len(jobs),
        unique_problem_keys=unique_keys,
        supported_count=supported_count,
        unsupported_count=len(jobs) - supported_count,
        per_catalog_counts=per_cat,
        per_catalog_executable_counts=per_cat_exec,
        per_solver_counts=per_solver,
        per_reduction_scope_counts=per_scope,
        jobs=jobs,
    )


def write_encoded_manifest(manifest: EncodedBatchManifest, out_path: Path) -> None:
    """Persist an EncodedBatchManifest as deterministic UTF-8 JSON."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(manifest.model_dump_json(indent=2) + "\n", encoding="utf-8")
