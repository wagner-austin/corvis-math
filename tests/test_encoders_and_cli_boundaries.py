"""Unit boundary tests for catalogs, ranked queues, and formal/structured encoders."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest
from pydantic import ValidationError

from math_engine.catalog.models import (
    CatalogId,
    RankedCatalogQueue,
    compute_queue_sha256,
)
from math_engine.catalog.pipeline import (
    RankedQueueRefusalError,
    load_ranked_queue,
    write_ranked_queue,
)
from math_engine.encoders.family_encoders import encode_verified_formal_family
from math_engine.encoders.formal_signature import (
    _CANONICAL_ERDOS_149_SIG,
    _CANONICAL_ERDOS_195_DEF_ANSWER,
    _CANONICAL_ERDOS_195_SIG,
    _CANONICAL_ERDOS_628_SIG,
    _CANONICAL_ERDOS_963_POSITIVE_SIG,
    extract_declared_signature,
)
from math_engine.encoders.models import (
    EncoderContext,
    LeanLockBinding,
    RoutePolicyDispatchError,
    SourceEquivalenceReceipt,
    VerifiedFormalSource,
)
from math_engine.encoders.registry import load_lean_lock_bindings, write_lean_lock_bindings
from math_engine.encoders.structured_blocks import try_embedded_json_reductions
from math_engine.solvers.graph_nauty_verify import GraphNautySpec
from math_engine.solvers.graph_sms_encoding import SmsGraphSpec
from tests.fc_fixtures import _proj, _ranked_entry

HEX64_A = "a" * 64
HEX64_B = "b" * 64


def test_ranked_queue_refusals(tmp_path: Path) -> None:
    """Queue loader refuses malformed schema and mismatched queue_sha256."""
    bad_schema = tmp_path / "bad_schema.json"
    bad_schema.write_text('{"not": "a queue"}', encoding="utf-8")
    with pytest.raises(RankedQueueRefusalError) as exc_schema:
        load_ranked_queue(bad_schema)
    assert exc_schema.value.code == "QUEUE_SCHEMA_UNSUPPORTED"

    entry = _ranked_entry(1, _proj("eq:1"))
    queue = RankedCatalogQueue(
        generated_utc="2026-12-20T00:00:00Z",
        catalogs_queried=(CatalogId.EQUATIONAL_THEORIES,),
        queue_sha256=compute_queue_sha256((entry,)),
        total_harvested=1,
        total_eligible_candidates=1,
        total_excluded=0,
        entries=(entry,),
    )
    q_path = tmp_path / "queue.json"
    write_ranked_queue(queue, q_path)
    raw = json.loads(q_path.read_text(encoding="utf-8"))
    raw["queue_sha256"] = HEX64_B
    q_path.write_text(json.dumps(raw), encoding="utf-8")
    with pytest.raises(RankedQueueRefusalError) as exc_sha:
        load_ranked_queue(q_path)
    assert exc_sha.value.code == "QUEUE_IDENTITY_MISMATCH"


def test_encoders_registry_signature_models_and_family_bounds(tmp_path: Path) -> None:
    """Duplicate bindings, signature namespace/boundary parsing, receipts, and family bounds."""
    binding = LeanLockBinding(
        problem_key="fc:1",
        lock_path="StatementLock.json",
        statement_root=".",
        proof_module="Proof",
        proof_declaration="p1",
        initial_proof_source="theorem p1 : True := trivial\n",
        source_raw_body_sha256=HEX64_A,
        lock_sha256=HEX64_A,
        source_declaration="p1",
        source_equivalence_receipt_path="equiv.json",
        source_equivalence_receipt_sha256=HEX64_A,
    )
    bind_path = tmp_path / "bindings.json"
    write_lean_lock_bindings((binding, binding), bind_path)
    with pytest.raises(ValueError, match="Duplicate LeanLockBinding"):
        load_lean_lock_bindings(bind_path)

    src_text = (
        "namespace Demo\n"
        "def helper : Nat := 1\n"
        "theorem target : helper = 1 :=\n"
        "  rfl\n"
        "end Other\n"
        "end Demo\n"
        "theorem after_ns : True := trivial\n"
    )
    extracted = extract_declared_signature(src_text, "Demo.target")
    assert extracted is not None and len(extracted.referenced_defs) == 1
    assert extract_declared_signature("def unused : Nat := 0\ntheorem t : True := trivial\n", "t")

    with pytest.raises(ValidationError, match="kernel_upstream_env_rfl schema v1 requires"):
        SourceEquivalenceReceipt(
            problem_key="p1",
            source_url="https://example.test",
            source_raw_body_sha256=HEX64_A,
            source_declaration="d1",
            encoder_id="enc",
            encoder_version="1",
            upstream_env_dir=".",
            upstream_env_revision="rev1",
            evidence_kind="kernel_upstream_env_rfl",
            upstream_env_closure_sha256=HEX64_A,
            statement_lock_sha256=HEX64_A,
            statement_file_sha256=HEX64_A,
            lock_closure_sha256=HEX64_A,
            lean_toolchain="leanprover/lean4:v4.33.1",
            prep_budget_seconds=1.0,
            prep_wall_ms=1.0,
        )
    with pytest.raises(ValidationError, match="manual_semantic_readback requires"):
        SourceEquivalenceReceipt(
            problem_key="p1",
            source_url="https://example.test",
            source_raw_body_sha256=HEX64_A,
            source_declaration="d1",
            encoder_id="enc",
            encoder_version="1",
            upstream_env_dir=".",
            upstream_env_revision="rev1",
            evidence_kind="manual_semantic_readback",
            upstream_env_closure_sha256=HEX64_A,
            statement_lock_sha256=HEX64_A,
            statement_file_sha256=HEX64_A,
            lock_closure_sha256=HEX64_A,
            lean_toolchain="leanprover/lean4:v4.33.1",
            prep_budget_seconds=1.0,
            prep_wall_ms=1.0,
        )
    with pytest.raises(ValidationError, match="relative path under 'audit/'"):
        SourceEquivalenceReceipt(
            problem_key="p1",
            source_url="https://example.test",
            source_raw_body_sha256=HEX64_A,
            source_declaration="d1",
            encoder_id="enc",
            encoder_version="1",
            upstream_env_dir=".",
            upstream_env_revision="rev1",
            evidence_kind="manual_semantic_readback",
            upstream_env_closure_sha256=HEX64_A,
            statement_lock_sha256=HEX64_A,
            statement_file_sha256=HEX64_A,
            lock_closure_sha256=HEX64_A,
            readback_reviewer="codex",
            readback_audit_path="../outside.md",
            readback_audit_sha256=HEX64_A,
            lean_toolchain="leanprover/lean4:v4.33.1",
            prep_budget_seconds=1.0,
            prep_wall_ms=1.0,
        )

    def _verified(name: str, src: str) -> VerifiedFormalSource:
        p = tmp_path / f"{name}.lean"
        p.write_text(src, encoding="utf-8")
        return VerifiedFormalSource(
            problem_key=f"fc:{name}",
            source_file_path=str(p),
            source_file_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
            source_kind="statement_lock",
            source_raw_body_sha256=HEX64_A,
            source_declaration=name,
        )

    v628 = _verified("e628", f"theorem e628 {_CANONICAL_ERDOS_628_SIG} := sorry\n")
    out628 = encode_verified_formal_family(
        _proj("fc:e628"),
        encoder_id="enc",
        encoder_version="1",
        context=EncoderContext(verified_sources={"fc:e628": v628}, tihany_vertices=2),
    )
    assert out628 is not None and out628.integrity_failed is True
    out628_ok = encode_verified_formal_family(
        _proj("fc:e628"),
        encoder_id="enc",
        encoder_version="1",
        context=EncoderContext(verified_sources={"fc:e628": v628}, tihany_vertices=6),
    )
    assert out628_ok is not None and out628_ok.job.supported is True

    v149 = _verified("e149", f"theorem e149 {_CANONICAL_ERDOS_149_SIG} := sorry\n")
    out149 = encode_verified_formal_family(
        _proj("fc:e149"),
        encoder_id="enc",
        encoder_version="1",
        context=EncoderContext(verified_sources={"fc:e149": v149}, strong_edge_colors=5),
    )
    assert out149 is not None and out149.job.supported is True

    v963 = _verified("e963", f"theorem e963 {_CANONICAL_ERDOS_963_POSITIVE_SIG} := sorry\n")
    out963 = encode_verified_formal_family(
        _proj("fc:e963"),
        encoder_id="enc",
        encoder_version="1",
        context=EncoderContext(
            verified_sources={"fc:e963": v963}, dissociated_set_size=2, dissociated_box_max=10
        ),
    )
    assert out963 is not None and out963.integrity_failed is True
    out963_ok = encode_verified_formal_family(
        _proj("fc:e963"),
        encoder_id="enc",
        encoder_version="1",
        context=EncoderContext(
            verified_sources={"fc:e963": v963}, dissociated_set_size=3, dissociated_box_max=6
        ),
    )
    assert out963_ok is not None and out963_ok.job.supported is True

    v195 = _verified(
        "e195",
        f"{_CANONICAL_ERDOS_195_DEF_ANSWER}\ntheorem e195 {_CANONICAL_ERDOS_195_SIG} := sorry\n",
    )
    out195 = encode_verified_formal_family(
        _proj("fc:e195"),
        encoder_id="enc",
        encoder_version="1",
        context=EncoderContext(
            verified_sources={"fc:e195": v195}, monotone_ap_n=2, monotone_ap_k=3
        ),
    )
    assert out195 is not None and out195.integrity_failed is True
    out195_ok = encode_verified_formal_family(
        _proj("fc:e195"),
        encoder_id="enc",
        encoder_version="1",
        context=EncoderContext(
            verified_sources={"fc:e195": v195}, monotone_ap_n=5, monotone_ap_k=3
        ),
    )
    assert out195_ok is not None and out195_ok.job.supported is True


def test_catalog_equational_and_structured_block_encoder_arms() -> None:
    """Locked Lean arms, equational arms, and embedded JSON structured block parsing."""
    nauty_spec = GraphNautySpec(
        mode="chromatic_girth",
        vertices=5,
        min_girth=4,
        min_chromatic=3,
        class_coverage_justification="unit test graph coverage justification",
    )
    assert (
        try_embedded_json_reductions(
            _proj("g:badn", summary="GRAPH_NAUTY_JSON:{bad}"),
            encoder_id="e",
            encoder_version="1",
        )
        is None
    )
    assert (
        try_embedded_json_reductions(
            _proj("g:nauty", summary=f"GRAPH_NAUTY_JSON:{nauty_spec.model_dump_json()}"),
            encoder_id="e",
            encoder_version="1",
            context=EncoderContext(preferred_arm_id="graph_sms_cdcl"),
        )
        is not None
    )

    sms_spec = SmsGraphSpec(
        mode="chromatic_girth",
        vertices=5,
        min_girth=4,
        min_chromatic=3,
        class_symmetry_justification="unit test graph symmetry justification",
    )
    assert (
        try_embedded_json_reductions(
            _proj("g:bads", summary="GRAPH_SMS_JSON:{bad}"), encoder_id="e", encoder_version="1"
        )
        is None
    )
    sms_default_job = try_embedded_json_reductions(
        _proj("g:sms_def", summary=f"GRAPH_SMS_JSON:{sms_spec.model_dump_json()}"),
        encoder_id="e",
        encoder_version="1",
    )
    assert sms_default_job is not None and sms_default_job.solver_id == "graph_sms_isomorph_free"
    with pytest.raises(RoutePolicyDispatchError):
        try_embedded_json_reductions(
            _proj("g:sms", summary=f"GRAPH_SMS_JSON:{sms_spec.model_dump_json()}"),
            encoder_id="e",
            encoder_version="1",
            context=EncoderContext(preferred_arm_id="graph_nauty_enum"),
        )


def test_source_equivalence_receipt_schema_version_invariants() -> None:
    """Cover schema_version 1/2/unsupported cross-field validation in SourceEquivalenceReceipt."""
    from math_engine.encoders.models import SourceEquivalenceReceipt

    base: dict[str, object] = {
        "evidence_kind": "kernel_upstream_env_rfl",
        "problem_key": "erdos:1",
        "source_declaration": "erdos_1",
        "source_url": "https://example.invalid/1",
        "source_raw_body_sha256": HEX64_A,
        "encoder_id": "formal_conjectures_lock",
        "encoder_version": "1",
        "upstream_env_dir": "/opt/formal-conjectures",
        "upstream_env_revision": "rev1",
        "upstream_env_closure_sha256": HEX64_A,
        "statement_lock_sha256": HEX64_A,
        "statement_file_sha256": HEX64_A,
        "lock_closure_sha256": HEX64_A,
        "upstream_source_path": "upstream.lean",
        "lean_toolchain": "leanprover/lean4:v4.33.1",
        "prep_budget_seconds": 60.0,
        "prep_wall_ms": 12.0,
    }
    with pytest.raises(ValidationError, match="forbids equiv_check_spec"):
        SourceEquivalenceReceipt.model_validate(
            {
                **base,
                "schema_version": 1,
                "equiv_check_lean_path": "OrigEquivCheck.lean",
                "equiv_check_lean_sha256": HEX64_A,
                "equiv_check_spec_path": "OrigEquivCheck.spec.json",
            }
        )
    with pytest.raises(ValidationError, match="schema v2 requires"):
        SourceEquivalenceReceipt.model_validate({**base, "schema_version": 2})
    with pytest.raises(ValidationError, match="schema v2 forbids equiv_check_lean"):
        SourceEquivalenceReceipt.model_validate(
            {
                **base,
                "schema_version": 2,
                "equiv_check_spec_path": "OrigEquivCheck.spec.json",
                "equiv_check_spec_sha256": HEX64_A,
                "equiv_check_lean_path": "OrigEquivCheck.lean",
            }
        )
    with pytest.raises(ValidationError, match="Unsupported SourceEquivalenceReceipt"):
        SourceEquivalenceReceipt.model_validate({**base, "schema_version": 3})
