"""Hardening tests for Mathlib equiv spec, graph arm dispatch, and kernel retrieval."""

from __future__ import annotations

import hashlib
from pathlib import Path

import pytest

from math_engine.catalog.models import (
    CatalogId,
    CatalogStatus,
    PublicProblemProjection,
)
from math_engine.encoders.catalog_encoders import build_conjectures_io_encoder
from math_engine.encoders.fc_source import (
    StructuredEquivSpec,
    derive_expected_statement_and_equiv_spec,
    mathlib_module_from_source_url,
)
from math_engine.encoders.models import (
    EncoderContext,
    RoutePolicyDispatchError,
)
from math_engine.solvers.graph_nauty_verify import GraphNautySpec

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_item1_mathlib_source_url_and_equiv_spec() -> None:
    url = "mathlib://v4.33.1/Mathlib/Data/Int/Lemmas.lean#foo"
    assert mathlib_module_from_source_url(url) == "Mathlib.Data.Int.Lemmas"
    assert mathlib_module_from_source_url("https://example.org/foo.lean") is None
    assert mathlib_module_from_source_url("mathlib://v4.33.1/Mathlib/../Bad.lean") is None
    eq_spec = StructuredEquivSpec(
        kind="original_constant",
        upstream_module="Mathlib.Data.Int.Lemmas",
        declaration="Int.le_natCast_sub",
    )
    assert eq_spec.upstream_module == "Mathlib.Data.Int.Lemmas"
    assert eq_spec.declaration == "Int.le_natCast_sub"
    stmt_s, derived_spec, msg = derive_expected_statement_and_equiv_spec(
        lean_text="import Mathlib.Data.Nat.Basic\ntheorem Nat.demo : True := by\n  sorry\n",
        declaration="Nat.demo",
        require_research_open=False,
        upstream_module="Mathlib.Data.Nat.Sqrt",
    )
    assert stmt_s is not None and derived_spec is not None and msg == "ok"
    assert derived_spec.kind == "original_constant"
    assert derived_spec.upstream_module == "Mathlib.Data.Nat.Sqrt"


def test_item5_dispatch_bypasses_and_nauty_preferred_arm() -> None:
    g_spec = GraphNautySpec(
        mode="ramsey_avoid",
        vertices=6,
        clique_size=3,
        indep_size=3,
        class_coverage_justification="Exact S_6-invariant Ramsey R(3,3) check on n=6 vertices.",
    )
    stmt = f"GRAPH_NAUTY_JSON:{g_spec.model_dump_json()}"
    prob = PublicProblemProjection(
        problem_key="nauty:1",
        catalog_id=CatalogId.CONJECTURES_IO,
        source_id="n1",
        title="n1",
        statement_summary=stmt,
        source_url="https://example.org/n1",
        catalog_status=CatalogStatus.SOURCE_OPEN,
        claimed_resolution=False,
        independently_checked_resolution=False,
        requires_semantic_readback=False,
        formalization_available=True,
        raw_body_sha256=hashlib.sha256(stmt.encode()).hexdigest(),
    )
    enc = build_conjectures_io_encoder()
    j_n = enc.encode(prob, context=EncoderContext(preferred_arm_id="graph_nauty_enum"))
    assert j_n.solver_id == "graph_nauty_isomorph_free"
    j_sat = enc.encode(prob, context=EncoderContext(preferred_arm_id="sat_drat_cdcl"))
    assert j_sat.solver_id == "sat_drat_symmetry"
    j_sms = enc.encode(prob, context=EncoderContext(preferred_arm_id="graph_sms_cdcl"))
    assert j_sms.solver_id == "graph_sms_isomorph_free"
    with pytest.raises(RoutePolicyDispatchError, match="Unsupported graph arm"):
        enc.encode(prob, context=EncoderContext(preferred_arm_id="bogus_arm"))
    g_tri = g_spec.model_copy(update={"triangle_free_gen": True})
    tri_stmt = f"GRAPH_NAUTY_JSON:{g_tri.model_dump_json()}"
    p_tri = prob.model_copy(
        update={
            "statement_summary": tri_stmt,
            "raw_body_sha256": hashlib.sha256(tri_stmt.encode()).hexdigest(),
        }
    )
    with pytest.raises(RoutePolicyDispatchError, match="cannot faithfully represent"):
        enc.encode(p_tri, context=EncoderContext(preferred_arm_id="sat_drat_cdcl"))
