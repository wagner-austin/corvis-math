"""Behavioral tests for Phase 4B multi-catalog Problem-to-Solver Auto-Encoders & FC locks."""

from __future__ import annotations

import pytest
from pydantic import ValidationError

from math_engine.catalog.models import (
    CatalogId,
    CatalogStatus,
    SolverFamily,
)
from math_engine.encoders import (
    EncodedSolverJob,
    EncoderRegistry,
    OriginalStatementContract,
    PinnedSourceIdentity,
    ReductionScope,
    build_default_encoder_registry,
    build_erdos_encoder,
)
from math_engine.solvers.contracts import (
    compute_payload_sha256,
)
from math_engine.solvers.exact_lp_cert import ExactLpCertificateProblem, ExactRational
from math_engine.solvers.symbolic_elim import SymbolicElimProblem, UnivariatePolySpec
from tests.fc_fixtures import _proj


def test_encoded_solver_job_contract_validators() -> None:
    src = PinnedSourceIdentity(
        problem_key="erdos:1",
        catalog_id=CatalogId.ERDOS_PROBLEMS,
        source_id="1",
        source_url="https://example.test/1",
        source_catalog_status=CatalogStatus.SOURCE_OPEN,
        raw_body_sha256="b" * 64,
    )
    ok_contract = OriginalStatementContract(
        original_summary="s",
        canonical_target="t",
        domain_description="d",
        quantifier_structure="q",
        parameter_bounds="b",
        implication_direction="refutation_only",
        reduction_scope=ReductionScope.FINITE_FALSIFICATION_REDUCTION,
        mapping_justification="j",
        reduction_disclosure="disc",
    )
    with pytest.raises(ValidationError, match="supported=True requires"):
        EncodedSolverJob(
            encoder_id="e",
            source=src,
            statement_contract=ok_contract,
            supported=True,
        )
    payload = '{"a":1}'
    sha = compute_payload_sha256(payload)
    with pytest.raises(ValidationError, match="cannot have reduction_scope=UNSUPPORTED"):
        EncodedSolverJob(
            encoder_id="e",
            source=src,
            statement_contract=ok_contract.model_copy(
                update={"reduction_scope": ReductionScope.UNSUPPORTED}
            ),
            supported=True,
            solver_id="equational_atp_epr",
            target_family=SolverFamily.EQUATIONAL_ATP_EPR,
            payload_json=payload,
            payload_sha256=sha,
        )
    with pytest.raises(ValidationError, match="implication_direction='none'"):
        EncodedSolverJob(
            encoder_id="e",
            source=src,
            statement_contract=ok_contract.model_copy(update={"implication_direction": "none"}),
            supported=True,
            solver_id="equational_atp_epr",
            target_family=SolverFamily.EQUATIONAL_ATP_EPR,
            payload_json=payload,
            payload_sha256=sha,
        )
    with pytest.raises(ValidationError, match="payload_sha256 mismatch"):
        EncodedSolverJob(
            encoder_id="e",
            source=src,
            statement_contract=ok_contract,
            supported=True,
            solver_id="equational_atp_epr",
            target_family=SolverFamily.EQUATIONAL_ATP_EPR,
            payload_json=payload,
            payload_sha256="c" * 64,
        )
    with pytest.raises(ValidationError, match="must have reduction_scope=UNSUPPORTED"):
        EncodedSolverJob(
            encoder_id="e",
            source=src,
            statement_contract=ok_contract,
            supported=False,
            unsupported_reason="no",
        )
    unsup_contract = ok_contract.model_copy(
        update={
            "reduction_scope": ReductionScope.UNSUPPORTED,
            "implication_direction": "none",
        }
    )
    with pytest.raises(ValidationError, match="implication_direction='none'"):
        EncodedSolverJob(
            encoder_id="e",
            source=src,
            statement_contract=ok_contract.model_copy(
                update={"reduction_scope": ReductionScope.UNSUPPORTED}
            ),
            supported=False,
            unsupported_reason="no",
        )
    with pytest.raises(ValidationError, match="non-empty unsupported_reason"):
        EncodedSolverJob(
            encoder_id="e",
            source=src,
            statement_contract=unsup_contract,
            supported=False,
            unsupported_reason="",
        )
    with pytest.raises(ValidationError, match="must not carry solver_id"):
        EncodedSolverJob(
            encoder_id="e",
            source=src,
            statement_contract=unsup_contract,
            supported=False,
            solver_id="equational_atp_epr",
            unsupported_reason="no",
        )


def test_five_catalog_auto_encoders_and_structured_reductions() -> None:
    reg = build_default_encoder_registry()
    assert len(reg.catalog_ids()) == 5
    erdos_enc = reg.get(CatalogId.ERDOS_PROBLEMS)
    assert erdos_enc is not None and erdos_enc.encoder_id == "erdos_problems_encoder"
    assert reg.get(CatalogId.EQUATIONAL_THEORIES) is None
    with pytest.raises(ValueError, match="Duplicate encoder"):
        reg.register(build_erdos_encoder())

    empty_reg = EncoderRegistry()
    unreg = empty_reg.encode(_proj("palomar:1", catalog_id=CatalogId.PALOMAR))
    assert not unreg.supported and unreg.encoder_id == "unregistered_catalog_fallback"

    # 1. Retired equational catalog falls through honestly as unsupported.
    eq_retired = reg.encode(
        _proj(
            "equational_theories:Equation118_implies_Equation222",
            summary="Does magma law Equation118 (x = y ◇ y) imply Equation222 (x = x ◇ x)?",
        )
    )
    assert not eq_retired.supported
    assert eq_retired.encoder_id == "unregistered_catalog_fallback"

    # 2. Structured reductions: Ramsey K_5, monotone 3-AP, LP, Symbolic, plus invalid JSON
    ram_ok = reg.encode(
        _proj(
            "erdos:ram5",
            catalog_id=CatalogId.ERDOS_PROBLEMS,
            summary="Find a 2-coloring of K_5 avoiding monochromatic K_3.",
            tags=("ramsey",),
        )
    )
    assert ram_ok.supported and ram_ok.solver_id == "sat_drat_symmetry"
    ram_oob = reg.encode(
        _proj(
            "erdos:ram99",
            catalog_id=CatalogId.ERDOS_PROBLEMS,
            summary="Find a 2-coloring of K_99 avoiding monochromatic K_3.",
        )
    )
    assert not ram_oob.supported

    ap_ok = reg.encode(
        _proj(
            "opg:ap5",
            catalog_id=CatalogId.OPEN_PROBLEM_GARDEN,
            summary="Find a permutation of {1..5} avoiding every monotone 3-term AP.",
        )
    )
    assert ap_ok.supported and ap_ok.solver_id == "native_cpp_combinatorial"
    ap_oob = reg.encode(
        _proj(
            "opg:ap99",
            catalog_id=CatalogId.OPEN_PROBLEM_GARDEN,
            summary="Find a permutation of {1..99} avoiding every monotone 3-term AP.",
        )
    )
    assert not ap_oob.supported
    # "Find monotone 3-AP in ..." asks for the progression itself: the opposite search.
    ap_opposite = reg.encode(
        _proj(
            "opg:ap_opposite",
            catalog_id=CatalogId.OPEN_PROBLEM_GARDEN,
            summary="Find monotone 3-AP in permutations of {1..5}.",
        )
    )
    assert not ap_opposite.supported

    lp_spec = ExactLpCertificateProblem(
        matrix_a=((ExactRational(num=1, den=1),),),
        rhs_b=(ExactRational(num=2, den=1),),
        obj_c=(ExactRational(num=1, den=1),),
        target_upper_bound=ExactRational(num=2, den=1),
        transfer_theorem_note="exact",
    )
    lp_ok = reg.encode(
        _proj(
            "arxiv:lp1",
            catalog_id=CatalogId.ARXIV_CONJECTURES,
            summary=f"LP_CERT_JSON:{lp_spec.model_dump_json()}",
        )
    )
    assert lp_ok.supported and lp_ok.solver_id == "exact_rational_lp_cert"
    lp_bad = reg.encode(
        _proj(
            "arxiv:lp_bad",
            catalog_id=CatalogId.ARXIV_CONJECTURES,
            summary="LP_CERT_JSON:{not-json}",
        )
    )
    assert not lp_bad.supported

    sym_spec = SymbolicElimProblem(
        matrix_rows=((UnivariatePolySpec(coeffs=(1, 1)),),),
        modulus=0,
        required_distinct_roots=2,
        nonvanishing_coeff_note="leading=1",
        exceptional_denominators_note="none",
        root_count_bridge_note="exact",
    )
    sym_ok = reg.encode(
        _proj(
            "conjectures_io:sym1",
            catalog_id=CatalogId.CONJECTURES_IO,
            summary=f"SYMBOLIC_ELIM_JSON:{sym_spec.model_dump_json()}",
        )
    )
    assert sym_ok.supported and sym_ok.solver_id == "symbolic_det_elimination"
    sym_mod = reg.encode(
        _proj(
            "conjectures_io:sym2",
            catalog_id=CatalogId.CONJECTURES_IO,
            summary=(
                "SYMBOLIC_ELIM_JSON:"
                + sym_spec.model_copy(update={"modulus": 7}).model_dump_json()
            ),
        )
    )
    assert sym_mod.supported and "F_7[x]" in sym_mod.statement_contract.domain_description
    sym_bad = reg.encode(
        _proj(
            "conjectures_io:sym_bad",
            catalog_id=CatalogId.CONJECTURES_IO,
            summary="SYMBOLIC_ELIM_JSON:{bad}",
        )
    )
    assert not sym_bad.supported

    # 3. Prose-only entries stay UNSUPPORTED across non-equational catalogs
    for cid in (
        CatalogId.ERDOS_PROBLEMS,
        CatalogId.FORMAL_CONJECTURES,
        CatalogId.CONJECTURES_IO,
        CatalogId.OPEN_PROBLEM_GARDEN,
        CatalogId.ARXIV_CONJECTURES,
    ):
        res = reg.encode(_proj(f"{cid.value}:prose", catalog_id=cid, tags=("number_theory",)))
        assert not res.supported
        assert res.statement_contract.reduction_scope is ReductionScope.UNSUPPORTED
