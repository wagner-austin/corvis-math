"""Statement faithfulness at the public encode boundary (`build_default_encoder_registry().encode`).

A job may be built only from a reading of the whole statement. Each expectation here was written
from the mathematics of the statement before the code ran: the translation probes of
the independent audit (report section A2, finding M3), polarity and direction mutations of each
supported sentence, and the retained catalog queues, whose supported payloads must not move.
"""

from __future__ import annotations

import hashlib
from pathlib import Path

import pytest

from math_engine.catalog.models import CatalogId, CatalogStatus, PublicProblemProjection
from math_engine.encoders import EncodedSolverJob, ReductionScope, build_default_encoder_registry
from math_engine.encoders.prose_grammar import read_magma_statement
from math_engine.solvers.contracts import compute_payload_sha256
from math_engine.solvers.exact_lp_cert import ExactLpCertificateProblem, ExactRational
from math_engine.solvers.native_runner import NativeSearchSpec
from math_engine.solvers.sat_drat import encode_ramsey_r33_cnf

ROOT = Path(__file__).resolve().parents[1]
OPG = CatalogId.OPEN_PROBLEM_GARDEN
ARXIV = CatalogId.ARXIV_CONJECTURES
EQ = CatalogId.EQUATIONAL_THEORIES


def _problem(
    key: str, catalog: CatalogId, summary: str, title: str = ""
) -> PublicProblemProjection:
    return PublicProblemProjection(
        problem_key=key,
        catalog_id=catalog,
        source_id=key.split(":", 1)[1],
        title=title or f"probe {key}",
        statement_summary=summary,
        source_url="https://example.invalid/probe",
        catalog_status=CatalogStatus.SOURCE_OPEN,
        claimed_resolution=False,
        independently_checked_resolution=False,
        requires_semantic_readback=True,
        formalization_available=False,
        raw_body_sha256=hashlib.sha256(summary.encode()).hexdigest(),
    )


def _encode(summary: str, catalog: CatalogId = OPG, title: str = "") -> EncodedSolverJob:
    key = f"probe:{hashlib.sha256(summary.encode()).hexdigest()[:12]}"
    return build_default_encoder_registry().encode(_problem(key, catalog, summary, title))


def _refused(job: EncodedSolverJob) -> bool:
    return (
        not job.supported
        and job.payload_json is None
        and job.statement_contract.reduction_scope is ReductionScope.UNSUPPORTED
    )


R1 = "Find a 2-coloring of K_5 avoiding monochromatic K_3."
M1 = "Does there exist a permutation avoiding a monotone 3-term AP in permutations of {1..12}?"
E2 = "Decide whether magma law (x * y = y * x) implies (x * x = x)."

# Fable probe_translation.py cases that a faithful translator must refuse (or encode differently;
# no encoder here encodes the extra constraint, the negation or the converse, so each refuses).
FABLE_REFUSALS = {
    "R2-negated": (OPG, "Prove that there is no 2-coloring of K_5 avoiding monochromatic K_3."),
    "R3-unrelated-mention": (
        ARXIV,
        "We study 3-uniform hypergraph Turan densities. Unlike the classical 2-coloring of "
        "K_6 avoiding monochromatic K_3, our problem asks for the limit of ex(n, K_4^3)/n^3.",
    ),
    "R4-extra-hypothesis": (
        OPG,
        "Is there a 2-coloring of K_6 avoiding monochromatic K_3 in which every vertex has "
        "red degree exactly 2 and the red graph is bipartite?",
    ),
    "M2-extra-constraint": (
        OPG,
        "Among involutions with no fixed point, is there one avoiding every monotone 3-term AP "
        "in permutations of {1..12}?",
    ),
    "E1-control": (OPG, "Does every magma law (x = y * x) imply (x * x = x)?"),
    "E3-converse-asked": (
        OPG,
        "It is already known to be false that magma law (x * y = y * x) implies (x * x = x); "
        "the open question is the converse direction.",
    ),
}


@pytest.mark.parametrize("case", sorted(FABLE_REFUSALS))
def test_fable_mutations_are_refused_at_the_public_boundary(case: str) -> None:
    catalog, summary = FABLE_REFUSALS[case]
    assert _refused(_encode(summary, catalog))


def test_fable_controls_encode_exactly_the_stated_question() -> None:
    ramsey = _encode(R1)
    assert ramsey.solver_id == "sat_drat_symmetry"
    assert ramsey.payload_json == encode_ramsey_r33_cnf(5).model_dump_json()
    assert ramsey.statement_contract.quantifier_structure.startswith("∃ 2-coloring")

    ap_free = _encode(M1)
    expected = NativeSearchSpec(mode="monotone_ap_perm", arg1=12, arg2="3", max_nodes=1_000_000)
    assert ap_free.payload_json == expected.model_dump_json()

    # Equational producer/encoder retired; magma implication sentences remain honestly unsupported.
    assert _refused(_encode(E2))


@pytest.mark.parametrize(
    "summary",
    [
        "Find a 2-coloring of K_5 avoiding monochromatic K_3?",
        "Is there a 2-coloring of K_5 avoiding monochromatic K_3.",
        "Find a 2-coloring of K_5 avoiding monochromatic K_3. Also bound its red degree.",
        "Show that no permutation of {1..9} avoids every monotone 3-term AP.",
        "Find a monotone 3-term AP in permutations of {1..5}.",
        "Does magma law (x = y) imply (y = x)? Assume the magma is finite.",
        "Does magma law ((x = y) imply (y = x)?",
        "Does magma law Equation1 (x = y) imply Equation2 (y = x) imply Equation3 (z = x)?",
        "Does magma law Equation1 (x = y) imply Equation2 (y = x)? Only for commutative magmas.",
        "Determine whether magma law x = (y characterizes finite/infinite groups with division "
        "(class=unknown-candidate).",
    ],
)
def test_text_beyond_one_canonical_sentence_is_refused(summary: str) -> None:
    assert _refused(_encode(summary)) and _refused(_encode(summary, EQ))


def test_the_catalog_sentence_reads_with_or_without_its_closing_instruction() -> None:
    asked = "Does magma law Equation65 (x = y ◇ (x ◇ (y ◇ x))) imply Equation359 (x ◇ x = x)?"
    full = f"{asked} Finite magma counterexample or equational proof required."
    assert read_magma_statement(asked) == read_magma_statement(full)
    assert _refused(_encode(full, EQ))


def _lp_block() -> str:
    lp = ExactLpCertificateProblem(
        matrix_a=((ExactRational(num=1),),),
        rhs_b=(ExactRational(num=1),),
        obj_c=(ExactRational(num=1),),
        target_upper_bound=ExactRational(num=1),
        transfer_theorem_note="exact_lp_block_test",
    )
    return f"LP_CERT_JSON:{lp.model_dump_json()}"


def test_a_structured_block_is_read_only_as_the_whole_statement() -> None:
    block = _lp_block()
    alone = _encode(f"\n {block} \n", CatalogId.ERDOS_PROBLEMS)
    assert alone.solver_id == "exact_rational_lp_cert"
    assert alone.payload_sha256 == compute_payload_sha256(block.split(":", 1)[1])
    for surrounded in (
        f"Finite LP instance {block}",
        f"Prove that the optimum is at most 1. {block}",
        f"{block} Assume additionally that x is integral.",
        f"LP bound check, restricted to integer points. {block}",
    ):
        assert _refused(_encode(surrounded, CatalogId.ERDOS_PROBLEMS, "LP bound check"))
    assert _refused(_encode('LP_CERT_JSON:{"matrix_a": []}', CatalogId.ERDOS_PROBLEMS))


def test_a_title_before_a_block_is_refused_even_when_it_is_the_record_title() -> None:
    # An adaptive probe: a title can ask for a bound the block does not encode.
    lp = ExactLpCertificateProblem(
        matrix_a=((ExactRational(num=1),),), rhs_b=(ExactRational(num=1),),
        obj_c=(ExactRational(num=1),), target_upper_bound=ExactRational(num=1),
        transfer_theorem_note="none",
    )
    block = f"LP_CERT_JSON:{lp.model_dump_json()}"
    assert _encode(block, ARXIV).solver_id == "exact_rational_lp_cert"
    for title in ("Prove the required upper bound is zero instead of one", "R(3,3) n=6 CnC"):
        assert _refused(_encode(f"{title}. {block}", ARXIV, title))


def test_an_unrelated_block_inside_a_conjecture_is_refused() -> None:
    lp = ExactLpCertificateProblem(
        matrix_a=((ExactRational(num=1), ExactRational(num=1)),),
        rhs_b=(ExactRational(num=1),),
        obj_c=(ExactRational(num=1), ExactRational(num=1)),
        target_upper_bound=ExactRational(num=3, den=2),
        transfer_theorem_note="none",
    )
    block = f"LP_CERT_JSON:{lp.model_dump_json()}"
    assert _encode(block, ARXIV).solver_id == "exact_rational_lp_cert"
    conjecture = "Conjecture: every planar graph is 4-choosable from lists of size 5. "
    assert _refused(_encode(conjecture + block, ARXIV))


TITLED_BLOCKS = {
    "cal:nauty_ramsey_5", "cal:nauty_ramsey_6", "cal:nauty_planar_c3_n6",
    "erdos:turan_c4_n7_m9", "erdos:turan_c4_n7_m10", "erdos:girth5_chi3_n5",
}


def test_titled_blocks_and_retired_equational_entries_refuse() -> None:
    block = 'GRAPH_NAUTY_JSON:{"mode":"ramsey_avoid","vertices":5,"clique_size":3,"indep_size":3}'
    for key in sorted(TITLED_BLOCKS):
        assert _refused(_encode(f"Title for {key}. {block}", ARXIV))
    equational = (
        "Does magma law Equation118 (x = y * ((x * y) * y)) imply "
        "Equation222 (x = (y * (x * y)) * y)?"
    )
    assert _refused(_encode(equational, CatalogId.EQUATIONAL_THEORIES))
