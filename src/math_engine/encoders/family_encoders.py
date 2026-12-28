"""Provenance-bound formal-signature family encoders for verified Lean sources.

Translates strictly verified formal Lean source artifacts (never prose, tags, or metadata)
into typed finite-model, SAT+DRAT, SMS, or C++20 combinatorial solver specifications while
failing closed on tampered artifacts, mutated statements/bounds/defs, or unsupported families.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from math_engine.batch_encodings import (
    c5_blowup_graph,
    encode_dissociated_positive_box_cnf,
    encode_strong_edge_coloring_cnf,
)
from math_engine.catalog.models import PublicProblemProjection, SolverFamily
from math_engine.encoders.formal_signature import (
    CanonicalFamilyId,
    match_canonical_family,
    verify_and_extract_formal_signature,
)
from math_engine.encoders.models import (
    EncodedSolverJob,
    EncoderContext,
    ImplicationDirection,
    OriginalStatementContract,
    ReductionScope,
    VerifiedFormalSource,
    make_unsupported_job,
    pinned_source_from_problem,
)
from math_engine.solvers.contracts import compute_payload_sha256
from math_engine.solvers.graph_sms_encoding import SmsGraphSpec
from math_engine.solvers.native_runner import NativeSearchSpec
from math_engine.solvers.sat_drat import SatProblemSpec


@dataclass(frozen=True)
class VerifiedFamilyOutcome:
    """Result of verified formal-source family encoding, distinguishing integrity failures."""

    job: EncodedSolverJob
    integrity_failed: bool


def _fail_verified(
    problem: PublicProblemProjection,
    *,
    encoder_id: str,
    encoder_version: str,
    verified: VerifiedFormalSource,
    reason: str,
    integrity_failed: bool,
) -> VerifiedFamilyOutcome:
    return VerifiedFamilyOutcome(
        job=make_unsupported_job(
            problem,
            encoder_id=encoder_id,
            encoder_version=encoder_version,
            domain_description=f"Verified formal Lean declaration ({verified.source_declaration})",
            quantifier_structure=f"Formal Lean source ({verified.source_kind})",
            reason=reason,
        ),
        integrity_failed=integrity_failed,
    )


def _supported_outcome(
    problem: PublicProblemProjection,
    *,
    encoder_id: str,
    encoder_version: str,
    solver_id: str,
    target_family: SolverFamily,
    payload_json: str,
    canonical_target: str,
    domain_description: str,
    quantifier_structure: str,
    parameter_bounds: str,
    implication_direction: ImplicationDirection,
    reduction_scope: ReductionScope,
    mapping_justification: str,
    reduction_disclosure: str,
) -> VerifiedFamilyOutcome:
    return VerifiedFamilyOutcome(
        job=EncodedSolverJob(
            encoder_id=encoder_id,
            encoder_version=encoder_version,
            source=pinned_source_from_problem(problem),
            statement_contract=OriginalStatementContract(
                original_summary=problem.statement_summary,
                canonical_target=canonical_target,
                domain_description=domain_description,
                quantifier_structure=quantifier_structure,
                parameter_bounds=parameter_bounds,
                implication_direction=implication_direction,
                reduction_scope=reduction_scope,
                mapping_justification=mapping_justification,
                reduction_disclosure=reduction_disclosure,
            ),
            supported=True,
            solver_id=solver_id,
            target_family=target_family,
            payload_json=payload_json,
            payload_sha256=compute_payload_sha256(payload_json),
        ),
        integrity_failed=False,
    )


def _encode_tihany_chromatic(
    problem: PublicProblemProjection,
    encoder_id: str,
    encoder_version: str,
    verified: VerifiedFormalSource,
    context: EncoderContext,
) -> VerifiedFamilyOutcome:
    n = context.tihany_vertices
    if not (4 <= n <= 16):
        return _fail_verified(
            problem,
            encoder_id=encoder_id,
            encoder_version=encoder_version,
            verified=verified,
            reason=f"tihany_vertices={n} out of verified bounded range 4..16",
            integrity_failed=True,
        )
    spec = SmsGraphSpec(
        mode="chromatic_girth",
        vertices=n,
        min_girth=4,
        min_chromatic=4,
        connected=True,
        minimality_cutoff=0,
        oracle_cross_check=(n <= 8),
        class_symmetry_justification=(
            "Graph isomorphism relabeling S_n preserves girth >= 4 (triangle-free, hence K_4-free) "
            "and chromatic number >= 4; SMS lex-minimality preserves equisatisfiability."
        ),
    )
    return _supported_outcome(
        problem,
        encoder_id=encoder_id,
        encoder_version=encoder_version,
        solver_id="graph_sms_isomorph_free",
        target_family=SolverFamily.FINITE_COUNTEREXAMPLE,
        payload_json=spec.model_dump_json(),
        canonical_target=(
            f"TihanyCandidateScreen({verified.source_declaration}, n={n}, girth>=4, chi>=4)"
        ),
        domain_description=(
            f"Connected triangle-free (K_4-free) simple graphs on n={n} vertices "
            "with chromaticNumber >= 4 (bounded candidate subfamily)"
        ),
        quantifier_structure=(
            f"∃ connected simple graph G on {n} vertices: girth(G) >= 4 ∧ χ(G) >= 4"
        ),
        parameter_bounds=(
            f"fixed n={n}, subfamily girth>=4 (triangle-free <= K_4-free), min_chi=4 "
            "(general literal vertex partitions (s, sᶜ) for arbitrary a,b uncertified)"
        ),
        implication_direction="bounded_obstruction_only",
        reduction_scope=ReductionScope.BOUNDED_OBSTRUCTION_CHECK,
        mapping_justification=(
            f"Matched exact canonicalized Lean signature {verified.source_declaration} "
            f"(file_sha256={verified.source_file_sha256[:16]}); emits SMS v2.2.0 "
            "chromatic_girth candidate screen (distinct from literal (s, sᶜ) partition "
            "check for general a,b and distinct from any a=2 edge-removal bridge)."
        ),
        reduction_disclosure=(
            "Encoder scope claim (NOT a proof certificate; direct encoding translation "
            "boundary requires_semantic_readback=True, certifies_mathematics=False, "
            "certifies_novelty=False): screens only connected triangle-free graphs on "
            f"n={n} vertices for χ(G) >= 4. UNSAT certifies no triangle-free 4-chromatic "
            f"graph exists on {n} vertices; SAT yields a K_4-free candidate only; never "
            "certifies general literal vertex-partition Tihany conjecture for general a,b."
        ),
    )


def _encode_strong_chromatic_index(
    problem: PublicProblemProjection,
    encoder_id: str,
    encoder_version: str,
    verified: VerifiedFormalSource,
    context: EncoderContext,
) -> VerifiedFamilyOutcome:
    colors = context.strong_edge_colors
    if not (1 <= colors <= 10):
        return _fail_verified(
            problem,
            encoder_id=encoder_id,
            encoder_version=encoder_version,
            verified=verified,
            reason=f"strong_edge_colors={colors} out of verified bounded range 1..10",
            integrity_failed=True,
        )
    vertices, edges = c5_blowup_graph(blowup_factor=1)
    root_bound = (5 * (2**2)) // 4
    check_kind = (
        f"exact root-bound check (colors={colors} == floor(5/4*Delta^2)={root_bound})"
        if colors == root_bound
        else f"bounded lower-bound/colorability check (colors={colors} vs root bound {root_bound})"
    )
    cnf = encode_strong_edge_coloring_cnf(
        vertices,
        edges,
        colors,
        graph_label=f"C_5[1] (Delta=2, exact root bound 5/4*Delta^2={root_bound})",
    )
    spec = SatProblemSpec(
        num_vars=cnf.num_vars,
        base_clauses=cnf.base_clauses,
        symmetry_clauses=cnf.symmetry_clauses,
        symmetry_justification=cnf.symmetry_justification,
        encoding_bridge_note=cnf.encoding_bridge_note,
        expected_mode="auto",
    )
    return _supported_outcome(
        problem,
        encoder_id=encoder_id,
        encoder_version=encoder_version,
        solver_id="sat_drat_symmetry",
        target_family=SolverFamily.SAT_DRAT_SYMMETRY,
        payload_json=spec.model_dump_json(),
        canonical_target=(
            f"StrongEdgeColoringL2({verified.source_declaration}, "
            f"G=C_5[1], colors={colors}, root_bound={root_bound})"
        ),
        domain_description=(
            f"Proper {colors}-coloring of L(C_5[1])^2 (strong edge coloring of C_5[1], "
            f"|V|=5, |E|=5, Δ=2, exact root bound (5/4)*Δ^2={root_bound})"
        ),
        quantifier_structure=(
            f"∃ strong edge-coloring c : E(C_5[1]) → Fin {colors} "
            "(proper coloring of L(C_5[1])^2)"
        ),
        parameter_bounds=(
            f"fixed finite graph G=C_5[1] (Δ=2), {check_kind}; "
            "general Δ and all finite graphs uncertified"
        ),
        implication_direction="bounded_obstruction_only",
        reduction_scope=ReductionScope.BOUNDED_OBSTRUCTION_CHECK,
        mapping_justification=(
            f"Matched exact canonicalized root signature {verified.source_declaration} "
            f"(file_sha256={verified.source_file_sha256[:16]}) with exact bound 5/4*Δ^2 "
            "(not odd-degree variant); emits strong edge-coloring CNF on L(C_5[1])^2."
        ),
        reduction_disclosure=(
            "Encoder scope claim (NOT a proof certificate; direct CNF translation adds a "
            "semantic trust boundary requiring independent tiny-instance controls and "
            "requires_semantic_readback=True, certifies_mathematics=False, "
            "certifies_novelty=False): DRAT certifies UNSAT of the emitted CNF only, "
            f"establishing a lower bound strongChromaticIndex(C_5[1]) > {colors} when "
            "UNSAT (failure to 4-color C_5[1] verifies sharpness, NOT a counterexample "
            f"to the exact root bound <= {root_bound})."
        ),
    )


def _encode_dissociated_signed_span(
    problem: PublicProblemProjection,
    encoder_id: str,
    encoder_version: str,
    verified: VerifiedFormalSource,
    context: EncoderContext,
) -> VerifiedFamilyOutcome:
    n_size = context.dissociated_set_size
    u_max = context.dissociated_box_max
    if not (3 <= n_size <= 15) or not (n_size <= u_max <= 60):
        return _fail_verified(
            problem,
            encoder_id=encoder_id,
            encoder_version=encoder_version,
            verified=verified,
            reason=(
                f"dissociated box parameters out of verified bounded range: "
                f"n_min={n_size} (3..15), u_max={u_max} ({n_size}..60)"
            ),
            integrity_failed=True,
        )
    cnf = encode_dissociated_positive_box_cnf(u_max=u_max, n_min=n_size)
    spec = SatProblemSpec(
        num_vars=cnf.num_vars,
        base_clauses=cnf.base_clauses,
        symmetry_clauses=cnf.symmetry_clauses,
        symmetry_justification=cnf.symmetry_justification,
        encoding_bridge_note=cnf.encoding_bridge_note,
        expected_mode="auto",
        require_image_digest=True,
    )
    return _supported_outcome(
        problem,
        encoder_id=encoder_id,
        encoder_version=encoder_version,
        solver_id="sat_drat_symmetry",
        target_family=SolverFamily.SAT_DRAT_SYMMETRY,
        payload_json=spec.model_dump_json(),
        canonical_target=(
            f"DissociatedPositiveBox({verified.source_declaration}, "
            f"U={u_max}, n_min={n_size}, k=3)"
        ),
        domain_description=(
            f"Bounded partial milestone: positive-integer k=3 finite-box counterexample search "
            f"over all A <= {{1..{u_max}}} with |A| >= {n_size} avoiding AddDissociated 3-subsets "
            "(strictly narrower than arbitrary/negative real sets in parts.ii and k >= 4)"
        ),
        quantifier_structure=(
            f"∃ A ⊆ {{1..{u_max}}} with |A| >= {n_size}: "
            "∀ a < b < c in A, a + b = c (no AddDissociated 3-subset)"
        ),
        parameter_bounds=(
            f"bounded positive-integer box U={u_max}, |A| >= {n_size}, k=3 (Sinz counter); "
            "arbitrary/negative real sets, larger U, and k>=4 remain uncertified"
        ),
        implication_direction="bounded_obstruction_only",
        reduction_scope=ReductionScope.BOUNDED_OBSTRUCTION_CHECK,
        mapping_justification=(
            f"Matched exact canonicalized Lean signature (+ local def f when referenced) "
            f"for {verified.source_declaration} "
            f"(file_sha256={verified.source_file_sha256[:16]}); emits O(U^3) Sinz-counter "
            f"positive-integer k=3 finite-box CNF (U={u_max}, n_min={n_size}) certified by "
            "CaDiCaL + drat-trim with pinned image digest and retained CNF/DRAT/checker stdout."
        ),
        reduction_disclosure=(
            "Encoder scope claim (bounded partial milestone ONLY — NOT a proof certificate and "
            "NOT a complete open problem solve; direct CNF translation adds a semantic trust "
            "boundary requiring independent tiny-instance controls and "
            "requires_semantic_readback=True, certifies_mathematics=False, "
            "certifies_novelty=False): DRAT UNSAT certifies ONLY that every subset "
            f"A <= {{1..{u_max}}} of size >= {n_size} contains an AddDissociated 3-subset; "
            "SAT yields a counterexample subset in that positive-integer box; never certifies "
            "arbitrary/negative real sets or k >= 4."
        ),
    )


def _encode_monotone_ap_perm(
    problem: PublicProblemProjection,
    encoder_id: str,
    encoder_version: str,
    verified: VerifiedFormalSource,
    context: EncoderContext,
) -> VerifiedFamilyOutcome:
    n_val = context.monotone_ap_n
    k_val = context.monotone_ap_k
    if not (4 <= n_val <= 20) or not (3 <= k_val <= 6):
        return _fail_verified(
            problem,
            encoder_id=encoder_id,
            encoder_version=encoder_version,
            verified=verified,
            reason=(
                f"monotone_ap parameters out of verified bounds: "
                f"n={n_val} (4..20), k={k_val} (3..6)"
            ),
            integrity_failed=True,
        )
    spec = NativeSearchSpec(mode="monotone_ap_perm", arg1=n_val, arg2=str(k_val), max_nodes=500_000)
    return _supported_outcome(
        problem,
        encoder_id=encoder_id,
        encoder_version=encoder_version,
        solver_id="native_cpp_combinatorial",
        target_family=SolverFamily.FINITE_COUNTEREXAMPLE,
        payload_json=spec.model_dump_json(),
        canonical_target=(
            f"MonotoneAPFreePerm({verified.source_declaration}, n={n_val}, k={k_val})"
        ),
        domain_description=(
            f"Finite permutations of {{0..{n_val - 1}}} avoiding monotone {k_val}-term APs"
        ),
        quantifier_structure=(
            f"∃ permutation π ∈ S_{n_val} avoiding monotone {k_val}-term APs"
        ),
        parameter_bounds=(
            f"fixed finite interval n={n_val}, k={k_val}, max_nodes=500000 "
            "(infinite bijections N <-> Z uncertified)"
        ),
        implication_direction="bounded_obstruction_only",
        reduction_scope=ReductionScope.BOUNDED_OBSTRUCTION_CHECK,
        mapping_justification=(
            f"Matched exact canonicalized Lean signature {verified.source_declaration} "
            f"(file_sha256={verified.source_file_sha256[:16]}); emits sandboxed C++20 "
            "finite-interval monotone_ap_perm search spec."
        ),
        reduction_disclosure=(
            "Encoder scope claim (NOT a proof certificate; requires_semantic_readback=True, "
            "certifies_mathematics=False, certifies_novelty=False): finite permutations "
            f"on {{0..{n_val - 1}}} CANNOT establish existence of a global bijection "
            "N <-> Z; both finite witness and finite no-hit/UNSAT stay strictly bounded."
        ),
    )


_FamilyBuilder = Callable[
    [PublicProblemProjection, str, str, VerifiedFormalSource, EncoderContext],
    VerifiedFamilyOutcome,
]
_FAMILY_BUILDERS: dict[CanonicalFamilyId, _FamilyBuilder] = {
    "tihany_chromatic_split": _encode_tihany_chromatic,
    "strong_chromatic_index": _encode_strong_chromatic_index,
    "dissociated_signed_span": _encode_dissociated_signed_span,
    "monotone_ap_permutation": _encode_monotone_ap_perm,
}


def encode_verified_formal_family(
    problem: PublicProblemProjection,
    *,
    encoder_id: str,
    encoder_version: str,
    context: EncoderContext,
) -> VerifiedFamilyOutcome | None:
    """Encode a problem strictly from its exact canonicalized verified formal Lean signature."""
    verified = context.verified_sources.get(problem.problem_key)
    if verified is None:
        return None
    extracted, err = verify_and_extract_formal_signature(problem, verified)
    if extracted is None:
        assert err is not None
        return _fail_verified(
            problem,
            encoder_id=encoder_id,
            encoder_version=encoder_version,
            verified=verified,
            reason=err,
            integrity_failed=True,
        )
    family_id = match_canonical_family(extracted)
    if family_id is not None:
        return _FAMILY_BUILDERS[family_id](
            problem, encoder_id, encoder_version, verified, context
        )
    return _fail_verified(
        problem,
        encoder_id=encoder_id,
        encoder_version=encoder_version,
        verified=verified,
        reason=(
            f"No verified exact-signature finite-family encoder matches "
            f"{verified.source_declaration!r} (file_sha256={verified.source_file_sha256[:16]})"
        ),
        integrity_failed=False,
    )
