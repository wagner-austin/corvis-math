"""Fail-closed per-arm encoder helpers for finite graph specifications (SMS & Nauty blocks)."""

from __future__ import annotations

from math_engine.catalog.models import PublicProblemProjection, SolverFamily
from math_engine.encoders.models import (
    EncodedSolverJob,
    OriginalStatementContract,
    ReductionScope,
    RoutePolicyDispatchError,
    pinned_source_from_problem,
)
from math_engine.solvers.contracts import compute_payload_sha256
from math_engine.solvers.graph_nauty_verify import GraphNautySpec
from math_engine.solvers.graph_sms_encoding import (
    SmsGraphSpec,
    encode_sms_spec_to_cnf,
    is_pure_cnf_certifiable,
)


def encode_sms_default_job(
    problem: PublicProblemProjection,
    sms_spec: SmsGraphSpec,
    *,
    encoder_id: str,
    encoder_version: str,
) -> EncodedSolverJob:
    """Encode an `SmsGraphSpec` for the `graph_sms_isomorph_free` solver."""
    payload_json = sms_spec.model_dump_json()
    can_cert_unsat = is_pure_cnf_certifiable(sms_spec) or sms_spec.oracle_cross_check
    return EncodedSolverJob(
        encoder_id=encoder_id,
        encoder_version=encoder_version,
        source=pinned_source_from_problem(problem),
        statement_contract=OriginalStatementContract(
            original_summary=problem.statement_summary,
            canonical_target=f"GraphSMS({sms_spec.mode}, n={sms_spec.vertices})",
            domain_description=(
                f"S_n-invariant graphs on n={sms_spec.vertices} "
                f"(connected={sms_spec.connected}, planar={sms_spec.planar})"
            ),
            quantifier_structure=f"∃/∀ graph G on n={sms_spec.vertices} ({sms_spec.mode})",
            parameter_bounds=(
                f"n={sms_spec.vertices}, edges=[{sms_spec.min_edges}..{sms_spec.max_edges}]"
                f", oracle_cross_check={sms_spec.oracle_cross_check}"
            ),
            implication_direction=(
                "bounded_obstruction_only" if can_cert_unsat else "refutation_only"
            ),
            reduction_scope=(
                ReductionScope.BOUNDED_OBSTRUCTION_CHECK
                if can_cert_unsat
                else ReductionScope.FINITE_FALSIFICATION_REDUCTION
            ),
            mapping_justification=sms_spec.class_symmetry_justification,
            reduction_disclosure=(
                "Encoder scope claim (NOT a proof certificate): dispatches SMS v2.2.0 "
                "with independent graph6/lex-minimality/DRAT/oracle replay "
                f"(n={sms_spec.vertices})."
            ),
        ),
        supported=True,
        solver_id="graph_sms_isomorph_free",
        target_family=SolverFamily.FINITE_COUNTEREXAMPLE,
        payload_json=payload_json,
        payload_sha256=compute_payload_sha256(payload_json),
    )


def encode_sms_routed_arm(
    problem: PublicProblemProjection,
    sms_spec: SmsGraphSpec,
    *,
    arm_id: str,
    encoder_id: str,
    encoder_version: str,
) -> EncodedSolverJob:
    """Route an `SmsGraphSpec` to `graph_nauty_enum` or `sat_drat_cdcl` (fail closed)."""
    if arm_id == "graph_nauty_enum":
        if (
            not is_pure_cnf_certifiable(sms_spec)
            or sms_spec.min_degree is not None
            or sms_spec.max_degree is not None
        ):
            raise RoutePolicyDispatchError(
                f"Arm {arm_id!r} cannot dispatch non-pure-CNF/degree-bounded SMS spec "
                f"for {problem.problem_key!r}"
            )
        nauty_spec = GraphNautySpec(
            mode=sms_spec.mode,
            vertices=sms_spec.vertices,
            min_edges=sms_spec.min_edges,
            max_edges=sms_spec.max_edges,
            connected=sms_spec.connected,
            planar=sms_spec.planar,
            clique_size=sms_spec.clique_size,
            indep_size=sms_spec.indep_size,
            forbidden_subgraph=sms_spec.forbidden_subgraph,
            target_min_edges=sms_spec.target_min_edges,
            max_graphs=0,
            class_coverage_justification=sms_spec.class_symmetry_justification,
        )
        payload_json = nauty_spec.model_dump_json()
        solver_id, target_fam = "graph_nauty_isomorph_free", SolverFamily.FINITE_COUNTEREXAMPLE
        target_lbl = f"GraphNauty({nauty_spec.mode}, n={nauty_spec.vertices})"
        bounds_lbl = (
            f"n={nauty_spec.vertices}, edges=[{nauty_spec.min_edges}..{nauty_spec.max_edges}]"
        )
        disclosure = (
            "Encoder scope claim (NOT a proof certificate): nauty + C++20 "
            f"graph6_checker with independent verification for n={nauty_spec.vertices}."
        )
    elif arm_id == "sat_drat_cdcl":
        if not is_pure_cnf_certifiable(sms_spec):
            raise RoutePolicyDispatchError(
                f"Arm {arm_id!r} cannot dispatch non-pure-CNF SMS spec for {problem.problem_key!r}"
            )
        num_vars, base_clauses = encode_sms_spec_to_cnf(sms_spec)
        from math_engine.solvers.sat_drat import SatProblemSpec

        sat_spec = SatProblemSpec(
            num_vars=num_vars,
            base_clauses=base_clauses,
            symmetry_clauses=(),
            symmetry_justification="No symmetry clauses added; base CNF certified directly.",
            encoding_bridge_note=(
                f"Exact S_n-invariant pure-CNF graph predicate ({sms_spec.mode}, "
                f"n={sms_spec.vertices}, {len(base_clauses)} clauses)."
            ),
            expected_mode="auto",
        )
        payload_json = sat_spec.model_dump_json()
        solver_id, target_fam = "sat_drat_symmetry", SolverFamily.SAT_DRAT_SYMMETRY
        target_lbl = f"SatDRAT({sms_spec.mode}, n={sms_spec.vertices})"
        bounds_lbl = f"n={sms_spec.vertices}, vars={num_vars}, clauses={len(base_clauses)}"
        disclosure = (
            "Encoder scope claim (NOT a proof certificate): CaDiCaL + drat-trim "
            f"over exact pure-CNF graph encoding for n={sms_spec.vertices}."
        )
    else:
        raise RoutePolicyDispatchError(
            f"Unsupported graph arm {arm_id!r} for problem {problem.problem_key!r}"
        )
    return EncodedSolverJob(
        encoder_id=encoder_id,
        encoder_version=encoder_version,
        source=pinned_source_from_problem(problem),
        statement_contract=OriginalStatementContract(
            original_summary=problem.statement_summary,
            canonical_target=target_lbl,
            domain_description=f"Pure-CNF graph predicate on n={sms_spec.vertices}",
            quantifier_structure=f"∃/∀ graph G on n={sms_spec.vertices} ({sms_spec.mode})",
            parameter_bounds=bounds_lbl,
            implication_direction="bounded_obstruction_only",
            reduction_scope=ReductionScope.BOUNDED_OBSTRUCTION_CHECK,
            mapping_justification=sms_spec.class_symmetry_justification,
            reduction_disclosure=disclosure,
        ),
        supported=True,
        solver_id=solver_id,
        target_family=target_fam,
        payload_json=payload_json,
        payload_sha256=compute_payload_sha256(payload_json),
    )


def encode_nauty_routed_arm(
    problem: PublicProblemProjection,
    g_spec: GraphNautySpec,
    *,
    arm_id: str,
    encoder_id: str,
    encoder_version: str,
) -> EncodedSolverJob:
    """Honor `preferred_arm_id` for `GRAPH_NAUTY_JSON` blocks, failing closed when inexact."""
    if arm_id not in {"sat_drat_cdcl", "graph_sms_cdcl"}:
        raise RoutePolicyDispatchError(
            f"Unsupported graph arm {arm_id!r} for problem {problem.problem_key!r}"
        )
    if g_spec.triangle_free_gen or g_spec.bipartite_gen or g_spec.max_graphs != 0:
        raise RoutePolicyDispatchError(
            f"Arm {arm_id!r} cannot faithfully represent GraphNautySpec generator filters or "
            f"max_graphs={g_spec.max_graphs} for {problem.problem_key!r}"
        )
    sms_spec = SmsGraphSpec(
        mode=g_spec.mode,
        vertices=g_spec.vertices,
        min_edges=g_spec.min_edges,
        max_edges=g_spec.max_edges,
        connected=g_spec.connected,
        planar=g_spec.planar,
        clique_size=g_spec.clique_size,
        indep_size=g_spec.indep_size,
        forbidden_subgraph=g_spec.forbidden_subgraph,
        target_min_edges=g_spec.target_min_edges,
        min_girth=g_spec.min_girth,
        min_chromatic=g_spec.min_chromatic,
        class_symmetry_justification=g_spec.class_coverage_justification,
    )
    if arm_id == "graph_sms_cdcl":
        return encode_sms_default_job(
            problem, sms_spec, encoder_id=encoder_id, encoder_version=encoder_version
        )
    return encode_sms_routed_arm(
        problem,
        sms_spec,
        arm_id="sat_drat_cdcl",
        encoder_id=encoder_id,
        encoder_version=encoder_version,
    )
