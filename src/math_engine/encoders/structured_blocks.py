"""Embedded structured JSON reduction encoders (`LP_CERT_JSON`, `SYMBOLIC_ELIM_JSON`,
`GRAPH_NAUTY_JSON`, `GRAPH_SMS_JSON`).

Extracted from `catalog_encoders.py` so every encoder module stays cohesive and under 500 lines.
A block is read only when it is the whole statement (`standalone_block`); invalid or
non-conforming JSON blocks fail closed (returning `None` -> `UNSUPPORTED`).
"""

from __future__ import annotations

import re

from pydantic import ValidationError

from math_engine.catalog.models import PublicProblemProjection, SolverFamily
from math_engine.encoders.graph_arm_routing import (
    encode_nauty_routed_arm,
    encode_sms_default_job,
    encode_sms_routed_arm,
)
from math_engine.encoders.models import (
    EncodedSolverJob,
    EncoderContext,
    OriginalStatementContract,
    ReductionScope,
    pinned_source_from_problem,
)
from math_engine.solvers.contracts import compute_payload_sha256
from math_engine.solvers.exact_lp_cert import ExactLpCertificateProblem
from math_engine.solvers.graph_nauty_verify import GraphNautySpec
from math_engine.solvers.graph_sms_encoding import SmsGraphSpec
from math_engine.solvers.symbolic_elim import SymbolicElimProblem

_ANY_BLOCK_RE = re.compile(r"[A-Z_]+_JSON:\{.*\}", re.DOTALL)


def standalone_block(problem: PublicProblemProjection) -> str | None:
    """The statement as one `MARKER_JSON:{...}` block, or None when any other words surround it.

    A block is the whole machine statement. Text before or after it, the problem's own title
    included, can state a bound or claim the block does not encode, and nothing here could
    check that the block answers it.
    """
    statement = problem.statement_summary.strip()
    return statement if _ANY_BLOCK_RE.fullmatch(statement) is not None else None


_LP_BLOCK_RE = re.compile(r"LP_CERT_JSON:(\{.*\})", re.DOTALL)
_SYM_BLOCK_RE = re.compile(r"SYMBOLIC_ELIM_JSON:(\{.*\})", re.DOTALL)
_NAUTY_BLOCK_RE = re.compile(r"GRAPH_NAUTY_JSON:(\{.*\})", re.DOTALL)
_SMS_BLOCK_RE = re.compile(r"GRAPH_SMS_JSON:(\{.*\})", re.DOTALL)


def try_embedded_json_reductions(
    problem: PublicProblemProjection,
    *,
    encoder_id: str,
    encoder_version: str,
    context: EncoderContext | None = None,
) -> EncodedSolverJob | None:
    """Parse a validated standalone JSON solver spec into an honestly scoped `EncodedSolverJob`."""
    block = standalone_block(problem)
    if block is None:
        return None
    m_lp = _LP_BLOCK_RE.fullmatch(block)
    if m_lp is not None:
        try:
            lp_spec = ExactLpCertificateProblem.model_validate_json(m_lp.group(1))
        except ValidationError:
            lp_spec = None
        if lp_spec is not None:
            payload_json = lp_spec.model_dump_json()
            return EncodedSolverJob(
                encoder_id=encoder_id,
                encoder_version=encoder_version,
                source=pinned_source_from_problem(problem),
                statement_contract=OriginalStatementContract(
                    original_summary=problem.statement_summary,
                    canonical_target=f"ExactLPBound(target<={lp_spec.target_upper_bound})",
                    domain_description="Exact rational LP relaxation (A x <= b, x >= 0)",
                    quantifier_structure="∀ x >= 0 with A x <= b, c^T x <= target_upper_bound",
                    parameter_bounds=(
                        f"finite LP relaxation ({len(lp_spec.matrix_a)}x{len(lp_spec.obj_c)}); "
                        f"transfer_margin={lp_spec.transfer_margin}"
                    ),
                    implication_direction="bounded_obstruction_only",
                    reduction_scope=ReductionScope.BOUNDED_OBSTRUCTION_CHECK,
                    mapping_justification=(
                        "Validated embedded ExactLpCertificateProblem JSON with explicit "
                        f"transfer note: {lp_spec.transfer_theorem_note}"
                    ),
                    reduction_disclosure=(
                        "Encoder scope claim (NOT a proof certificate): dispatches HiGHS + "
                        "independent exact FLINT/GMP dual verification. Certifies ONLY the "
                        f"stated finite LP bound under: {lp_spec.transfer_theorem_note}"
                    ),
                ),
                supported=True,
                solver_id="exact_rational_lp_cert",
                target_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
                payload_json=payload_json,
                payload_sha256=compute_payload_sha256(payload_json),
            )

    m_sym = _SYM_BLOCK_RE.fullmatch(block)
    if m_sym is not None:
        try:
            sym_spec = SymbolicElimProblem.model_validate_json(m_sym.group(1))
        except ValidationError:
            sym_spec = None
        if sym_spec is not None:
            payload_json = sym_spec.model_dump_json()
            ring_label = "Z[x]" if sym_spec.modulus == 0 else f"F_{sym_spec.modulus}[x]"
            return EncodedSolverJob(
                encoder_id=encoder_id,
                encoder_version=encoder_version,
                source=pinned_source_from_problem(problem),
                statement_contract=OriginalStatementContract(
                    original_summary=problem.statement_summary,
                    canonical_target=(
                        f"PolyDetRootBound({ring_label}, "
                        f"req_roots={sym_spec.required_distinct_roots})"
                    ),
                    domain_description=f"Polynomial matrix determinant bound over {ring_label}",
                    quantifier_structure=f"Exact determinant degree vs root count in {ring_label}",
                    parameter_bounds=(
                        f"fixed matrix over {ring_label}; "
                        f"required_distinct_roots={sym_spec.required_distinct_roots}"
                    ),
                    implication_direction="bounded_obstruction_only",
                    reduction_scope=ReductionScope.BOUNDED_OBSTRUCTION_CHECK,
                    mapping_justification=(
                        "Validated embedded SymbolicElimProblem JSON with explicit non-vanishing "
                        f"note: {sym_spec.nonvanishing_coeff_note}"
                    ),
                    reduction_disclosure=(
                        "Encoder scope claim (NOT a proof certificate): dispatches exact FLINT "
                        f"determinant & degree bound in {ring_label}. Scope limited to declared "
                        f"conditions: {sym_spec.nonvanishing_coeff_note}"
                    ),
                ),
                supported=True,
                solver_id="symbolic_det_elimination",
                target_family=SolverFamily.SYMBOLIC_DET_ELIMINATION,
                payload_json=payload_json,
                payload_sha256=compute_payload_sha256(payload_json),
            )

    m_nauty = _NAUTY_BLOCK_RE.fullmatch(block)
    if m_nauty is not None:
        try:
            g_spec = GraphNautySpec.model_validate_json(m_nauty.group(1))
        except ValidationError:
            g_spec = None
        if g_spec is not None:
            arm_id = context.preferred_arm_id if context is not None else None
            if arm_id is not None and arm_id != "graph_nauty_enum":
                return encode_nauty_routed_arm(
                    problem,
                    g_spec,
                    arm_id=arm_id,
                    encoder_id=encoder_id,
                    encoder_version=encoder_version,
                )
            payload_json = g_spec.model_dump_json()
            is_ex = g_spec.max_graphs == 0
            return EncodedSolverJob(
                encoder_id=encoder_id,
                encoder_version=encoder_version,
                source=pinned_source_from_problem(problem),
                statement_contract=OriginalStatementContract(
                    original_summary=problem.statement_summary,
                    canonical_target=f"GraphNauty({g_spec.mode}, n={g_spec.vertices})",
                    domain_description=(
                        f"Isomorphism-free graphs on n={g_spec.vertices} "
                        f"(connected={g_spec.connected}, planar={g_spec.planar})"
                    ),
                    quantifier_structure=f"∃/∀ graph G on n={g_spec.vertices} ({g_spec.mode})",
                    parameter_bounds=(
                        f"n={g_spec.vertices}, edges=[{g_spec.min_edges}..{g_spec.max_edges}], "
                        f"max_graphs={g_spec.max_graphs} (unbounded n uncertified)"
                    ),
                    implication_direction=(
                        "bounded_obstruction_only" if is_ex else "refutation_only"
                    ),
                    reduction_scope=(
                        ReductionScope.BOUNDED_OBSTRUCTION_CHECK
                        if is_ex
                        else ReductionScope.FINITE_FALSIFICATION_REDUCTION
                    ),
                    mapping_justification=g_spec.class_coverage_justification,
                    reduction_disclosure=(
                        "Encoder scope claim (NOT a proof certificate): nauty + C++20 "
                        f"graph6_checker with independent verification for n={g_spec.vertices}."
                    ),
                ),
                supported=True,
                solver_id="graph_nauty_isomorph_free",
                target_family=SolverFamily.FINITE_COUNTEREXAMPLE,
                payload_json=payload_json,
                payload_sha256=compute_payload_sha256(payload_json),
            )

    m_sms = _SMS_BLOCK_RE.fullmatch(block)
    if m_sms is not None:
        try:
            sms_spec = SmsGraphSpec.model_validate_json(m_sms.group(1))
        except ValidationError:
            sms_spec = None
        if sms_spec is not None:
            arm_id = context.preferred_arm_id if context is not None else None
            if arm_id is not None and arm_id != "graph_sms_cdcl":
                return encode_sms_routed_arm(
                    problem,
                    sms_spec,
                    arm_id=arm_id,
                    encoder_id=encoder_id,
                    encoder_version=encoder_version,
                )
            return encode_sms_default_job(
                problem,
                sms_spec,
                encoder_id=encoder_id,
                encoder_version=encoder_version,
            )

    return None
