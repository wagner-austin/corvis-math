"""Strictly honest multi-catalog Auto-Encoders for Erdos, FC, Conjectures.io, OPG & arXiv.

Every encoder preserves pinned upstream source identity, original domain/quantifiers, parameter
bounds, implication direction, and explicit encoder scope claims (never proof certificates).
Unformalized prose or metadata-only catalog entries ALWAYS remain honestly `UNSUPPORTED`.
"""

from __future__ import annotations

from math_engine.catalog.models import CatalogId, PublicProblemProjection, SolverFamily
from math_engine.encoders.family_encoders import encode_verified_formal_family
from math_engine.encoders.models import (
    ENCODER_SCHEMA_VERSION,
    EncodedSolverJob,
    EncoderContext,
    OriginalStatementContract,
    ReductionScope,
    make_unsupported_job,
    pinned_source_from_problem,
)
from math_engine.encoders.prose_grammar import read_monotone_ap_free, read_ramsey_k3
from math_engine.encoders.structured_blocks import try_embedded_json_reductions
from math_engine.solvers.contracts import compute_payload_sha256
from math_engine.solvers.native_runner import NativeSearchSpec
from math_engine.solvers.sat_drat import encode_ramsey_r33_cnf


def _infer_domain_from_tags(problem: PublicProblemProjection, default_domain: str) -> str:
    if problem.domain_tags:
        return f"{default_domain} (tags: {', '.join(problem.domain_tags[:5])})"
    return default_domain




def _try_structured_reductions(
    problem: PublicProblemProjection,
    *,
    encoder_id: str,
    encoder_version: str,
    context: EncoderContext,
) -> EncodedSolverJob | None:
    family = encode_verified_formal_family(
        problem,
        encoder_id=encoder_id,
        encoder_version=encoder_version,
        context=context,
    )
    if family is not None:
        return family.job

    ramsey = read_ramsey_k3(problem.statement_summary)
    if ramsey is not None:
        n = ramsey.n
        if 3 <= n <= 10:
            sat_spec = encode_ramsey_r33_cnf(n)
            payload_json = sat_spec.model_dump_json()
            return EncodedSolverJob(
                encoder_id=encoder_id,
                encoder_version=encoder_version,
                source=pinned_source_from_problem(problem),
                statement_contract=OriginalStatementContract(
                    original_summary=problem.statement_summary,
                    canonical_target=f"Ramsey2Color(K_{n}, avoid=K_3)",
                    domain_description=f"2-colorings of complete graph K_{n} avoiding mono K_3",
                    quantifier_structure=(
                        f"∃ 2-coloring c : E(K_{n}) → {{0,1}} avoiding mono K_3"
                    ),
                    parameter_bounds=f"fixed vertex count n={n} only (unbounded n uncertified)",
                    implication_direction="bounded_obstruction_only",
                    reduction_scope=ReductionScope.BOUNDED_OBSTRUCTION_CHECK,
                    mapping_justification=(
                        f"Exact DIMACS CNF + equisatisfiable symmetry breaking for K_{n}."
                    ),
                    reduction_disclosure=(
                        "Encoder scope claim (NOT a proof certificate): dispatches CaDiCaL + "
                        f"drat-trim for fixed n={n}. Certifies ONLY n={n} (FINITE_WITNESS or "
                        "CERTIFIED_FINITE_OBSTRUCTION); never extrapolates to unbounded n."
                    ),
                ),
                supported=True,
                solver_id="sat_drat_symmetry",
                target_family=SolverFamily.SAT_DRAT_SYMMETRY,
                payload_json=payload_json,
                payload_sha256=compute_payload_sha256(payload_json),
            )

    ap_free = read_monotone_ap_free(problem.statement_summary)
    if ap_free is not None:
        n_val = ap_free.n
        if 3 <= n_val <= 16:
            nat_spec = NativeSearchSpec(
                mode="monotone_ap_perm", arg1=n_val, arg2="3", max_nodes=1_000_000
            )
            payload_json = nat_spec.model_dump_json()
            return EncodedSolverJob(
                encoder_id=encoder_id,
                encoder_version=encoder_version,
                source=pinned_source_from_problem(problem),
                statement_contract=OriginalStatementContract(
                    original_summary=problem.statement_summary,
                    canonical_target=f"Monotone3APFreePermutation(n={n_val})",
                    domain_description=f"Permutations of {{1..{n_val}}} avoiding monotone 3-APs",
                    quantifier_structure=(
                        f"∃ permutation π ∈ S_{n_val} avoiding monotone 3-term APs"
                    ),
                    parameter_bounds=(
                        f"fixed n={n_val}, max_nodes=1000000 (unbounded n uncertified)"
                    ),
                    implication_direction="refutation_only",
                    reduction_scope=ReductionScope.FINITE_FALSIFICATION_REDUCTION,
                    mapping_justification=(
                        f"Exact C++20 permutation backtracking search for fixed n={n_val}."
                    ),
                    reduction_disclosure=(
                        "Encoder scope claim (NOT a proof certificate): dispatches sandboxed "
                        f"C++20 backtracking search for fixed n={n_val}. A verified permutation "
                        "certifies FINITE_WITNESS for n only; node-cap or no-hit NEVER certifies "
                        "an unbounded theorem."
                    ),
                ),
                supported=True,
                solver_id="native_cpp_combinatorial",
                target_family=SolverFamily.FINITE_COUNTEREXAMPLE,
                payload_json=payload_json,
                payload_sha256=compute_payload_sha256(payload_json),
            )

    return try_embedded_json_reductions(
        problem,
        encoder_id=encoder_id,
        encoder_version=encoder_version,
        context=context,
    )


class _BaseCatalogAutoEncoder:
    """Shared fail-closed catalog encoder base ensuring unformalized prose stays UNSUPPORTED."""

    def __init__(
        self,
        *,
        catalog_id: CatalogId,
        encoder_id: str,
        default_domain: str,
        default_quantifiers: str,
        unsupported_reason: str,
    ) -> None:
        self._catalog_id = catalog_id
        self._encoder_id = encoder_id
        self._default_domain = default_domain
        self._default_quantifiers = default_quantifiers
        self._unsupported_reason = unsupported_reason

    @property
    def catalog_id(self) -> CatalogId:
        return self._catalog_id

    @property
    def encoder_id(self) -> str:
        return self._encoder_id

    @property
    def encoder_version(self) -> str:
        return ENCODER_SCHEMA_VERSION

    def encode(
        self,
        problem: PublicProblemProjection,
        *,
        context: EncoderContext | None = None,
    ) -> EncodedSolverJob:
        ctx = context if context is not None else EncoderContext()
        encoded = _try_structured_reductions(
            problem,
            encoder_id=self._encoder_id,
            encoder_version=self.encoder_version,
            context=ctx,
        )
        if encoded is not None:
            return encoded
        return make_unsupported_job(
            problem,
            encoder_id=self._encoder_id,
            encoder_version=self.encoder_version,
            domain_description=_infer_domain_from_tags(problem, self._default_domain),
            quantifier_structure=self._default_quantifiers,
            reason=self._unsupported_reason,
        )


def build_erdos_encoder() -> _BaseCatalogAutoEncoder:
    return _BaseCatalogAutoEncoder(
        catalog_id=CatalogId.ERDOS_PROBLEMS,
        encoder_id="erdos_problems_encoder",
        default_domain="Erdos Problems catalog conjecture",
        default_quantifiers="Metadata-only YAML record; quantifiers require primary readback",
        unsupported_reason=(
            "Erdos Problems YAML carries metadata/tags only without formal statement or "
            "verified local StatementLock"
        ),
    )


def build_formal_conjectures_encoder() -> _BaseCatalogAutoEncoder:
    return _BaseCatalogAutoEncoder(
        catalog_id=CatalogId.FORMAL_CONJECTURES,
        encoder_id="formal_conjectures_encoder",
        default_domain="Formal Conjectures Lean 4 declaration",
        default_quantifiers="Formal Lean declaration (not yet bound to local StatementLock)",
        unsupported_reason=(
            "Formal Conjectures entry has no verified local StatementLock in EncoderContext "
            "and no embedded finite/LP/symbolic/equational reduction specification"
        ),
    )


def build_conjectures_io_encoder() -> _BaseCatalogAutoEncoder:
    return _BaseCatalogAutoEncoder(
        catalog_id=CatalogId.CONJECTURES_IO,
        encoder_id="conjectures_io_encoder",
        default_domain="Conjectures.io formalized/prose conjecture",
        default_quantifiers="Asymptotic/general conjecture statement without finite reduction",
        unsupported_reason=(
            "Conjectures.io statement lacks a verified local StatementLock or exact "
            "parameterized finite/LP/symbolic reduction"
        ),
    )


def build_opg_encoder() -> _BaseCatalogAutoEncoder:
    return _BaseCatalogAutoEncoder(
        catalog_id=CatalogId.OPEN_PROBLEM_GARDEN,
        encoder_id="open_problem_garden_encoder",
        default_domain="Open Problem Garden prose conjecture",
        default_quantifiers="Unformalized prose statement",
        unsupported_reason=(
            "Open Problem Garden entry is prose-only without a formal machine-checkable reduction"
        ),
    )


def build_arxiv_encoder() -> _BaseCatalogAutoEncoder:
    return _BaseCatalogAutoEncoder(
        catalog_id=CatalogId.ARXIV_CONJECTURES,
        encoder_id="arxiv_conjectures_encoder",
        default_domain="arXiv preprint conjecture abstract",
        default_quantifiers="Unformalized preprint abstract quantifiers",
        unsupported_reason=(
            "arXiv abstract is prose-only without an exact formalized statement or finite reduction"
        ),
    )
