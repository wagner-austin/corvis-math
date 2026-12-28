"""Grounded exact FLINT/GMP rational PSD and Flag-Algebra / SOS certificate verifier."""

from __future__ import annotations

import hashlib
from collections.abc import Sequence
from enum import StrEnum
from pathlib import Path

import flint
from pydantic import BaseModel, Field

from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.solvers.contracts import ClaimScope
from math_engine.solvers.exact_lp_cert import ExactRational

ALLOWED_SDP_CLAIM_SCOPES: frozenset[ClaimScope] = frozenset(
    {ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, ClaimScope.REDUCTION}
)


class SdpModelKind(StrEnum):
    """Grounded mathematical semantics verified independently before accepting any SDP bound."""

    MANTEL_3V_FLAG_ALGEBRA = "mantel_3v_flag_algebra"
    FINITE_SOS_QUADRATIC_BOUND = "finite_sos_quadratic_bound"


def _fmpq_to_rational(val: flint.fmpq) -> ExactRational:
    return ExactRational(num=int(val.p), den=int(val.q))


class ExactPsdVerdict(BaseModel):
    """Exact rational PSD certification verdict via diagonal-pivoted LDL^T over Q."""

    model_config = STRICT_CONFIG

    is_psd: bool
    rank: int = Field(ge=0)
    pivots: tuple[ExactRational, ...] = ()
    negative_witness: tuple[ExactRational, ...] | None = None
    detail: str = Field(min_length=1)


class SdpGramBlockSpec(BaseModel):
    """Exact rational symmetric Gram matrix Q_i and per-basis projection matrices P_{i,h}."""

    model_config = STRICT_CONFIG

    block_id: str = Field(min_length=1)
    gram_matrix: tuple[tuple[ExactRational, ...], ...] = Field(min_length=1)
    basis_projections: tuple[tuple[tuple[ExactRational, ...], ...], ...] = Field(min_length=1)


class SdpLinearConstraintSpec(BaseModel):
    """Grounded rational linear constraint F_k(x_h) = rhs - sum_j coeffs[j] * x_{h,j}."""

    model_config = STRICT_CONFIG

    constraint_id: str = Field(min_length=1)
    multiplier: ExactRational
    nonnegative_multiplier: bool = False
    coeffs: tuple[ExactRational, ...] = Field(min_length=1)
    rhs: ExactRational
    evaluations: tuple[ExactRational, ...] = Field(min_length=1)


class ExactSdpFlagProblem(BaseModel):
    """Grounded exact rational Flag-Algebra/SOS upper bound: B - obj(h) = SOS(h) + lin(h) + s(h)."""

    model_config = STRICT_CONFIG

    model_kind: SdpModelKind
    problem_title: str = Field(min_length=1)
    basis_labels: tuple[str, ...] = Field(min_length=1)
    basis_points: tuple[tuple[ExactRational, ...], ...] = ()
    objective_values: tuple[ExactRational, ...] = Field(min_length=1)
    target_upper_bound: ExactRational
    gram_blocks: tuple[SdpGramBlockSpec, ...] = Field(min_length=1)
    linear_constraints: tuple[SdpLinearConstraintSpec, ...] = ()
    reduction_note: str = Field(min_length=1)
    requested_claim_scope: ClaimScope = ClaimScope.REDUCTION


class ExactSdpFlagCertificateArtifact(BaseModel):
    """Self-contained exact rational SDP/flag-algebra certificate sealed on disk."""

    model_config = STRICT_CONFIG

    problem_key: str = Field(min_length=1)
    problem: ExactSdpFlagProblem
    block_ranks: tuple[int, ...] = Field(min_length=1)
    slacks: tuple[ExactRational, ...] = Field(min_length=1)
    certificate_sha256: str = Field(min_length=64, max_length=64)
    claim_scope: ClaimScope


def _check_square_symmetric(
    matrix: Sequence[Sequence[ExactRational]],
    label: str,
) -> tuple[list[list[flint.fmpq]] | None, str]:
    n = len(matrix)
    if n == 0:
        return None, f"{label} matrix must be non-empty"
    grid: list[list[flint.fmpq]] = []
    for row in matrix:
        if len(row) != n:
            return None, f"{label} matrix is not square ({n}x{len(row)})"
        grid.append([entry.to_fmpq() for entry in row])
    for i in range(n):
        for j in range(i + 1, n):
            if grid[i][j] != grid[j][i]:
                return None, f"{label} matrix is asymmetric at ({i},{j})"
    return grid, "ok"


def verify_exact_rational_psd(matrix: Sequence[Sequence[ExactRational]]) -> ExactPsdVerdict:
    """Certify M >= 0 over exact Q via diagonal-pivoted LDL^T (supports rank-deficient PSD).

    When a symmetric matrix fails PSD, returns an explicit exact rational witness vector v
    such that v^T M v < 0.
    """
    grid, err = _check_square_symmetric(matrix, "Gram")
    if grid is None:
        return ExactPsdVerdict(is_psd=False, rank=0, detail=err)

    n = len(grid)
    zero = flint.fmpq(0)
    one = flint.fmpq(1)
    basis: list[list[flint.fmpq]] = [[one if i == j else zero for j in range(n)] for i in range(n)]
    pivots: list[ExactRational] = []

    for k in range(n):
        for i in range(k, n):
            if grid[i][i] < zero:
                witness = tuple(_fmpq_to_rational(v) for v in basis[i])
                return ExactPsdVerdict(
                    is_psd=False,
                    rank=k,
                    pivots=tuple(pivots),
                    negative_witness=witness,
                    detail=f"Negative exact Schur diagonal at step {k}: {grid[i][i]} < 0",
                )

        pivot_idx = -1
        for i in range(k, n):
            if grid[i][i] > zero:
                pivot_idx = i
                break

        if pivot_idx < 0:
            for i in range(k, n):
                for j in range(i + 1, n):
                    if grid[i][j] != zero:
                        sign = flint.fmpq(-1) if grid[i][j] > zero else one
                        witness_vec = [
                            basis[i][col] + sign * basis[j][col] for col in range(n)
                        ]
                        return ExactPsdVerdict(
                            is_psd=False,
                            rank=k,
                            pivots=tuple(pivots),
                            negative_witness=tuple(_fmpq_to_rational(v) for v in witness_vec),
                            detail=(
                                f"Zero diagonal with nonzero off-diagonal at ({i},{j}): "
                                f"{grid[i][j]}"
                            ),
                        )
            return ExactPsdVerdict(
                is_psd=True,
                rank=k,
                pivots=tuple(pivots),
                detail=f"Certified exact rational PSD (dim={n}, rank={k})",
            )

        if pivot_idx != k:
            grid[k], grid[pivot_idx] = grid[pivot_idx], grid[k]
            for row in grid:
                row[k], row[pivot_idx] = row[pivot_idx], row[k]
            basis[k], basis[pivot_idx] = basis[pivot_idx], basis[k]

        pivot = grid[k][k]
        pivots.append(_fmpq_to_rational(pivot))
        for i in range(k + 1, n):
            factor = grid[i][k] / pivot
            if factor == zero:
                continue
            for col in range(n):
                basis[i][col] = basis[i][col] - factor * basis[k][col]
            for j in range(i, n):
                updated = grid[i][j] - factor * grid[k][j]
                grid[i][j] = updated
                grid[j][i] = updated

    return ExactPsdVerdict(
        is_psd=True,
        rank=n,
        pivots=tuple(pivots),
        detail=f"Certified exact rational PD/PSD (dim={n}, rank={n})",
    )


def compute_sdp_problem_sha256(problem: ExactSdpFlagProblem) -> str:
    """Compute canonical SHA-256 fingerprint of an ExactSdpFlagProblem."""
    return hashlib.sha256(problem.model_dump_json().encode("utf-8")).hexdigest()


def _compute_grounded_k3_free_3v_flag_data() -> tuple[
    tuple[ExactRational, ...],
    tuple[tuple[tuple[ExactRational, ...], ...], ...],
]:
    """Independently compute exact edge densities and 1-vertex flag products on K3-free H_0..H_2."""
    # All 3 unlabeled K3-free 3-vertex simple graphs on V={0,1,2}: 0 edges, 1 edge, 2 edges.
    graphs: tuple[frozenset[tuple[int, int]], ...] = (
        frozenset(),
        frozenset({(0, 1)}),
        frozenset({(0, 1), (1, 2)}),
    )
    objectives: list[ExactRational] = []
    projections: list[tuple[tuple[ExactRational, ...], ...]] = []
    for edges in graphs:
        objectives.append(_fmpq_to_rational(flint.fmpq(len(edges), 3)))
        counts = [[0, 0], [0, 0]]
        for root in (0, 1, 2):
            others = [v for v in (0, 1, 2) if v != root]
            for u, w in ((others[0], others[1]), (others[1], others[0])):
                a = 1 if (min(root, u), max(root, u)) in edges else 0
                b = 1 if (min(root, w), max(root, w)) in edges else 0
                counts[a][b] += 1
        proj = tuple(
            tuple(_fmpq_to_rational(flint.fmpq(counts[r][c], 6)) for c in (0, 1))
            for r in (0, 1)
        )
        projections.append(proj)
    return tuple(objectives), tuple(projections)


def _verify_grounded_semantics(problem: ExactSdpFlagProblem) -> tuple[bool, str]:
    """Verify caller-supplied objectives, projections, and linear constraints are grounded."""
    num_basis = len(problem.basis_labels)
    if problem.model_kind is SdpModelKind.MANTEL_3V_FLAG_ALGEBRA:
        if problem.requested_claim_scope is not ClaimScope.REDUCTION:
            return (
                False,
                "mantel_3v_flag_algebra certifies an asymptotic flag-algebra reduction only "
                "(must use ClaimScope.REDUCTION, not finite obstruction or complete theorem)",
            )
        if problem.linear_constraints:
            return False, "mantel_3v_flag_algebra refuses ungrounded caller linear_constraints"
        if len(problem.gram_blocks) != 1:
            return False, "mantel_3v_flag_algebra expects exactly one 2x2 type-1 Gram block"
        expected_obj, expected_projs = _compute_grounded_k3_free_3v_flag_data()
        if problem.objective_values != expected_obj:
            return False, "mantel_3v_flag_algebra objective_values disagree with K3-free 3v graphs"
        if problem.gram_blocks[0].basis_projections != expected_projs:
            return (
                False,
                "mantel_3v_flag_algebra basis_projections disagree with exact 1-vertex flag table",
            )
        return True, "ok"

    # FINITE_SOS_QUADRATIC_BOUND: every basis config h is grounded to a rational point x_h in Q^d
    # with P_{i,h} = x_h x_h^T and linear constraints evaluated directly from coeffs & rhs.
    if len(problem.basis_points) != num_basis:
        return (
            False,
            f"finite_sos_quadratic_bound requires {num_basis} basis_points, "
            f"got {len(problem.basis_points)}",
        )
    dim = len(problem.basis_points[0])
    if dim == 0 or any(len(pt) != dim for pt in problem.basis_points):
        return False, "finite_sos_quadratic_bound basis_points must be non-empty equal-dimension"
    expected_outer: list[tuple[tuple[ExactRational, ...], ...]] = []
    for pt in problem.basis_points:
        pt_q = [v.to_fmpq() for v in pt]
        expected_outer.append(
            tuple(
                tuple(_fmpq_to_rational(pt_q[r] * pt_q[c]) for c in range(dim))
                for r in range(dim)
            )
        )
    expected_outer_t = tuple(expected_outer)
    for block in problem.gram_blocks:
        if block.basis_projections != expected_outer_t:
            return (
                False,
                f"Gram block {block.block_id!r} basis_projections do not match grounded x_h x_h^T",
            )
    zero = flint.fmpq(0)
    for con in problem.linear_constraints:
        if len(con.coeffs) != dim:
            return (
                False,
                f"Linear constraint {con.constraint_id!r} coeffs len {len(con.coeffs)} != {dim}",
            )
        if len(con.evaluations) != num_basis:
            return (
                False,
                f"Linear constraint {con.constraint_id!r} eval count {len(con.evaluations)} "
                f"!= basis count {num_basis}",
            )
        if con.nonnegative_multiplier and con.multiplier.to_fmpq() < zero:
            return (
                False,
                f"Linear constraint {con.constraint_id!r} requires nonnegative multiplier",
            )
        for h_idx, pt in enumerate(problem.basis_points):
            computed = con.rhs.to_fmpq() - sum(
                (a.to_fmpq() * x.to_fmpq() for a, x in zip(con.coeffs, pt, strict=True)),
                zero,
            )
            if con.evaluations[h_idx].to_fmpq() != computed:
                return (
                    False,
                    f"Linear constraint {con.constraint_id!r} eval[{h_idx}] disagrees with "
                    "rhs - coeffs.x_h",
                )
            if con.nonnegative_multiplier:
                if computed < zero:
                    return (
                        False,
                        f"Inequality constraint {con.constraint_id!r} violated at point {h_idx}: "
                        f"{computed} < 0",
                    )
            elif computed != zero:
                return (
                    False,
                    f"Equality constraint {con.constraint_id!r} nonzero at point {h_idx}: "
                    f"{computed}",
                )
    return True, "ok"


def evaluate_exact_sdp_problem(
    problem: ExactSdpFlagProblem,
) -> tuple[bool, tuple[int, ...], tuple[ExactRational, ...], str]:
    """Verify grounded semantics, exact PSD on all Gram blocks, and exact SOS/flag bound."""
    if problem.requested_claim_scope not in ALLOWED_SDP_CLAIM_SCOPES:
        return (
            False,
            (),
            (),
            f"Exact SDP certifier refuses claim_scope={problem.requested_claim_scope.value!r} "
            "(COMPLETE_THEOREM requires a Lean dual-kernel proof)",
        )
    num_basis = len(problem.basis_labels)
    if len(problem.objective_values) != num_basis:
        return (
            False,
            (),
            (),
            f"objective_values length {len(problem.objective_values)} != basis count {num_basis}",
        )
    grounded_ok, grounded_msg = _verify_grounded_semantics(problem)
    if not grounded_ok:
        return False, (), (), grounded_msg

    ranks: list[int] = []
    parsed_blocks: list[tuple[list[list[flint.fmpq]], list[list[list[flint.fmpq]]]]] = []
    for block in problem.gram_blocks:
        verdict = verify_exact_rational_psd(block.gram_matrix)
        if not verdict.is_psd:
            return (
                False,
                (),
                (),
                f"Gram block {block.block_id!r} failed exact PSD check: {verdict.detail}",
            )
        ranks.append(verdict.rank)
        gram_q, _ = _check_square_symmetric(block.gram_matrix, block.block_id)
        assert gram_q is not None
        dim = len(gram_q)
        projs_q: list[list[list[flint.fmpq]]] = []
        for h_idx, proj in enumerate(block.basis_projections):
            proj_q, _ = _check_square_symmetric(proj, f"{block.block_id}.proj[{h_idx}]")
            assert proj_q is not None
            if len(proj_q) != dim:
                return (
                    False,
                    (),
                    (),
                    f"Gram block {block.block_id!r} projection[{h_idx}] dim {len(proj_q)} != {dim}",
                )
            projs_q.append(proj_q)
        parsed_blocks.append((gram_q, projs_q))

    bound_q = problem.target_upper_bound.to_fmpq()
    slacks: list[ExactRational] = []
    for h_idx in range(num_basis):
        sos_val = flint.fmpq(0)
        for gram_q, projs_q in parsed_blocks:
            proj_q = projs_q[h_idx]
            dim = len(gram_q)
            for r in range(dim):
                for c in range(dim):
                    sos_val += gram_q[r][c] * proj_q[r][c]
        lin_val = flint.fmpq(0)
        for con in problem.linear_constraints:
            lin_val += con.multiplier.to_fmpq() * con.evaluations[h_idx].to_fmpq()
        slack_q = bound_q - problem.objective_values[h_idx].to_fmpq() - sos_val - lin_val
        if slack_q < flint.fmpq(0):
            return (
                False,
                (),
                (),
                f"Exact bound violated on basis {problem.basis_labels[h_idx]!r}: "
                f"slack={slack_q} < 0",
            )
        slacks.append(_fmpq_to_rational(slack_q))

    return (
        True,
        tuple(ranks),
        tuple(slacks),
        f"Exact FLINT PSD + grounded SOS bound verified across {num_basis} basis configs "
        f"(model={problem.model_kind.value}, blocks={len(ranks)}, ranks={ranks}, bound={bound_q})",
    )


def verify_exact_sdp_certificate(
    art: ExactSdpFlagCertificateArtifact,
    expected_problem: ExactSdpFlagProblem | None = None,
) -> tuple[bool, str]:
    """Fail-closed exact verifier for a persisted ExactSdpFlagCertificateArtifact."""
    if expected_problem is not None and art.problem != expected_problem:
        return False, "SDP certificate problem does not match expected ExactSdpFlagProblem"
    if art.claim_scope not in ALLOWED_SDP_CLAIM_SCOPES:
        return False, f"SDP certificate cannot claim scope {art.claim_scope.value!r}"
    if art.claim_scope is not art.problem.requested_claim_scope:
        return False, "SDP certificate claim_scope does not match problem.requested_claim_scope"
    expected_sha = compute_sdp_problem_sha256(art.problem)
    if art.certificate_sha256 != expected_sha:
        return False, "SDP certificate_sha256 mismatch against canonical problem payload"
    ok, ranks, slacks, detail = evaluate_exact_sdp_problem(art.problem)
    if not ok:
        return False, detail
    if art.block_ranks != ranks:
        return False, f"Forged block_ranks={art.block_ranks} != exact ranks={ranks}"
    if art.slacks != slacks:
        return False, "Forged slacks do not match exact FLINT recomputed slacks"
    return True, detail


def verify_sdp_receipt_on_disk(artifact_path: str, payload_path: str) -> tuple[bool, str]:
    """Fail-closed disk verifier for ExactSdpFlagCertificateArtifact against ExactSdpFlagProblem."""
    ap = Path(artifact_path)
    pp = Path(payload_path)
    if ap.is_symlink() or not ap.is_file():
        return False, f"SDP certificate missing or symlink: {artifact_path!r}"
    if pp.is_symlink() or not pp.is_file():
        return False, f"SDP problem payload missing or symlink: {payload_path!r}"
    try:
        art = ExactSdpFlagCertificateArtifact.model_validate_json(ap.read_text(encoding="utf-8"))
        prob = ExactSdpFlagProblem.model_validate_json(pp.read_text(encoding="utf-8"))
    except ValueError as exc:
        return False, f"Invalid SDP certificate or problem JSON: {exc}"
    return verify_exact_sdp_certificate(art, prob)
