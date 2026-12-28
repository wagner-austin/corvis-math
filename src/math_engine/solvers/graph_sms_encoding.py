"""Typed schemas, S_n-invariant CNF encoder, and lex-minimality clause checker for SMS.

Matches pinned `markirch/sat-modulo-symmetries` (`v2.2.0`, commit `0f53aae5`) edge variable
numbering `1..n*(n-1)/2` in lex order `(0,1), (0,2), ..., (n-2,n-1)` and strictly validates
every `(clause, permutation)` entry in `sym_clauses.json`.
"""

from __future__ import annotations

import itertools
from typing import Literal

from pydantic import BaseModel, Field, model_validator

from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.solvers.graph_nauty_verify import (
    ForbiddenSubgraph,
    _is_none,
    decode_graph6_python,
)
from math_engine.solvers.graph_path_decomp import UniversalPropertySpec
from math_engine.solvers.path_decomp_targets import PathDecompTargetVariant

SmsGraphMode = Literal[
    "ramsey_avoid",
    "extremal_forbid",
    "chromatic_girth",
    "universal_property",
]
SmsOutcomeKind = Literal["sat_witness", "unsat_sms_drat", "unsat_sms_oracle"]


def parse_smsg_graph6_output(stdout: str, vertices: int) -> str | None:
    """Extract the first syntactically valid graph6 witness of exact order `vertices`."""
    expected_len = 1 + ((vertices * (vertices - 1) // 2 + 5) // 6)
    expected_head = chr(vertices + 63)
    for raw_line in stdout.splitlines():
        token = raw_line.strip()
        if (
            len(token) != expected_len
            or token[0] != expected_head
            or any(c.isspace() for c in token)
        ):
            continue
        try:
            decode_graph6_python(token)
        except ValueError:
            continue
        return token
    return None


def build_smsg_cmd(
    smsg_bin: str,
    spec: SmsGraphSpec,
    base_cnf: str,
    sym_json: str,
    *,
    qcir_path: str | None = None,
) -> list[str]:
    """Build deterministic `smsg` v2.2.0 command line matching `SmsGraphSpec`."""
    cmd = [
        smsg_bin,
        "-v",
        str(spec.vertices),
        "--dimacs",
        base_cnf,
        "--graph-format",
        "2",
        "--cutoff",
        str(spec.minimality_cutoff),
        "--sym-break-clauses",
        sym_json,
    ]
    if spec.connected:
        cmd.append("--connected")
    if spec.planar:
        cmd.append("--planar")
    if spec.mode == "chromatic_girth":
        assert spec.min_chromatic is not None
        cmd.extend(["--min-chromatic-number", str(spec.min_chromatic)])
    elif spec.mode == "universal_property":
        if qcir_path is None:
            raise ValueError("universal_property mode requires qcir_path for smsg --qcir")
        cmd.extend(["--qcir", qcir_path, "--polarity-hasing"])
    return cmd


class SmsGraphSpec(BaseModel):
    """Typed S_n-invariant graph search specification for `smsg` v2.2.0 + zero-trust replay."""

    model_config = STRICT_CONFIG

    mode: SmsGraphMode
    vertices: int = Field(ge=3, le=62)
    min_edges: int = Field(default=0, ge=0)
    max_edges: int | None = Field(default=None, ge=0)
    min_degree: int | None = Field(default=None, ge=0)
    max_degree: int | None = Field(default=None, ge=0)
    connected: bool = False
    planar: bool = False
    clique_size: int | None = Field(default=None, ge=2, le=16)
    indep_size: int | None = Field(default=None, ge=2, le=16)
    forbidden_subgraph: ForbiddenSubgraph | None = None
    target_min_edges: int | None = Field(default=None, ge=0)
    min_girth: int | None = Field(default=None, ge=3, le=16)
    min_chromatic: int | None = Field(default=None, ge=2, le=12)
    universal_property: UniversalPropertySpec | None = Field(default=None, exclude_if=_is_none)
    witness_edges: tuple[tuple[int, int], ...] | None = Field(default=None, exclude_if=_is_none)
    lean_disproof_target: PathDecompTargetVariant | None = Field(default=None, exclude_if=_is_none)
    minimality_cutoff: int = Field(default=0, ge=0)
    oracle_cross_check: bool = False
    class_symmetry_justification: str = Field(min_length=20)

    @model_validator(mode="after")
    def _validate_spec(self) -> SmsGraphSpec:
        max_possible = self.vertices * (self.vertices - 1) // 2
        if self.min_edges > max_possible:
            raise ValueError(f"min_edges={self.min_edges} exceeds K_{self.vertices} edges")
        if self.max_edges is not None and self.max_edges < self.min_edges:
            raise ValueError(f"max_edges={self.max_edges} < min_edges={self.min_edges}")
        if self.min_degree is not None and self.min_degree >= self.vertices:
            raise ValueError(f"min_degree={self.min_degree} >= vertices={self.vertices}")
        if self.max_degree is not None and self.max_degree >= self.vertices:
            raise ValueError(f"max_degree={self.max_degree} >= vertices={self.vertices}")
        if (
            self.min_degree is not None
            and self.max_degree is not None
            and self.max_degree < self.min_degree
        ):
            raise ValueError(f"max_degree={self.max_degree} < min_degree={self.min_degree}")
        if self.oracle_cross_check and self.vertices > 8:
            raise ValueError("oracle_cross_check requires vertices <= 8 for bounded exact oracle")
        if self.witness_edges is not None:
            for u, v in self.witness_edges:
                if u < 0 or v >= self.vertices or u >= v:
                    raise ValueError(
                        f"witness_edges entry ({u}, {v}) must satisfy 0 <= u < v < {self.vertices}"
                    )
            if self.witness_edges != tuple(sorted(set(self.witness_edges))):
                raise ValueError("witness_edges must be strictly sorted and deduplicated")
        if self.mode == "universal_property":
            if self.universal_property is None:
                raise ValueError("universal_property mode requires universal_property spec")
            if any(
                v is not None
                for v in (
                    self.clique_size,
                    self.indep_size,
                    self.forbidden_subgraph,
                    self.target_min_edges,
                    self.min_girth,
                    self.min_chromatic,
                )
            ):
                raise ValueError("universal_property mode forbids fixed-mode predicate fields")
            return self
        if self.lean_disproof_target is not None:
            raise ValueError(f"mode={self.mode!r} forbids lean_disproof_target")
        if self.universal_property is not None:
            raise ValueError(f"mode={self.mode!r} forbids universal_property")
        if self.mode == "ramsey_avoid":
            if self.clique_size is None or self.indep_size is None:
                raise ValueError("ramsey_avoid requires clique_size and indep_size")
        elif self.mode == "extremal_forbid":
            if self.forbidden_subgraph is None or self.target_min_edges is None:
                raise ValueError("extremal_forbid requires forbidden_subgraph and target_min_edges")
        elif self.min_girth is None or self.min_chromatic is None:
            raise ValueError("chromatic_girth requires min_girth and min_chromatic")
        return self


class SmsSymClausesDoc(BaseModel):
    """Strict schema matching `smsg --sym-break-clauses` JSON output."""

    model_config = STRICT_CONFIG

    sym_clauses: tuple[tuple[tuple[tuple[int, int, int], ...], tuple[int, ...]], ...]


class SmsOracleCheckResult(BaseModel):
    """Independent small-n `nauty-geng` (+ `nauty-planarg`) ground-truth cross-check."""

    model_config = STRICT_CONFIG

    oracle_tool: Literal["nauty-geng", "nauty-geng+nauty-planarg"]
    checked_isomorph_classes: int = Field(ge=0)
    oracle_found_witness: bool
    oracle_sample_graph6: str | None = None


class SmsArtifact(BaseModel):
    """Immutable SMS artifact binding base CNF, witness or verified sym-clauses + DRAT proof."""

    model_config = STRICT_CONFIG

    problem_key: str = Field(min_length=1)
    spec: SmsGraphSpec
    outcome_kind: SmsOutcomeKind
    base_cnf_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    qcir_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    witness_graph6: str | None = None
    canonical_graph6: str | None = None
    witness_edges: tuple[tuple[int, int], ...] = ()
    witness_refutation_cnf_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    witness_refutation_drat_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    witness_refutation_lrat_sha256: str | None = Field(
        default=None, pattern=r"^[0-9a-f]{64}$", exclude_if=_is_none
    )
    lean_disproof_target: PathDecompTargetVariant | None = Field(default=None, exclude_if=_is_none)
    lean_disproof_proof_sha256: str | None = Field(
        default=None, pattern=r"^[0-9a-f]{64}$", exclude_if=_is_none
    )
    lean_disproof_report_sha256: str | None = Field(
        default=None, pattern=r"^[0-9a-f]{64}$", exclude_if=_is_none
    )
    lean_disproof_receipt_sha256: str | None = Field(
        default=None, pattern=r"^[0-9a-f]{64}$", exclude_if=_is_none
    )
    sym_clauses_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    sym_clause_count: int = Field(default=0, ge=0)
    augmented_cnf_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    drat_proof_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    oracle_check: SmsOracleCheckResult | None = None
    smsg_binary_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")


def is_pure_cnf_certifiable(spec: SmsGraphSpec) -> bool:
    """Return True iff `encode_sms_spec_to_cnf(spec)` captures the exact predicate with no
    opaque SMS propagators, allowing standalone DRAT certification of `base.cnf + sym_clauses`.
    """
    return (
        not spec.connected
        and not spec.planar
        and spec.mode in {"ramsey_avoid", "extremal_forbid"}
    )


def edge_order_undirected(vertices: int) -> tuple[tuple[int, int], ...]:
    """Return canonical SMS undirected edge ordering `(0,1), (0,2), ..., (n-2,n-1)`."""
    return tuple(itertools.combinations(range(vertices), 2))


def _add_at_most_k_sinz(
    lits: tuple[int, ...],
    k: int,
    clauses: list[tuple[int, ...]],
    next_var: int,
) -> int:
    """Encode `sum(lits) <= k` via exact Sinz sequential counter; returns updated `next_var`."""
    m = len(lits)
    if k >= m:
        return next_var
    if k < 0:
        # Emit complementary unit clauses instead of a raw empty clause `0` so `drat-trim`
        # verifies with strict exit code 0 (never `trivial UNSAT` rc=1).
        clauses.append((lits[0],))
        clauses.append((-lits[0],))
        return next_var
    if k == 0:
        for lit in lits:
            clauses.append((-lit,))
        return next_var
    s: list[list[int]] = []
    for _ in range(m - 1):
        row = list(range(next_var, next_var + k))
        next_var += k
        s.append(row)
    clauses.append((-lits[0], s[0][0]))
    for j in range(1, k):
        clauses.append((-s[0][j],))
    for i in range(1, m - 1):
        clauses.append((-lits[i], s[i][0]))
        clauses.append((-s[i - 1][0], s[i][0]))
        for j in range(1, k):
            clauses.append((-lits[i], -s[i - 1][j - 1], s[i][j]))
            clauses.append((-s[i - 1][j], s[i][j]))
        clauses.append((-lits[i], -s[i - 1][k - 1]))
    clauses.append((-lits[m - 1], -s[m - 2][k - 1]))
    return next_var


def _add_at_least_k_sinz(
    lits: tuple[int, ...],
    k: int,
    clauses: list[tuple[int, ...]],
    next_var: int,
) -> int:
    if k <= 0:
        return next_var
    return _add_at_most_k_sinz(tuple(-lit for lit in lits), len(lits) - k, clauses, next_var)


def _add_forbidden_subgraph_clauses(
    n: int,
    edge_var: dict[tuple[int, int], int],
    forb: ForbiddenSubgraph,
    clauses: list[tuple[int, ...]],
) -> None:
    def ev(u: int, v: int) -> int:
        return edge_var[(u, v) if u < v else (v, u)]

    if forb in {"C3", "C3_C4"}:
        for a, b, c in itertools.combinations(range(n), 3):
            clauses.append((-ev(a, b), -ev(b, c), -ev(a, c)))
    if forb in {"C4", "C3_C4"}:
        for a, b, c, d in itertools.combinations(range(n), 4):
            clauses.append((-ev(a, b), -ev(b, c), -ev(c, d), -ev(d, a)))
            clauses.append((-ev(a, b), -ev(b, d), -ev(d, c), -ev(c, a)))
            clauses.append((-ev(a, c), -ev(c, b), -ev(b, d), -ev(d, a)))
    if forb == "K4":
        for quad in itertools.combinations(range(n), 4):
            clauses.append(tuple(-ev(u, v) for u, v in itertools.combinations(quad, 2)))
    if forb == "K23":
        verts = set(range(n))
        for u, v in itertools.combinations(range(n), 2):
            rest = sorted(verts - {u, v})
            for a, b, c in itertools.combinations(rest, 3):
                clauses.append(
                    (-ev(u, a), -ev(u, b), -ev(u, c), -ev(v, a), -ev(v, b), -ev(v, c))
                )


def encode_sms_spec_to_cnf(spec: SmsGraphSpec) -> tuple[int, tuple[tuple[int, ...], ...]]:
    """Deterministically encode `SmsGraphSpec` to an S_n-invariant DIMACS CNF.

    Edge variables `1..n*(n-1)/2` follow exact SMS lex order. Any cardinality auxiliary
    variables start at `n*(n-1)/2 + 1`, keeping the projected graph language S_n-invariant.
    """
    n = spec.vertices
    edges = edge_order_undirected(n)
    edge_var = {edge: idx for idx, edge in enumerate(edges, start=1)}
    next_var = len(edges) + 1
    clauses: list[tuple[int, ...]] = []

    if spec.mode == "ramsey_avoid":
        assert spec.clique_size is not None and spec.indep_size is not None
        for combo in itertools.combinations(range(n), spec.clique_size):
            clauses.append(tuple(-edge_var[(a, b)] for a, b in itertools.combinations(combo, 2)))
        for combo in itertools.combinations(range(n), spec.indep_size):
            clauses.append(tuple(edge_var[(a, b)] for a, b in itertools.combinations(combo, 2)))
    elif spec.mode == "extremal_forbid":
        assert spec.forbidden_subgraph is not None and spec.target_min_edges is not None
        _add_forbidden_subgraph_clauses(n, edge_var, spec.forbidden_subgraph, clauses)
    elif spec.mode == "chromatic_girth":
        assert spec.min_girth is not None
        if spec.min_girth >= 4:
            _add_forbidden_subgraph_clauses(n, edge_var, "C3", clauses)
        if spec.min_girth >= 5:
            _add_forbidden_subgraph_clauses(n, edge_var, "C4", clauses)

    eff_min_edges = spec.min_edges
    if spec.mode == "extremal_forbid" and spec.target_min_edges is not None:
        eff_min_edges = max(eff_min_edges, spec.target_min_edges)
    eff_max_edges = spec.max_edges
    if spec.planar:
        euler_cap = max(0, 3 * n - 6)
        eff_max_edges = euler_cap if eff_max_edges is None else min(eff_max_edges, euler_cap)

    all_edge_lits = tuple(range(1, len(edges) + 1))
    next_var = _add_at_least_k_sinz(all_edge_lits, eff_min_edges, clauses, next_var)
    if eff_max_edges is not None:
        next_var = _add_at_most_k_sinz(all_edge_lits, eff_max_edges, clauses, next_var)

    if spec.min_degree is not None or spec.max_degree is not None:
        for v in range(n):
            inc = tuple(edge_var[(u, v) if u < v else (v, u)] for u in range(n) if u != v)
            if spec.min_degree is not None:
                next_var = _add_at_least_k_sinz(inc, spec.min_degree, clauses, next_var)
            if spec.max_degree is not None:
                next_var = _add_at_most_k_sinz(inc, spec.max_degree, clauses, next_var)

    if not clauses:
        clauses.append((1, -1))
    return next_var - 1, tuple(clauses)


def verify_sms_sym_clauses_json(
    raw_json: str, vertices: int
) -> tuple[bool, tuple[tuple[int, ...], ...], str]:
    """Independently prove every `(clause, perm)` in `sym_clauses.json` is lex-minimality sound.

    For every entry, proves every graph falsifying `clause` is strictly lex-greater than its
    `perm`-image, then translates verified clauses into DIMACS edge-variable clauses.
    """
    try:
        doc = SmsSymClausesDoc.model_validate_json(raw_json)
    except ValueError as exc:
        return False, (), f"Malformed sym_clauses.json: {exc}"

    order = edge_order_undirected(vertices)
    edge_var = {edge: idx for idx, edge in enumerate(order, start=1)}
    expected_perm_sorted = list(range(vertices))
    dimacs_clauses: list[tuple[int, ...]] = []

    def norm_edge(u: int, v: int) -> tuple[int, int]:
        return (u, v) if u < v else (v, u)

    for idx, (clause, perm) in enumerate(doc.sym_clauses):
        if len(perm) != vertices or sorted(perm) != expected_perm_sorted:
            return False, (), f"sym_clauses[{idx}]: invalid permutation over 0..{vertices - 1}"
        if not clause:
            return False, (), f"sym_clauses[{idx}]: empty symmetry clause refused"

        values: dict[tuple[int, int], bool] = {}
        dimacs_lits: list[int] = []
        for sign, u, v in clause:
            if sign not in (-1, 1) or not (0 <= u < vertices and 0 <= v < vertices) or u == v:
                return False, (), f"sym_clauses[{idx}]: invalid edge literal {(sign, u, v)}"
            key = norm_edge(u, v)
            forced = sign == -1
            if key in values and values[key] != forced:
                return False, (), f"sym_clauses[{idx}]: opposite literals on edge {key}"
            values[key] = forced
            dimacs_lits.append(sign * edge_var[key])

        strictly_greater = False
        for original in order:
            u, v = original
            mapped = norm_edge(perm[u], perm[v])
            if mapped == original:
                continue
            left = values.get(original)
            right = values.get(mapped)
            if left is not True and right is not False:
                return (
                    False,
                    (),
                    f"sym_clauses[{idx}]: completion can be smaller than its permutation",
                )
            if left is True and right is False:
                strictly_greater = True
                break
            if left is True:
                values[mapped] = True
            else:
                values[original] = False
        if not strictly_greater:
            return False, (), f"sym_clauses[{idx}]: completion can equal its permutation"
        dimacs_clauses.append(tuple(dimacs_lits))

    return True, tuple(dimacs_clauses), f"Verified {len(dimacs_clauses)} SMS symmetry clauses"
