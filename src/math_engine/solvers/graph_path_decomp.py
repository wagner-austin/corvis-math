"""Universally-quantified graph property encodings & independent exact verifiers.

First instance: Erdos #583 (Gallai path-decomposition conjecture) -- every edge-disjoint
decomposition of G into simple paths requires strictly more than `max_paths` paths.

Maintains strict zero-trust separation (Condition E2):
- `encode_universal_property_qcir` emits a `#QCIR-G14` 2QBF circuit for `smsg v2.2.0`
  using pure-universal directed paths + transitive total-order (`lt`) acyclicity.
- `encode_per_graph_property_cnf` independently constructs a concrete-edge DIMACS CNF
  using unary order-encoded vertex ranks (`ord[c][v][t]`), sharing zero encoder helpers
  with the QCIR producer, so `kissat` + `drat-trim` independently certifies every witness.
"""

from __future__ import annotations

import itertools
from collections.abc import Callable
from typing import Literal

from pydantic import BaseModel, Field

from math_engine.exec_core.contracts import STRICT_CONFIG

UniversalPropertyKind = Literal["path_decomposition_gt"]
PathEdges = tuple[tuple[int, int], ...]


class UniversalPropertySpec(BaseModel):
    """Typed universally-quantified property (exists G, for all D, D fails property)."""

    model_config = STRICT_CONFIG

    kind: UniversalPropertyKind = "path_decomposition_gt"
    max_paths: int = Field(ge=1, le=31)


def _encode_path_decomp_qcir(
    vertices: int, prop: UniversalPropertySpec, first_universal_var: int
) -> str:
    """Encode `exists G, forall D: D is NOT a <= max_paths simple-path decomposition of G`."""
    n = vertices
    k = prop.max_paths
    edges = tuple(itertools.combinations(range(n), 2))
    edge_var = {edge: idx for idx, edge in enumerate(edges, start=1)}
    next_id = max(len(edges) + 1, first_universal_var)

    def fresh() -> int:
        nonlocal next_id
        vid = next_id
        next_id += 1
        return vid

    u_vars: list[int] = []
    d_arc: dict[tuple[int, int, int], int] = {}
    for c in range(k):
        for u, v in edges:
            fwd = fresh()
            rev = fresh()
            d_arc[(c, u, v)] = fwd
            d_arc[(c, v, u)] = rev
            u_vars.extend((fwd, rev))

    lt_var: dict[tuple[int, int, int], int] = {}
    for c in range(k):
        for u, v in edges:
            vid = fresh()
            lt_var[(c, u, v)] = vid
            u_vars.append(vid)

    gates: list[str] = []

    def mk_and(lits: list[int]) -> int:
        gid = fresh()
        gates.append(f"{gid} = and({','.join(str(x) for x in lits)})")
        return gid

    def mk_or(lits: list[int]) -> int:
        gid = fresh()
        gates.append(f"{gid} = or({','.join(str(x) for x in lits)})")
        return gid

    valid_conj: list[int] = []

    # Edge-to-path exact partition linkage (only gates referencing existential edge vars).
    for u, v in edges:
        ev = edge_var[(u, v)]
        all_d = [lit for c in range(k) for lit in (d_arc[(c, u, v)], d_arc[(c, v, u)])]
        valid_conj.append(mk_or([-ev, *all_d]))
        for lit in all_d:
            valid_conj.append(mk_or([-lit, ev]))
        for a, b in itertools.combinations(all_d, 2):
            valid_conj.append(mk_or([-a, -b]))

    # Pure-universal simple-path constraints per path color c.
    for c in range(k):
        for u, v, w in itertools.combinations(range(n), 3):
            uv, vw, uw = lt_var[(c, u, v)], lt_var[(c, v, w)], lt_var[(c, u, w)]
            valid_conj.append(mk_or([-uv, -vw, uw]))
            valid_conj.append(mk_or([uv, vw, -uw]))
        for u, v in edges:
            uv = lt_var[(c, u, v)]
            valid_conj.append(mk_or([-d_arc[(c, u, v)], uv]))
            valid_conj.append(mk_or([-d_arc[(c, v, u)], -uv]))
        for v in range(n):
            others = [u for u in range(n) if u != v]
            for u1, u2 in itertools.combinations(others, 2):
                valid_conj.append(mk_or([-d_arc[(c, u1, v)], -d_arc[(c, u2, v)]]))
                valid_conj.append(mk_or([-d_arc[(c, v, u1)], -d_arc[(c, v, u2)]]))
        starts: list[int] = []
        for v in range(n):
            others = [u for u in range(n) if u != v]
            has_out = mk_or([d_arc[(c, v, w)] for w in others])
            has_in = mk_or([d_arc[(c, u, v)] for u in others])
            starts.append(mk_and([has_out, -has_in]))
        for v1, v2 in itertools.combinations(range(n), 2):
            valid_conj.append(mk_or([-starts[v1], -starts[v2]]))

    out_id = mk_or([-g for g in valid_conj])
    exist_list = ",".join(str(i) for i in range(1, len(edges) + 1))
    univ_list = ",".join(str(v) for v in u_vars)
    lines = [
        "#QCIR-G14",
        f"exists({exist_list})",
        f"forall({univ_list})",
        f"output({out_id})",
        *gates,
    ]
    return "\n".join(lines) + "\n"


_QCIR_ENCODERS: dict[
    UniversalPropertyKind, Callable[[int, UniversalPropertySpec, int], str]
] = {
    "path_decomposition_gt": _encode_path_decomp_qcir,
}


def encode_universal_property_qcir(
    vertices: int, prop: UniversalPropertySpec, *, first_universal_var: int
) -> str:
    """Build deterministic `#QCIR-G14` 2QBF circuit for `prop` with disjoint universal vars."""
    return _QCIR_ENCODERS[prop.kind](vertices, prop, first_universal_var)


def _encode_path_decomp_per_graph_cnf(
    vertices: int, edges: tuple[tuple[int, int], ...], prop: UniversalPropertySpec
) -> tuple[int, tuple[tuple[int, ...], ...]]:
    """Independently encode existence of a `<= max_paths` simple-path decomposition of G.

    Uses only G's concrete edge list and unary order-encoded vertex ranks `rank_ge[c, v, t]`
    (completely separate formulation from QCIR's tournament `lt` encoding).
    UNSAT certifies that every edge-disjoint path decomposition of G uses > `max_paths` paths.
    """
    if not edges:
        return 1, ((1, -1),)
    k = prop.max_paths
    adj: dict[int, list[int]] = {}
    for u, v in edges:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    active_verts = sorted(adj)
    for v in active_verts:
        adj[v].sort()

    next_var = 1
    arc: dict[tuple[int, int, int], int] = {}
    for c in range(k):
        for u, v in edges:
            arc[(c, u, v)] = next_var
            arc[(c, v, u)] = next_var + 1
            next_var += 2

    # Unary order encoding: rank_ge[(c, v, t)] <=> rank_c(v) >= t for t in 1..vertices-1.
    rank_levels = vertices - 1
    rank_ge: dict[tuple[int, int, int], int] = {}
    for c in range(k):
        for v in active_verts:
            for t in range(1, rank_levels + 1):
                rank_ge[(c, v, t)] = next_var
                next_var += 1

    has_out: dict[tuple[int, int], int] = {}
    has_in: dict[tuple[int, int], int] = {}
    is_start: dict[tuple[int, int], int] = {}
    for c in range(k):
        for v in active_verts:
            has_out[(c, v)] = next_var
            has_in[(c, v)] = next_var + 1
            is_start[(c, v)] = next_var + 2
            next_var += 3

    clauses: list[tuple[int, ...]] = []

    # 1. Every concrete edge appears in exact-1 (path, direction).
    for u, v in edges:
        lits = tuple(lit for c in range(k) for lit in (arc[(c, u, v)], arc[(c, v, u)]))
        clauses.append(lits)
        for a, b in itertools.combinations(lits, 2):
            clauses.append((-a, -b))

    for c in range(k):
        # 2. In-degree <= 1 and out-degree <= 1 at each active vertex.
        for v in active_verts:
            nbrs = adj[v]
            for u1, u2 in itertools.combinations(nbrs, 2):
                clauses.append((-arc[(c, u1, v)], -arc[(c, u2, v)]))
                clauses.append((-arc[(c, v, u1)], -arc[(c, v, u2)]))

        # 3. Order-encoded rank monotonicity and strict progression along every directed arc.
        for v in active_verts:
            for t in range(1, rank_levels):
                clauses.append((-rank_ge[(c, v, t + 1)], rank_ge[(c, v, t)]))
        for u, v in edges:
            for src, dst in ((u, v), (v, u)):
                a = arc[(c, src, dst)]
                clauses.append((-a, rank_ge[(c, dst, 1)]))
                clauses.append((-a, -rank_ge[(c, src, rank_levels)]))
                for t in range(1, rank_levels):
                    clauses.append((-a, -rank_ge[(c, src, t)], rank_ge[(c, dst, t + 1)]))

        # 4. At most one start vertex (has_out & ~has_in) per path c.
        for v in active_verts:
            out_arcs = tuple(arc[(c, v, w)] for w in adj[v])
            in_arcs = tuple(arc[(c, u, v)] for u in adj[v])
            ho = has_out[(c, v)]
            hi = has_in[(c, v)]
            st = is_start[(c, v)]
            for a in out_arcs:
                clauses.append((-a, ho))
            clauses.append((-ho, *out_arcs))
            for a in in_arcs:
                clauses.append((-a, hi))
            clauses.append((-hi, *in_arcs))
            clauses.append((-ho, hi, st))
        for v1, v2 in itertools.combinations(active_verts, 2):
            clauses.append((-is_start[(c, v1)], -is_start[(c, v2)]))

    return next_var - 1, tuple(clauses)


_PER_GRAPH_CNF_ENCODERS: dict[
    UniversalPropertyKind,
    Callable[
        [int, tuple[tuple[int, int], ...], UniversalPropertySpec],
        tuple[int, tuple[tuple[int, ...], ...]],
    ],
] = {
    "path_decomposition_gt": _encode_path_decomp_per_graph_cnf,
}


def encode_per_graph_property_cnf(
    vertices: int, edges: tuple[tuple[int, int], ...], prop: UniversalPropertySpec
) -> tuple[int, tuple[tuple[int, ...], ...]]:
    """Independently build the per-graph certificate-existence CNF for concrete graph G."""
    return _PER_GRAPH_CNF_ENCODERS[prop.kind](vertices, edges, prop)


def _is_simple_path_edge_set(vertices: int, path_edges: PathEdges) -> bool:
    """Return True iff `path_edges` is a non-empty simple path (connected, max deg <= 2, tree)."""
    if not path_edges:
        return False
    deg: dict[int, int] = {}
    p_adj: dict[int, list[int]] = {}
    seen_edges: set[tuple[int, int]] = set()
    for u, v in path_edges:
        if not (0 <= u < vertices and 0 <= v < vertices) or u == v:
            return False
        key = (u, v) if u < v else (v, u)
        if key in seen_edges:
            return False
        seen_edges.add(key)
        deg[u] = deg.get(u, 0) + 1
        deg[v] = deg.get(v, 0) + 1
        p_adj.setdefault(u, []).append(v)
        p_adj.setdefault(v, []).append(u)
    if any(d > 2 for d in deg.values()):
        return False
    # A non-empty simple path on m edges has exact m + 1 vertices and is connected.
    if len(deg) != len(seen_edges) + 1:
        return False
    start = next(iter(deg))
    visited: set[int] = {start}
    stack = [start]
    while stack:
        cur = stack.pop()
        for nxt in p_adj[cur]:
            if nxt not in visited:
                visited.add(nxt)
                stack.append(nxt)
    return len(visited) == len(deg)


def verify_path_decomposition_certificate(
    vertices: int,
    edges: tuple[tuple[int, int], ...],
    paths: tuple[PathEdges, ...],
    max_paths: int,
) -> bool:
    """Verify `paths` is an edge-disjoint decomposition of `edges` into <= `max_paths` paths."""
    if len(paths) > max_paths:
        return False
    expected = {(u, v) if u < v else (v, u) for u, v in edges}
    covered: set[tuple[int, int]] = set()
    for path in paths:
        if not _is_simple_path_edge_set(vertices, path):
            return False
        for u, v in path:
            key = (u, v) if u < v else (v, u)
            if key in covered:
                return False
            covered.add(key)
    return covered == expected


def _path_number_lower_bound(adj: list[set[int]]) -> int:
    """Sound lower bound on the minimum number of edge-disjoint simple paths covering `adj`."""
    odd_verts = 0
    max_deg = 0
    visited: set[int] = set()
    comp_lb = 0
    for v, nbrs in enumerate(adj):
        d = len(nbrs)
        if d == 0:
            continue
        if d > max_deg:
            max_deg = d
        if d & 1:
            odd_verts += 1
        if v not in visited:
            stack = [v]
            visited.add(v)
            has_odd = False
            while stack:
                cur = stack.pop()
                if len(adj[cur]) & 1:
                    has_odd = True
                for nxt in adj[cur]:
                    if nxt not in visited:
                        visited.add(nxt)
                        stack.append(nxt)
            comp_lb += 1 if has_odd else 2
    return max((max_deg + 1) // 2, odd_verts // 2, comp_lb)


def _greedy_path_decomposition(
    vertices: int, adj: list[set[int]], max_paths: int
) -> tuple[PathEdges, ...] | None:
    """Fast constructive maximal-path pass returning a verified decomposition if <= max_paths."""
    rem = [set(nbrs) for nbrs in adj]
    paths: list[PathEdges] = []
    while True:
        non_empty = [v for v in range(vertices) if rem[v]]
        if not non_empty:
            return tuple(paths)
        if len(paths) >= max_paths:
            return None
        odd = [v for v in non_empty if len(rem[v]) & 1]
        cur = min(odd, key=lambda v: len(rem[v])) if odd else min(
            non_empty, key=lambda v: len(rem[v])
        )
        used_v: set[int] = {cur}
        p_edges: list[tuple[int, int]] = []
        while True:
            cands = [w for w in rem[cur] if w not in used_v]
            if not cands:
                break
            nxt = max(cands, key=lambda w: (len(rem[w]), -w))
            rem[cur].remove(nxt)
            rem[nxt].remove(cur)
            p_edges.append((cur, nxt) if cur < nxt else (nxt, cur))
            used_v.add(nxt)
            cur = nxt
        paths.append(tuple(p_edges))


def _enumerate_simple_extensions(
    adj: list[set[int]], start: int, blocked: set[int]
) -> list[tuple[list[tuple[int, int]], set[int]]]:
    """Enumerate all simple paths starting at `start` avoiding `blocked` (longest first)."""
    results: list[tuple[list[tuple[int, int]], set[int]]] = [([], set())]

    def _dfs(cur: int, visited: set[int], acc: list[tuple[int, int]]) -> None:
        for nxt in sorted(adj[cur]):
            if nxt in visited or nxt in blocked:
                continue
            edge = (cur, nxt) if cur < nxt else (nxt, cur)
            visited.add(nxt)
            acc.append(edge)
            results.append((list(acc), set(visited) - {start}))
            _dfs(nxt, visited, acc)
            acc.pop()
            visited.remove(nxt)

    _dfs(start, {start}, [])
    results.sort(key=lambda item: len(item[0]), reverse=True)
    return results


def find_path_decomposition_exact(
    vertices: int, adj: list[set[int]], max_paths: int
) -> tuple[PathEdges, ...] | None:
    """Decide exact existence of a <= `max_paths` simple-path decomposition of `(vertices, adj)`.

    Returns a verified tuple of edge-disjoint simple paths if one exists, else `None`.
    """
    edges = tuple(
        (u, v) for u in range(vertices) for v in sorted(adj[u]) if u < v
    )
    if not edges:
        return ()
    if len(edges) <= max_paths:
        return tuple((e,) for e in edges)
    if _path_number_lower_bound(adj) > max_paths:
        return None

    greedy = _greedy_path_decomposition(vertices, adj, max_paths)
    if greedy is not None:
        assert verify_path_decomposition_certificate(vertices, edges, greedy, max_paths)
        return greedy

    rem = [set(nbrs) for nbrs in adj]
    chosen: list[PathEdges] = []

    def _bt(rem_edges: int, budget: int) -> bool:
        if rem_edges == 0:
            return True
        if rem_edges <= budget:
            for u in range(vertices):
                for v in sorted(rem[u]):
                    if u < v:
                        chosen.append(((u, v),))
            return True
        if _path_number_lower_bound(rem) > budget:
            return False
        # Pick the lexicographically smallest remaining edge; some path MUST cover it.
        u0 = next(u for u in range(vertices) if rem[u])
        v0 = min(rem[u0])
        rem[u0].remove(v0)
        rem[v0].remove(u0)
        right_exts = _enumerate_simple_extensions(rem, v0, {u0})
        for r_edges, r_verts in right_exts:
            for a, b in r_edges:
                rem[a].remove(b)
                rem[b].remove(a)
            left_exts = _enumerate_simple_extensions(rem, u0, {v0} | r_verts)
            for l_edges, _l_verts in left_exts:
                for a, b in l_edges:
                    rem[a].remove(b)
                    rem[b].remove(a)
                path = tuple([*l_edges, (u0, v0), *r_edges])
                chosen.append(path)
                if _bt(rem_edges - len(path), budget - 1):
                    return True
                chosen.pop()
                for a, b in l_edges:
                    rem[a].add(b)
                    rem[b].add(a)
            for a, b in r_edges:
                rem[a].add(b)
                rem[b].add(a)
        rem[u0].add(v0)
        rem[v0].add(u0)
        return False

    if not _bt(len(edges), max_paths):
        return None
    result = tuple(chosen)
    assert verify_path_decomposition_certificate(vertices, edges, result, max_paths)
    return result
