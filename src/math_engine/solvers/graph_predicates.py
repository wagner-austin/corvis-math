"""Pure Python graph structural predicates shared by nauty and SMS verifiers."""

from __future__ import annotations

import itertools


def _is_connected(n: int, adj: list[set[int]]) -> bool:
    seen: set[int] = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def _is_bipartite(n: int, adj: list[set[int]]) -> bool:
    color: dict[int, int] = {}
    for start in range(n):
        if start in color:
            continue
        color[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in color:
                    color[v] = 1 - color[u]
                    stack.append(v)
                elif color[v] == color[u]:
                    return False
    return True


def _has_clique_py(n: int, adj: list[set[int]], k: int) -> bool:
    return any(
        all(b in adj[a] for a, b in itertools.combinations(combo, 2))
        for combo in itertools.combinations(range(n), k)
    )


def _has_indep_py(n: int, adj: list[set[int]], k: int) -> bool:
    return any(
        all(b not in adj[a] for a, b in itertools.combinations(combo, 2))
        for combo in itertools.combinations(range(n), k)
    )


def _has_common_neighbors_at_least(n: int, adj: list[set[int]], threshold: int) -> bool:
    for u in range(n):
        for v in range(u + 1, n):
            if len(adj[u] & adj[v]) >= threshold:
                return True
    return False


def _girth_py(n: int, adj: list[set[int]]) -> int | None:
    best: int | None = None
    for s in range(n):
        dist: dict[int, int] = {s: 0}
        parent: dict[int, int] = {}
        queue = [s]
        for u in queue:
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    queue.append(v)
                elif parent.get(u) != v:
                    cyc = dist[u] + dist[v] + 1
                    if best is None or cyc < best:
                        best = cyc
    return best


def _is_k_colorable_py(n: int, adj: list[set[int]], k: int) -> bool:
    colors = [-1] * n

    def _bt(v: int) -> bool:
        if v == n:
            return True
        used = {colors[u] for u in adj[v] if colors[u] >= 0}
        for c in range(k):
            if c not in used:
                colors[v] = c
                if _bt(v + 1):
                    return True
        colors[v] = -1
        return False

    return _bt(0)
