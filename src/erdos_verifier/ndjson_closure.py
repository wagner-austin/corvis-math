"""Dependency-closure traversal for Lean 4 NDJSON certificates.

Provides two iterative closures over a parsed `ExportedEnvironment`:
1. `compute_dependency_closure`: full transitive constant, axiom, quot, and safety closure
   used for locked-statement verification, core axiom/quot checks, unsafe/partial checks,
   raw bypass checks (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`), and target
   declaration leakage checks.
2. `compute_proof_dependency_closure`: boundary-stopped proof closure starting strictly from
   a target theorem's proof term (never its statement type expression). Every constant
   referenced by the proof or by any declaration outside `statement_closure` is recorded
   before expansion stops at `statement_closure`. Directly citing an excluded premise that
   lies in `statement_closure` is therefore recorded and refused, while invoking a
   non-forbidden declaration `H` from `statement_closure` does not expand `H` further even if
   `H`'s own locked definition depends on an excluded premise. For `H` in `statement_closure`
   this matches the in-container owned-module audit (`erdos_verifier.lean_constant_audit`),
   whereas the in-container audit follows only `owned_modules=(proof_module,)` and therefore
   also stops at an imported helper outside `statement_closure` where the host proof closure
   keeps traversing; a target declaration hidden behind an import is caught by the host
   full-closure gate and not by the in-container audit.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence

from erdos_verifier.ndjson_parse import (
    ExportCertificateError,
    ExportDecl,
    ExportedEnvironment,
    ExprNode,
    NameSegments,
    dotted_to_segments,
    format_name_segments,
)

__all__ = [
    "compute_dependency_closure",
    "compute_proof_dependency_closure",
    "compute_statement_closure_excluded_premises",
    "expr_direct_children",
    "filter_closure_excluded_premises",
]


def expr_direct_children(node: ExprNode) -> tuple[int, ...]:
    """Return direct child expression ids of an `ExprNode`."""
    if node.kind in {"app", "lam", "forallE"}:
        return (node.int_a, node.int_b)
    if node.kind == "letE":
        return (node.int_a, node.int_b, node.int_c)
    if node.kind == "proj":
        return (node.int_b,)
    if node.kind == "mdata":
        return (node.int_a,)
    return ()


def _collect_expr_constants(
    env: ExportedEnvironment, root_expr_ids: Sequence[int], visited_exprs: set[int]
) -> set[NameSegments]:
    found: set[NameSegments] = set()
    stack = list(root_expr_ids)
    while stack:
        eid = stack.pop()
        if eid in visited_exprs:
            continue
        if eid not in env.exprs:
            raise ExportCertificateError(f"Dangling expr id {eid} in export")
        visited_exprs.add(eid)
        node = env.exprs[eid]
        if node.kind in {"const", "proj"}:
            found.add(node.str_segments)
        for child_id in expr_direct_children(node):
            if child_id not in visited_exprs:
                stack.append(child_id)
    return found


def _decl_direct_refs(
    env: ExportedEnvironment, decl: ExportDecl, visited_exprs: set[int]
) -> set[NameSegments]:
    expr_roots = [decl.type_expr, *decl.extra_exprs]
    if decl.value_expr is not None:
        expr_roots.append(decl.value_expr)
    refs = _collect_expr_constants(env, expr_roots, visited_exprs)
    refs.update(decl.all_segments)
    refs.update(decl.extra_ref_segments)
    return refs


def compute_dependency_closure(
    env: ExportedEnvironment, root_segs: NameSegments
) -> tuple[
    frozenset[NameSegments],
    frozenset[NameSegments],
    frozenset[NameSegments],
    frozenset[NameSegments],
]:
    """Compute the full transitive constant, axiom, quot, and unsafe closure from `root_segs`."""
    if root_segs not in env.decls:
        raise ExportCertificateError(
            f"Declaration {format_name_segments(root_segs)!r} missing from NDJSON export"
        )
    visited_decls: set[NameSegments] = set()
    visited_exprs: set[int] = set()
    all_constants: set[NameSegments] = set()
    axioms: set[NameSegments] = set()
    quots: set[NameSegments] = set()
    unsafe_or_partial: set[NameSegments] = set()
    queue: list[NameSegments] = [root_segs]
    while queue:
        cur = queue.pop()
        all_constants.add(cur)
        if cur in visited_decls:
            continue
        visited_decls.add(cur)
        decl = env.decls.get(cur)
        if decl is None:
            continue
        if decl.kind == "axiom":
            axioms.add(cur)
        elif decl.kind == "quot":
            quots.add(cur)
        if decl.is_unsafe:
            unsafe_or_partial.add(cur)
        for ref in _decl_direct_refs(env, decl, visited_exprs):
            all_constants.add(ref)
            if ref not in visited_decls:
                queue.append(ref)
    return (
        frozenset(all_constants),
        frozenset(axioms),
        frozenset(quots),
        frozenset(unsafe_or_partial),
    )


def compute_proof_dependency_closure(
    env: ExportedEnvironment,
    target_segs: NameSegments,
    statement_closure: frozenset[NameSegments],
) -> frozenset[NameSegments]:
    """Collect constants introduced or directly cited by a proof, stopping at `statement_closure`.

    Every reference from the target theorem's proof term (and recursively from any declaration
    outside `statement_closure`) is recorded in the returned set before expansion stops at
    `statement_closure`. A proof that directly cites an excluded premise lying inside
    `statement_closure` still records that premise and is refused, whereas invoking a
    non-forbidden declaration `H` in `statement_closure` stops at `H` without expanding `H`'s
    own locked statement dependencies.
    """
    target = env.decls.get(target_segs)
    if target is None or target.value_expr is None:
        raise ExportCertificateError(
            f"Target declaration {format_name_segments(target_segs)!r} missing proof value"
        )
    visited_decls: set[NameSegments] = {target_segs}
    visited_exprs: set[int] = set()
    proof_consts: set[NameSegments] = set()
    init_refs = _collect_expr_constants(
        env, [target.value_expr, *target.extra_exprs], visited_exprs
    )
    init_refs.update(target.extra_ref_segments)
    init_refs.update(s for s in target.all_segments if s != target_segs)
    queue: list[NameSegments] = []
    for ref in init_refs:
        proof_consts.add(ref)
        if ref not in statement_closure and ref not in visited_decls:
            queue.append(ref)
    while queue:
        cur = queue.pop()
        if cur in visited_decls:
            continue
        visited_decls.add(cur)
        decl = env.decls.get(cur)
        if decl is None:
            continue
        for ref in _decl_direct_refs(env, decl, visited_exprs):
            proof_consts.add(ref)
            if ref not in statement_closure and ref not in visited_decls:
                queue.append(ref)
    return frozenset(proof_consts)


def filter_closure_excluded_premises(
    closure: frozenset[NameSegments],
    excluded_premises: Iterable[str],
) -> tuple[str, ...]:
    """Return sorted excluded-premise names present in `closure`."""
    excl_names = frozenset(c.strip() for c in excluded_premises if c.strip())
    excl_segs = frozenset(dotted_to_segments(c) for c in excl_names)
    closure_formatted = {format_name_segments(s) for s in closure}
    return tuple(
        sorted(
            {format_name_segments(s) for s in (closure & excl_segs)}
            | (closure_formatted & excl_names)
        )
    )


def compute_statement_closure_excluded_premises(
    env: ExportedEnvironment,
    canonical_prop: str,
    excluded_premises: Iterable[str],
) -> tuple[str, ...]:
    """Return excluded premises inside `canonical_prop`'s dependency closure in `env`."""
    stmt_consts, _, _, _ = compute_dependency_closure(env, dotted_to_segments(canonical_prop))
    return filter_closure_excluded_premises(stmt_consts, excluded_premises)
