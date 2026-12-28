"""Stdlib-only Lean 4 NDJSON certificate closure, core axiom/quot, and statement verifier.

Provides zero-trust host-side verification over exported kernel certificates without running
Lean elaboration:
1. Iterative transitive constant/axiom/quot/safety closure keyed by exact hierarchical
   `NameSegments` (blocking single-component `«Classical.choice»` name spoofing).
2. Alpha-normalized, numbering-independent structural equivalence of `_erdos_verifier_target`
   and `canonical_prop`'s full transitive closure against a statement-only reference export.
3. Exact structural fingerprint matching of EVERY `axiom` and `quot` primitive in the closure
   against a host-owned core primitives reference export (`propext`, `Classical.choice`,
   `Quot.sound`, `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`).
"""

from __future__ import annotations

import hashlib
import json
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Final

from erdos_verifier.ndjson_closure import (
    compute_dependency_closure,
    compute_proof_dependency_closure,
    expr_direct_children,
    filter_closure_excluded_premises,
)
from erdos_verifier.ndjson_parse import (
    ExportCertificateError,
    ExportedEnvironment,
    NameSegments,
    dotted_to_segments,
    format_name_segments,
    parse_lean4export_ndjson,
    parse_lean4export_ndjson_bytes,
)

__all__ = [
    "ALLOWED_EXPORT_AXIOMS",
    "ALLOWED_EXPORT_AXIOM_SEGMENTS",
    "ALLOWED_EXPORT_AXIOM_SET",
    "ALLOWED_EXPORT_QUOT_SEGMENTS",
    "CORE_PRIMITIVE_DECLARATIONS",
    "CORE_TRUSTED_NAME_SEGMENTS",
    "DEFAULT_TARGET_THEOREM",
    "PINNED_CORE_REF_SHA256",
    "RAW_FORBIDDEN_EXPORT_CONSTANTS",
    "ExportCertificateAudit",
    "ExportCertificateError",
    "ExportedEnvironment",
    "parse_lean4export_ndjson",
    "parse_lean4export_ndjson_bytes",
    "verify_exported_certificate_bytes",
]

ALLOWED_EXPORT_AXIOMS: Final[tuple[str, ...]] = ("propext", "Classical.choice", "Quot.sound")
ALLOWED_EXPORT_AXIOM_SET: Final[frozenset[str]] = frozenset(ALLOWED_EXPORT_AXIOMS)
ALLOWED_EXPORT_AXIOM_SEGMENTS: Final[frozenset[NameSegments]] = frozenset(
    {("propext",), ("Classical", "choice"), ("Quot", "sound")}
)
ALLOWED_EXPORT_QUOT_SEGMENTS: Final[frozenset[NameSegments]] = frozenset(
    {("Quot",), ("Quot", "mk"), ("Quot", "lift"), ("Quot", "ind")}
)
# Complete kernel-trusted constant table from pinned nanoda_bin (ammkrn/nanoda_lib@3a240721):
# 3 allowed axioms + 4 Quot primitives + Eq/eagerReduce + Nat/Bool/Char/List/String extensions.
CORE_PRIMITIVE_DECLARATIONS: Final[tuple[str, ...]] = (
    "propext", "Classical.choice", "Quot.sound",
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
    "Eq", "eagerReduce",
    "Nat", "Nat.zero", "Nat.succ",
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.mod", "Nat.div",
    "Nat.beq", "Nat.ble", "Nat.gcd", "Nat.land", "Nat.lor", "Nat.xor",
    "Nat.shiftLeft", "Nat.shiftRight", "Nat.log2",
    "Bool", "Bool.true", "Bool.false",
    "Char", "Char.ofNat",
    "List", "List.nil", "List.cons",
    "String", "String.ofList",
)
CORE_TRUSTED_NAME_SEGMENTS: Final[frozenset[NameSegments]] = frozenset(
    dotted_to_segments(c)
    for c in CORE_PRIMITIVE_DECLARATIONS
    if dotted_to_segments(c) not in ALLOWED_EXPORT_AXIOM_SEGMENTS
    and dotted_to_segments(c) not in ALLOWED_EXPORT_QUOT_SEGMENTS
)
# Checked-in deterministic SHA-256 of `lean4export Init -- <CORE_PRIMITIVE_DECLARATIONS>`
# from verified erdos-pilot-verifier:v4.33.1-uv image.
PINNED_CORE_REF_SHA256: Final[str] = (
    "3b55fc6bc7bcada1c470d17c0bdcddd836ed055d959646e60ca95ae176e6502a"
)
RAW_FORBIDDEN_EXPORT_CONSTANTS: Final[frozenset[str]] = frozenset(
    {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
)
DEFAULT_TARGET_THEOREM: Final[str] = "_erdos_verifier_target"


@dataclass(frozen=True)
class ExportCertificateAudit:
    """Verified host-side kernel certificate audit summary."""

    target_declaration: str
    canonical_prop: str
    export_sha256: str
    statement_ref_sha256: str
    core_ref_sha256: str
    axioms: tuple[str, ...]
    checked_constants_count: int
    statement_closure_count: int
    statement_closure_excluded_premises: tuple[str, ...] = ()


def _norm_level(
    env: ExportedEnvironment,
    lid: int,
    lp_map: Mapping[NameSegments, str],
    memo: dict[int, str],
) -> str:
    stack: list[tuple[int, bool]] = [(lid, False)]
    while stack:
        cur, expanded = stack.pop()
        if cur in memo:
            continue
        if cur not in env.levels:
            raise ExportCertificateError(f"Dangling level id {cur} in export")
        node = env.levels[cur]
        if not expanded:
            if node.kind == "zero":
                memo[cur] = "0"
            elif node.kind == "param":
                mapped = lp_map.get(node.param_segments)
                memo[cur] = (
                    f"p:{mapped}"
                    if mapped is not None
                    else f"p:{json.dumps(list(node.param_segments))}"
                )
            elif node.kind == "succ":
                stack.extend([(cur, True), (node.a, False)])
            else:
                stack.extend([(cur, True), (node.a, False), (node.b, False)])
        else:
            memo[cur] = (
                f"s({memo[node.a]})"
                if node.kind == "succ"
                else f"{node.kind}({memo[node.a]},{memo[node.b]})"
            )
    return memo[lid]


def _norm_expr_hash(
    env: ExportedEnvironment,
    root_eid: int,
    lp_map: Mapping[NameSegments, str],
    lmemo: dict[int, str],
    ememo: dict[int, str],
) -> str:
    stack: list[tuple[int, bool]] = [(root_eid, False)]
    while stack:
        eid, expanded = stack.pop()
        if eid in ememo:
            continue
        if eid not in env.exprs:
            raise ExportCertificateError(f"Dangling expr id {eid} in export")
        node = env.exprs[eid]
        children = expr_direct_children(node)
        if not expanded and children:
            stack.append((eid, True))
            stack.extend((cid, False) for cid in children if cid not in ememo)
            continue
        if node.kind == "bvar":
            tag = f"bv:{node.int_a}"
        elif node.kind == "sort":
            tag = f"sort:{_norm_level(env, node.int_a, lp_map, lmemo)}"
        elif node.kind == "const":
            us = ",".join(_norm_level(env, u, lp_map, lmemo) for u in node.levels)
            tag = f"const:{json.dumps(list(node.str_segments))}[{us}]"
        elif node.kind == "app":
            tag = f"app({ememo[node.int_a]},{ememo[node.int_b]})"
        elif node.kind in {"lam", "forallE"}:
            # Lean 4's kernel Expr.eqv and lean4export's Expr hash-consing ignore binderName
            # and binderInfo (elaborator hints only), so traversal order can vary binderInfo.
            tag = f"{node.kind}({ememo[node.int_a]},{ememo[node.int_b]})"
        elif node.kind == "letE":
            tag = f"letE({ememo[node.int_a]},{ememo[node.int_b]},{ememo[node.int_c]})"
        elif node.kind == "proj":
            tag = f"proj({json.dumps(list(node.str_segments))},{node.int_a},{ememo[node.int_b]})"
        elif node.kind == "mdata":
            ememo[eid] = ememo[node.int_a]
            continue
        else:
            tag = f"{node.kind}:{node.str_a}"
        ememo[eid] = hashlib.sha256(tag.encode()).hexdigest()[:32]
    return ememo[root_eid]


def _decl_fingerprint(env: ExportedEnvironment, name_segs: NameSegments) -> str:
    decl = env.decls[name_segs]
    lp_map = {pname: f"#{idx}" for idx, pname in enumerate(decl.level_params)}
    lmemo: dict[int, str] = {}
    ememo: dict[int, str] = {}
    payload = json.dumps(
        {
            "kind": decl.kind,
            "n_lps": len(decl.level_params),
            "meta": decl.structural_meta,
            "type": _norm_expr_hash(env, decl.type_expr, lp_map, lmemo, ememo),
            "value": (
                _norm_expr_hash(env, decl.value_expr, lp_map, lmemo, ememo)
                if decl.value_expr is not None else "NONE"
            ),
            "extra": [_norm_expr_hash(env, eid, lp_map, lmemo, ememo) for eid in decl.extra_exprs],
        },
        sort_keys=True,
    )
    return hashlib.sha256(payload.encode()).hexdigest()


def _seg_sort_key(segs: NameSegments) -> tuple[tuple[int, str], ...]:
    return tuple((0, f"{s:020d}") if isinstance(s, int) else (1, s) for s in segs)


def _verify_core_axioms_and_quots(
    cand_env: ExportedEnvironment,
    core_ref_env: ExportedEnvironment,
    all_consts: frozenset[NameSegments],
    axioms: frozenset[NameSegments],
    quots: frozenset[NameSegments],
) -> None:
    """Fingerprint-match every axiom, quot, and kernel-trusted constant against pinned core ref."""
    for seg in sorted(ALLOWED_EXPORT_AXIOM_SEGMENTS, key=_seg_sort_key):
        d = core_ref_env.decls.get(seg)
        if d is None or d.kind != "axiom":
            raise ExportCertificateError(
                f"Core primitives reference missing axiom {format_name_segments(seg)!r}"
            )
    for seg in sorted(ALLOWED_EXPORT_QUOT_SEGMENTS, key=_seg_sort_key):
        d = core_ref_env.decls.get(seg)
        if d is None or d.kind != "quot":
            raise ExportCertificateError(
                f"Core primitives reference missing quot {format_name_segments(seg)!r}"
            )
    for seg in sorted(CORE_TRUSTED_NAME_SEGMENTS, key=_seg_sort_key):
        if seg not in core_ref_env.decls:
            raise ExportCertificateError(
                f"Core primitives reference missing kernel-trusted name "
                f"{format_name_segments(seg)!r}"
            )

    disallowed_axioms = sorted(axioms - ALLOWED_EXPORT_AXIOM_SEGMENTS, key=_seg_sort_key)
    if disallowed_axioms:
        raise ExportCertificateError(
            "Export dependency closure uses disallowed axioms: "
            f"{[list(s) for s in disallowed_axioms]}"
        )
    disallowed_quots = sorted(quots - ALLOWED_EXPORT_QUOT_SEGMENTS, key=_seg_sort_key)
    if disallowed_quots:
        raise ExportCertificateError(
            "Export dependency closure uses disallowed quot primitives: "
            f"{[list(s) for s in disallowed_quots]}"
        )

    matched_deps: set[NameSegments] = set()
    must_match = axioms | quots | (all_consts & CORE_TRUSTED_NAME_SEGMENTS)
    for prim_seg in sorted(must_match, key=_seg_sort_key):
        prim_closure, _, _, _ = compute_dependency_closure(core_ref_env, prim_seg)
        ordered = [
            prim_seg,
            *(s for s in sorted(prim_closure, key=_seg_sort_key) if s != prim_seg),
        ]
        for dep_seg in ordered:
            if dep_seg in matched_deps:
                continue
            if dep_seg not in core_ref_env.decls:
                raise ExportCertificateError(
                    "Core primitives reference incomplete: missing dependency "
                    f"{format_name_segments(dep_seg)!r}"
                )
            if dep_seg not in cand_env.decls:
                raise ExportCertificateError(
                    f"Export missing core primitive dependency {format_name_segments(dep_seg)!r}"
                )
            if _decl_fingerprint(cand_env, dep_seg) != _decl_fingerprint(core_ref_env, dep_seg):
                raise ExportCertificateError(
                    f"Core axiom/quot/trusted mismatch in export for declaration "
                    f"{format_name_segments(dep_seg)!r}"
                )
            matched_deps.add(dep_seg)


def verify_exported_certificate_bytes(
    *,
    export_bytes: bytes,
    statement_ref_bytes: bytes,
    core_ref_bytes: bytes,
    canonical_prop: str,
    forbidden_constants: Sequence[str] = (),
    excluded_premises: Sequence[str] = (),
    target_declaration: str = DEFAULT_TARGET_THEOREM,
    require_non_empty_forbidden: bool = True,
    expected_core_ref_sha256: str | None = PINNED_CORE_REF_SHA256,
) -> ExportCertificateAudit:
    """Host-side zero-trust check over single-read NDJSON bytes against statement & core refs.

    `forbidden_constants` (target declarations) are enforced on the full transitive dependency
    closure of `target_declaration`, including the statement's own closure. `excluded_premises`
    are enforced on the boundary-stopped proof closure (`compute_proof_dependency_closure`),
    which records every constant cited by the proof or outside the statement closure (refusing
    direct citation even if the premise also lies in the statement closure) while stopping
    expansion at non-forbidden declarations `H` in the statement closure. For `H` in the
    statement closure this matches the in-container audit, whereas the in-container audit
    follows only `owned_modules=(proof_module,)` and therefore also stops at an imported
    helper outside the statement where the host gate keeps traversing; a target declaration
    hidden behind an import is caught by the host gate and not by the in-container audit.
    Excluded premises found only behind the statement border are reported explicitly in
    `ExportCertificateAudit.statement_closure_excluded_premises`.
    """
    forbidden_names = frozenset(c.strip() for c in forbidden_constants if c.strip())
    excl_names = frozenset(c.strip() for c in excluded_premises if c.strip()) - forbidden_names
    if require_non_empty_forbidden and not (forbidden_names or excl_names):
        raise ExportCertificateError(
            "Host certificate audit requires a non-empty forbidden_constants set"
        )
    forbidden_segs = frozenset(dotted_to_segments(c) for c in forbidden_names)
    raw_forb_segs = frozenset(dotted_to_segments(c) for c in RAW_FORBIDDEN_EXPORT_CONSTANTS)

    ref_env = parse_lean4export_ndjson_bytes(statement_ref_bytes, source_label="<statement_ref>")
    core_ref_env = parse_lean4export_ndjson_bytes(core_ref_bytes, source_label="<core_ref>")
    if expected_core_ref_sha256 is not None and core_ref_env.sha256 != expected_core_ref_sha256:
        raise ExportCertificateError(
            f"Core reference SHA-256 mismatch: got {core_ref_env.sha256}, "
            f"expected {expected_core_ref_sha256}"
        )
    cand_env = parse_lean4export_ndjson_bytes(export_bytes, source_label="<export>")

    prop_segs = dotted_to_segments(canonical_prop)
    target_segs = dotted_to_segments(target_declaration)
    ref_consts, _, _, _ = compute_dependency_closure(ref_env, prop_segs)

    target = cand_env.decls.get(target_segs)
    if target is None or target.kind != "thm" or target.value_expr is None:
        raise ExportCertificateError(
            f"Export missing theorem {target_declaration!r} "
            f"(found={target.kind if target else None})"
        )
    if target.level_params:
        raise ExportCertificateError(
            f"Target theorem {target_declaration!r} has universe params: {target.level_params}"
        )
    target_type = cand_env.exprs.get(target.type_expr)
    if (
        target_type is None
        or target_type.kind != "const"
        or target_type.str_segments != prop_segs
        or target_type.levels
    ):
        raise ExportCertificateError(
            f"Target theorem {target_declaration!r} type does not match sealed {canonical_prop!r}"
        )

    ordered_ref = [
        prop_segs,
        *(s for s in sorted(ref_consts, key=_seg_sort_key) if s != prop_segs),
    ]
    matched_stmt_decls = 0
    for decl_segs in ordered_ref:
        if decl_segs not in ref_env.decls:
            raise ExportCertificateError(
                "Statement reference incomplete: missing dependency "
                f"{format_name_segments(decl_segs)!r}"
            )
        if decl_segs not in cand_env.decls:
            raise ExportCertificateError(
                f"Export missing sealed statement dependency {format_name_segments(decl_segs)!r}"
            )
        if _decl_fingerprint(cand_env, decl_segs) != _decl_fingerprint(ref_env, decl_segs):
            raise ExportCertificateError(
                f"Sealed statement mismatch in export for declaration "
                f"{format_name_segments(decl_segs)!r}"
            )
        matched_stmt_decls += 1

    all_consts, axioms, quots, unsafe_or_partial = compute_dependency_closure(
        cand_env, target_segs
    )
    _verify_core_axioms_and_quots(cand_env, core_ref_env, all_consts, axioms, quots)
    if unsafe_or_partial:
        bad_unsafe = [
            format_name_segments(s) for s in sorted(unsafe_or_partial, key=_seg_sort_key)[:10]
        ]
        raise ExportCertificateError(
            f"Export dependency closure uses unsafe/partial declarations: {bad_unsafe}"
        )
    all_formatted = {format_name_segments(s) for s in all_consts}
    raw_hits = sorted(
        {format_name_segments(s) for s in (all_consts & raw_forb_segs)}
        | (all_formatted & RAW_FORBIDDEN_EXPORT_CONSTANTS)
    )
    if raw_hits:
        raise ExportCertificateError(
            f"Export dependency closure references forbidden bypass constants: {raw_hits}"
        )
    forb_hits = sorted(
        {format_name_segments(s) for s in (all_consts & forbidden_segs)}
        | (all_formatted & forbidden_names)
    )
    if forb_hits:
        raise ExportCertificateError(
            f"Export dependency closure references forbidden target/excluded constants: "
            f"{forb_hits[:10]}"
        )
    proof_consts = compute_proof_dependency_closure(cand_env, target_segs, ref_consts)
    excl_hits = filter_closure_excluded_premises(proof_consts, excl_names)
    if excl_hits:
        raise ExportCertificateError(
            f"Proof dependency closure references forbidden excluded premises: "
            f"{list(excl_hits[:10])}"
        )
    stmt_border_excl = filter_closure_excluded_premises(ref_consts, excl_names)
    return ExportCertificateAudit(
        target_declaration=target_declaration,
        canonical_prop=canonical_prop,
        export_sha256=cand_env.sha256,
        statement_ref_sha256=ref_env.sha256,
        core_ref_sha256=core_ref_env.sha256,
        axioms=tuple(sorted(format_name_segments(s) for s in axioms)),
        checked_constants_count=len(all_consts),
        statement_closure_count=matched_stmt_decls,
        statement_closure_excluded_premises=stmt_border_excl,
    )
