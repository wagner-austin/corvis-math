"""Strict stdlib-only parser for Lean 4 (`lean4export` v3.1.0) NDJSON certificate files."""

from __future__ import annotations

import hashlib
import json
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Final

NameSegments = tuple[str | int, ...]

_DECL_KEYS: Final[frozenset[str]] = frozenset(
    {"inductive", "axiom", "def", "thm", "opaque", "quot"}
)
_META_OPT: Final[frozenset[str]] = frozenset({"exporter", "lean"})
_EXPR_SCHEMAS: Final[dict[str, tuple[frozenset[str], frozenset[str]]]] = {
    "const": (frozenset({"name", "us"}), frozenset()),
    "app": (frozenset({"fn", "arg"}), frozenset()),
    "lam": (frozenset({"type", "body", "binderInfo"}), frozenset({"name"})),
    "forallE": (frozenset({"type", "body", "binderInfo"}), frozenset({"name"})),
    "letE": (frozenset({"type", "value", "body", "nondep"}), frozenset({"name"})),
    "proj": (frozenset({"typeName", "idx", "struct"}), frozenset()),
    "mdata": (frozenset({"expr"}), frozenset({"data"})),
}
_DECL_SCHEMAS: Final[dict[str, tuple[frozenset[str], frozenset[str]]]] = {
    "axiom": (frozenset({"name", "levelParams", "type"}), frozenset({"isUnsafe"})),
    "def": (
        frozenset({"name", "levelParams", "type", "value", "safety"}),
        frozenset({"all", "hints"}),
    ),
    "thm": (frozenset({"name", "levelParams", "type", "value"}), frozenset({"all"})),
    "opaque": (frozenset({"name", "levelParams", "type", "value"}), frozenset({"all", "isUnsafe"})),
    "quot": (frozenset({"name", "levelParams", "type", "kind"}), frozenset()),
}
_IND_TYPE_REQ: Final[frozenset[str]] = frozenset(
    {"name", "levelParams", "type", "numParams", "numIndices", "ctors", "isRec", "isReflexive"}
)
_IND_TYPE_OPT: Final[frozenset[str]] = frozenset({"all", "isNested", "numNested", "isUnsafe"})
_IND_CTOR_REQ: Final[frozenset[str]] = frozenset(
    {"name", "levelParams", "type", "induct", "cidx", "numParams", "numFields"}
)
_IND_REC_REQ: Final[frozenset[str]] = frozenset(
    {
        "name", "levelParams", "type", "numParams", "numIndices",
        "numMotives", "numMinors", "k", "rules",
    }
)
_IND_RULE_REQ: Final[frozenset[str]] = frozenset({"ctor", "nfields", "rhs"})


class ExportCertificateError(ValueError):
    """Raised fail-closed when an exported Lean 4 NDJSON certificate fails host verification."""


def format_name_segments(segs: NameSegments) -> str:
    """Format exact hierarchical `NameSegments` as a human-readable dotted Lean name."""
    return ".".join(str(part) for part in segs)


def dotted_to_segments(dotted: str) -> NameSegments:
    """Convert a dotted Lean declaration name into exact hierarchical `NameSegments`."""
    return tuple(dotted.split("."))


@dataclass(frozen=True)
class LevelNode:
    kind: str
    a: int = 0
    b: int = 0
    param_segments: NameSegments = ()


@dataclass(frozen=True)
class ExprNode:
    kind: str
    int_a: int = 0
    int_b: int = 0
    int_c: int = 0
    str_a: str = ""
    str_segments: NameSegments = ()
    levels: tuple[int, ...] = ()


@dataclass(frozen=True)
class ExportDecl:
    kind: str
    name_segments: NameSegments
    level_params: tuple[NameSegments, ...]
    type_expr: int
    value_expr: int | None
    is_unsafe: bool
    all_segments: tuple[NameSegments, ...]
    extra_ref_segments: tuple[NameSegments, ...]
    extra_exprs: tuple[int, ...]
    structural_meta: str


@dataclass(frozen=True)
class ExportedEnvironment:
    meta_version: str
    sha256: str
    name_segments: dict[int, NameSegments]
    levels: dict[int, LevelNode]
    exprs: dict[int, ExprNode]
    decls: dict[NameSegments, ExportDecl]


def _no_dup_object_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for key, val in pairs:
        if key in out:
            raise ExportCertificateError(f"Duplicate JSON key {key!r} in NDJSON record")
        out[key] = val
    return out


def _check_keys(
    obj: Mapping[str, object],
    *,
    required: frozenset[str],
    optional: frozenset[str] = frozenset(),
    where: str,
) -> None:
    keys = frozenset(obj.keys())
    extra = keys - (required | optional)
    missing = required - keys
    if extra or missing:
        raise ExportCertificateError(
            f"Schema key mismatch in {where}: missing={sorted(missing)} extra={sorted(extra)}"
        )


def _req_int(obj: Mapping[str, object], key: str, where: str) -> int:
    val = obj.get(key)
    if isinstance(val, bool) or not isinstance(val, int) or val < 0:
        raise ExportCertificateError(f"Expected non-negative int {where}.{key}, got {val!r}")
    return val


def _req_str(obj: Mapping[str, object], key: str, where: str) -> str:
    val = obj.get(key)
    if not isinstance(val, str):
        raise ExportCertificateError(f"Expected str {where}.{key}, got {val!r}")
    return val


def _req_bool(obj: Mapping[str, object], key: str, where: str) -> bool:
    val = obj.get(key)
    if not isinstance(val, bool):
        raise ExportCertificateError(f"Expected bool {where}.{key}, got {val!r}")
    return val


def _req_dict(obj: Mapping[str, object], key: str, where: str) -> dict[str, object]:
    val = obj.get(key)
    if not isinstance(val, dict):
        raise ExportCertificateError(f"Expected JSON object {where}.{key}")
    return val


def _req_int_list(obj: Mapping[str, object], key: str, where: str) -> tuple[int, ...]:
    val = obj.get(key)
    if not isinstance(val, list):
        raise ExportCertificateError(f"Expected int list {where}.{key}")
    out: list[int] = []
    for item in val:
        if isinstance(item, bool) or not isinstance(item, int) or item < 0:
            raise ExportCertificateError(f"Invalid int element in {where}.{key}: {item!r}")
        out.append(item)
    return tuple(out)


def _lookup_segs(name_segments: Mapping[int, NameSegments], nid: int, where: str) -> NameSegments:
    if nid not in name_segments:
        raise ExportCertificateError(f"Dangling name id {nid} in {where}")
    return name_segments[nid]


def _single_kind_key(obj: Mapping[str, object], id_key: str, where: str) -> str:
    other = [k for k in obj if k != id_key]
    if len(other) != 1:
        raise ExportCertificateError(
            f"Expected exactly one kind key beside {id_key!r} in {where}, got {sorted(obj)}"
        )
    return other[0]


def _parse_level(
    obj: Mapping[str, object], name_segments: Mapping[int, NameSegments]
) -> tuple[int, LevelNode]:
    lid = _req_int(obj, "il", "level")
    kind = _single_kind_key(obj, "il", "level")
    if kind == "succ":
        return lid, LevelNode("succ", a=_req_int(obj, "succ", "level"))
    if kind in {"max", "imax"}:
        pair = _req_int_list(obj, kind, "level")
        if len(pair) != 2:
            raise ExportCertificateError(f"level.{kind} must have 2 elements")
        return lid, LevelNode(kind, a=pair[0], b=pair[1])
    if kind == "param":
        psegs = _lookup_segs(name_segments, _req_int(obj, "param", "level"), "level.param")
        return lid, LevelNode("param", param_segments=psegs)
    raise ExportCertificateError(f"Unknown level record keys: {sorted(obj)}")


def _parse_expr(
    obj: Mapping[str, object], name_segments: Mapping[int, NameSegments]
) -> tuple[int, ExprNode]:
    eid = _req_int(obj, "ie", "expr")
    kind = _single_kind_key(obj, "ie", "expr")
    if kind in {"bvar", "sort"}:
        return eid, ExprNode(kind, int_a=_req_int(obj, kind, "expr"))
    if kind in {"natVal", "strVal"}:
        return eid, ExprNode(kind, str_a=_req_str(obj, kind, "expr"))
    if kind not in _EXPR_SCHEMAS:
        raise ExportCertificateError(f"Unknown expr record keys: {sorted(obj)}")
    inner = _req_dict(obj, kind, "expr")
    req, opt = _EXPR_SCHEMAS[kind]
    _check_keys(inner, required=req, optional=opt, where=f"expr.{kind}")
    if kind == "const":
        csegs = _lookup_segs(name_segments, _req_int(inner, "name", "expr.const"), "expr.const")
        us = _req_int_list(inner, "us", "const")
        return eid, ExprNode("const", str_segments=csegs, levels=us)
    if kind == "app":
        return eid, ExprNode(
            "app", int_a=_req_int(inner, "fn", "app"), int_b=_req_int(inner, "arg", "app")
        )
    if kind in {"lam", "forallE"}:
        return eid, ExprNode(
            kind, int_a=_req_int(inner, "type", kind), int_b=_req_int(inner, "body", kind),
            str_a=_req_str(inner, "binderInfo", kind),
        )
    if kind == "letE":
        return eid, ExprNode(
            "letE", int_a=_req_int(inner, "type", "letE"), int_b=_req_int(inner, "value", "letE"),
            int_c=_req_int(inner, "body", "letE"),
            str_a="1" if _req_bool(inner, "nondep", "letE") else "0",
        )
    if kind == "proj":
        tsegs = _lookup_segs(name_segments, _req_int(inner, "typeName", "proj"), "proj.typeName")
        return eid, ExprNode(
            "proj", int_a=_req_int(inner, "idx", "proj"), int_b=_req_int(inner, "struct", "proj"),
            str_segments=tsegs,
        )
    return eid, ExprNode("mdata", int_a=_req_int(inner, "expr", "md"))


def _register_decl(decls: dict[NameSegments, ExportDecl], decl: ExportDecl) -> None:
    if decl.name_segments in decls:
        raise ExportCertificateError(
            f"Duplicate declaration in NDJSON export: {format_name_segments(decl.name_segments)!r}"
        )
    decls[decl.name_segments] = decl


def _parse_inductive(
    ind: Mapping[str, object],
    name_segments: Mapping[int, NameSegments],
    decls: dict[NameSegments, ExportDecl],
) -> None:
    _check_keys(ind, required=frozenset({"types", "ctors", "recs"}), where="inductive")

    def _lps(d: Mapping[str, object], w: str) -> tuple[NameSegments, ...]:
        return tuple(
            _lookup_segs(name_segments, i, f"{w}.lp") for i in _req_int_list(d, "levelParams", w)
        )

    def _all(d: Mapping[str, object], w: str) -> tuple[NameSegments, ...]:
        return (
            tuple(_lookup_segs(name_segments, i, f"{w}.all") for i in _req_int_list(d, "all", w))
            if "all" in d else ()
        )

    for key in ("types", "ctors", "recs"):
        items = ind[key]
        if not isinstance(items, list):
            raise ExportCertificateError(f"inductive.{key} must be a list")
        for raw_item in items:
            if not isinstance(raw_item, dict):
                raise ExportCertificateError(f"inductive.{key} entry must be an object")
            if key == "types":
                _check_keys(
                    raw_item, required=_IND_TYPE_REQ, optional=_IND_TYPE_OPT, where="ind.types"
                )
                nsegs = _lookup_segs(name_segments, _req_int(raw_item, "name", key), "ind.types")
                is_unsafe = bool(raw_item.get("isUnsafe", False))
                ctors = tuple(
                    _lookup_segs(name_segments, cid, "ind.ctors")
                    for cid in _req_int_list(raw_item, "ctors", "ind.types")
                )
                meta = json.dumps(
                    {
                        "np": _req_int(raw_item, "numParams", "ind.types"),
                        "ni": _req_int(raw_item, "numIndices", "ind.types"),
                        "ctors": [list(c) for c in ctors],
                        "rec": _req_bool(raw_item, "isRec", "ind.types"),
                        "refl": _req_bool(raw_item, "isReflexive", "ind.types"),
                        "nest": bool(raw_item.get("isNested", False)),
                        "nn": raw_item.get("numNested", 0),
                        "u": is_unsafe,
                    },
                    sort_keys=True,
                )
                _register_decl(
                    decls,
                    ExportDecl(
                        "ind_type", nsegs, _lps(raw_item, "ind.types"),
                        _req_int(raw_item, "type", "ind.types"), None, is_unsafe,
                        _all(raw_item, "ind.types"), ctors, (), meta,
                    ),
                )
            elif key == "ctors":
                _check_keys(
                    raw_item, required=_IND_CTOR_REQ, optional=frozenset({"isUnsafe"}),
                    where="ind.ctors",
                )
                nsegs = _lookup_segs(name_segments, _req_int(raw_item, "name", key), "ind.ctors")
                is_unsafe = bool(raw_item.get("isUnsafe", False))
                induct = _lookup_segs(
                    name_segments, _req_int(raw_item, "induct", "ind.ctors"), "ind.ctors"
                )
                meta = json.dumps(
                    {
                        "ind": list(induct), "cidx": _req_int(raw_item, "cidx", "ind.ctors"),
                        "np": _req_int(raw_item, "numParams", "ind.ctors"),
                        "nf": _req_int(raw_item, "numFields", "ind.ctors"), "u": is_unsafe,
                    },
                    sort_keys=True,
                )
                _register_decl(
                    decls,
                    ExportDecl(
                        "ctor", nsegs, _lps(raw_item, "ind.ctors"),
                        _req_int(raw_item, "type", "ind.ctors"), None, is_unsafe, (),
                        (induct,), (), meta,
                    ),
                )
            else:
                _check_keys(
                    raw_item, required=_IND_REC_REQ, optional=frozenset({"all", "isUnsafe"}),
                    where="ind.recs",
                )
                nsegs = _lookup_segs(name_segments, _req_int(raw_item, "name", key), "ind.recs")
                is_unsafe = bool(raw_item.get("isUnsafe", False))
                rules_raw = raw_item["rules"]
                if not isinstance(rules_raw, list):
                    raise ExportCertificateError("inductive.recs.rules must be a list")
                rule_refs: list[NameSegments] = []
                rule_exprs: list[int] = []
                rule_meta: list[list[object]] = []
                for r_obj in rules_raw:
                    if not isinstance(r_obj, dict):
                        raise ExportCertificateError("rec rule must be an object")
                    _check_keys(r_obj, required=_IND_RULE_REQ, where="rec.rule")
                    csegs = _lookup_segs(
                        name_segments, _req_int(r_obj, "ctor", "rec.rule"), "rec.rule"
                    )
                    rule_refs.append(csegs)
                    rule_exprs.append(_req_int(r_obj, "rhs", "rec.rule"))
                    rule_meta.append([list(csegs), _req_int(r_obj, "nfields", "rec.rule")])
                meta = json.dumps(
                    {
                        "np": _req_int(raw_item, "numParams", "ind.recs"),
                        "ni": _req_int(raw_item, "numIndices", "ind.recs"),
                        "nm": _req_int(raw_item, "numMotives", "ind.recs"),
                        "nmi": _req_int(raw_item, "numMinors", "ind.recs"),
                        "k": _req_bool(raw_item, "k", "ind.recs"),
                        "rules": rule_meta, "u": is_unsafe,
                    },
                    sort_keys=True,
                )
                _register_decl(
                    decls,
                    ExportDecl(
                        "rec", nsegs, _lps(raw_item, "ind.recs"),
                        _req_int(raw_item, "type", "ind.recs"), None, is_unsafe,
                        _all(raw_item, "ind.recs"), tuple(rule_refs), tuple(rule_exprs), meta,
                    ),
                )


def _parse_decl(
    obj: Mapping[str, object],
    name_segments: Mapping[int, NameSegments],
    decls: dict[NameSegments, ExportDecl],
) -> None:
    if len(obj) != 1:
        raise ExportCertificateError(f"Expected single declaration key, got {sorted(obj)}")
    kind = next(iter(obj))
    if kind not in _DECL_KEYS:
        raise ExportCertificateError(f"Unknown NDJSON record keys: {sorted(obj)}")
    if kind == "inductive":
        _parse_inductive(_req_dict(obj, "inductive", "decl"), name_segments, decls)
        return
    d = _req_dict(obj, kind, "decl")
    req, opt = _DECL_SCHEMAS[kind]
    _check_keys(d, required=req, optional=opt, where=f"decl.{kind}")
    nsegs = _lookup_segs(name_segments, _req_int(d, "name", kind), kind)
    type_expr = _req_int(d, "type", kind)
    val_expr = _req_int(d, "value", kind) if kind in {"def", "thm", "opaque"} else None
    if kind == "def":
        safety = _req_str(d, "safety", "def")
        is_unsafe = safety != "safe"
        meta = json.dumps({"safety": safety})
    elif kind == "quot":
        is_unsafe = False
        meta = json.dumps({"kind": _req_str(d, "kind", "quot")})
    else:
        is_unsafe = bool(d.get("isUnsafe", False))
        meta = json.dumps({"unsafe": is_unsafe})
    lps = tuple(
        _lookup_segs(name_segments, i, f"{kind}.lp") for i in _req_int_list(d, "levelParams", kind)
    )
    all_s = (
        tuple(_lookup_segs(name_segments, i, f"{kind}.all") for i in _req_int_list(d, "all", kind))
        if "all" in d else ()
    )
    decl = ExportDecl(kind, nsegs, lps, type_expr, val_expr, is_unsafe, all_s, (), (), meta)
    _register_decl(decls, decl)


def parse_lean4export_ndjson_bytes(
    raw_bytes: bytes, *, source_label: str = "<memory>"
) -> ExportedEnvironment:
    """Strictly parse in-memory `lean4export` v3.1.0 NDJSON bytes (exact schema, no dup keys)."""
    if not raw_bytes.strip():
        raise ExportCertificateError(f"Export NDJSON is empty: {source_label}")
    digest = hashlib.sha256(raw_bytes).hexdigest()

    name_segments: dict[int, NameSegments] = {0: ()}
    levels: dict[int, LevelNode] = {0: LevelNode("zero")}
    exprs: dict[int, ExprNode] = {}
    decls: dict[NameSegments, ExportDecl] = {}
    meta_version: str | None = None

    for line_no, raw_line in enumerate(raw_bytes.decode("utf-8").splitlines(), start=1):
        line = raw_line.strip()
        if not line:
            continue
        try:
            obj: object = json.loads(line, object_pairs_hook=_no_dup_object_pairs)
        except ValueError as exc:
            raise ExportCertificateError(f"Invalid JSON on line {line_no}: {exc}") from exc
        if not isinstance(obj, dict):
            raise ExportCertificateError(f"Line {line_no} is not a JSON object")
        if "meta" in obj:
            _check_keys(obj, required=frozenset({"meta"}), where="meta_record")
            meta_obj = _req_dict(obj, "meta", "meta")
            _check_keys(meta_obj, required=frozenset({"format"}), optional=_META_OPT, where="meta")
            fmt = _req_dict(meta_obj, "format", "meta")
            meta_version = _req_str(fmt, "version", "meta.format")
        elif "in" in obj:
            nid = _req_int(obj, "in", "name")
            if nid in name_segments:
                raise ExportCertificateError(f"Duplicate name id {nid} on line {line_no}")
            nkind = _single_kind_key(obj, "in", "name")
            if nkind == "str":
                sd = _req_dict(obj, "str", "name")
                _check_keys(sd, required=frozenset({"pre", "str"}), where="name.str")
                pre = _lookup_segs(name_segments, _req_int(sd, "pre", "name.str"), "name.str")
                name_segments[nid] = (*pre, _req_str(sd, "str", "name.str"))
            elif nkind == "num":
                nd = _req_dict(obj, "num", "name")
                _check_keys(nd, required=frozenset({"pre", "i"}), where="name.num")
                pre = _lookup_segs(name_segments, _req_int(nd, "pre", "name.num"), "name.num")
                name_segments[nid] = (*pre, _req_int(nd, "i", "name.num"))
            else:
                raise ExportCertificateError(f"Unknown name record on line {line_no}")
        elif "il" in obj:
            lid, lnode = _parse_level(obj, name_segments)
            if lid in levels:
                raise ExportCertificateError(f"Duplicate level id {lid} on line {line_no}")
            levels[lid] = lnode
        elif "ie" in obj:
            eid, enode = _parse_expr(obj, name_segments)
            if eid in exprs:
                raise ExportCertificateError(f"Duplicate expr id {eid} on line {line_no}")
            exprs[eid] = enode
        else:
            _parse_decl(obj, name_segments, decls)

    if not meta_version:
        raise ExportCertificateError(f"Export NDJSON missing meta header: {source_label}")
    return ExportedEnvironment(meta_version, digest, name_segments, levels, exprs, decls)


def parse_lean4export_ndjson(ndjson_path: Path) -> ExportedEnvironment:
    """Strictly parse a regular `lean4export` v3.1.0 NDJSON file (refusing symlinks/malformed)."""
    if ndjson_path.is_symlink() or not ndjson_path.is_file():
        raise ExportCertificateError(f"Export NDJSON must be a regular file: {ndjson_path}")
    return parse_lean4export_ndjson_bytes(ndjson_path.read_bytes(), source_label=str(ndjson_path))
