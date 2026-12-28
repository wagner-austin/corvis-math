"""Tests for NDJSON parser, closure/core-axiom/quot verifier, real nanoda, and s1 outcome check."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from erdos_verifier import ndjson_cert
from erdos_verifier.ndjson_cert import (
    CORE_PRIMITIVE_DECLARATIONS,
    PINNED_CORE_REF_SHA256,
    ExportCertificateAudit,
    ExportCertificateError,
    verify_exported_certificate_bytes,
)
from erdos_verifier.ndjson_parse import parse_lean4export_ndjson


def _ndjson_bytes(records: list[object]) -> bytes:
    return ("\n".join(json.dumps(r) for r in records) + "\n").encode("utf-8")


def _write_lines(path: Path, records: list[object]) -> Path:
    path.write_bytes(_ndjson_bytes(records))
    return path


_META_REC: dict[str, object] = {
    "meta": {
        "exporter": {"name": "lean4export", "version": "3.1.0"},
        "format": {"version": "3.1.0"},
    }
}


def _verify_mock(
    exp: bytes,
    ref: bytes,
    core: bytes,
    *,
    prop: str = "canonicalProp",
    forb: tuple[str, ...] = ("Nat.add_comm",),
    core_sha: str | None = None,
) -> ExportCertificateAudit:
    return verify_exported_certificate_bytes(
        export_bytes=exp, statement_ref_bytes=ref, core_ref_bytes=core,
        canonical_prop=prop, forbidden_constants=forb, expected_core_ref_sha256=core_sha,
    )


def _minimal_core_records(
    *, propext_type_ie: int = 0, omit_decl: str | None = None, omit_core_dep: bool = False
) -> list[object]:
    """Build synthetic core primitives NDJSON with all 37 kernel-trusted constants."""
    recs: list[object] = [
        _META_REC,
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "CoreDep"}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 0},
        {"ie": 1, "sort": 1},
        {"ie": 2, "const": {"name": 2, "us": []}},
    ]
    if not omit_core_dep:
        d2 = {"name": 2, "levelParams": [], "type": 0, "value": 0, "safety": "safe"}
        recs.append({"def": d2})
    name_ids: dict[tuple[str, ...], int] = {(): 0}
    next_in = 10

    def _intern(dotted: str) -> int:
        nonlocal next_in
        cur: tuple[str, ...] = ()
        for part in dotted.split("."):
            nxt = (*cur, part)
            if nxt not in name_ids:
                recs.append({"in": next_in, "str": {"pre": name_ids[cur], "str": part}})
                name_ids[nxt] = next_in
                next_in += 1
            cur = nxt
        return name_ids[cur]

    quot_kinds = {"Quot": "type", "Quot.mk": "ctor", "Quot.lift": "lift", "Quot.ind": "ind"}
    for name in CORE_PRIMITIVE_DECLARATIONS:
        nid = _intern(name)
        if name == omit_decl:
            continue
        if name == "propext":
            recs.append({"axiom": {"name": nid, "levelParams": [], "type": propext_type_ie}})
        elif name == "Classical.choice":
            recs.append({"axiom": {"name": nid, "levelParams": [], "type": 2}})
        elif name == "Quot.sound":
            recs.append({"axiom": {"name": nid, "levelParams": [], "type": 0}})
        elif name in quot_kinds:
            recs.append(
                {"quot": {"name": nid, "levelParams": [1], "type": 0, "kind": quot_kinds[name]}}
            )
        else:
            recs.append(
                {"def": {"name": nid, "levelParams": [], "type": 0, "value": 0, "safety": "safe"}}
            )
    return recs


def _minimal_stmt_records(
    *,
    prop_name: str = "canonicalProp",
    prop_body_const: str = "True",
    extra_decls: list[dict[str, object]] | None = None,
) -> list[object]:
    """Build a self-contained synthetic `lean4export` v3.1.0 statement reference NDJSON."""
    recs: list[object] = [
        _META_REC,
        {"in": 1, "str": {"pre": 0, "str": "True"}},
        {"in": 2, "str": {"pre": 1, "str": "intro"}},
        {"in": 3, "str": {"pre": 1, "str": "rec"}},
        {"in": 4, "str": {"pre": 0, "str": "u"}},
        {"in": 5, "str": {"pre": 0, "str": prop_name}},
        {"in": 6, "str": {"pre": 0, "str": prop_body_const}},
        {"il": 1, "succ": 0},
        {"il": 2, "param": 4},
        {"il": 3, "max": [0, 1]},
        {"il": 4, "imax": [2, 1]},
        {"ie": 0, "sort": 0},
        {"ie": 1, "const": {"name": 1, "us": []}},
        {"ie": 2, "const": {"name": 6, "us": []}},
        {"ie": 3, "bvar": 0},
        {"ie": 4, "app": {"fn": 1, "arg": 3}},
        {"ie": 5, "lam": {"name": 4, "type": 0, "body": 4, "binderInfo": "default"}},
        {"ie": 6, "forallE": {"name": 4, "type": 0, "body": 1, "binderInfo": "default"}},
        {"ie": 7, "letE": {"name": 4, "type": 0, "value": 1, "body": 3, "nondep": False}},
        {"ie": 8, "proj": {"typeName": 1, "idx": 0, "struct": 3}},
        {"ie": 9, "natVal": "42"},
        {"ie": 10, "strVal": "ok"},
        {"ie": 11, "mdata": {"data": [], "expr": 2}},
        {
            "inductive": {
                "types": [
                    {
                        "name": 1, "levelParams": [], "type": 0, "numParams": 0, "numIndices": 0,
                        "all": [1], "ctors": [2], "isRec": False, "isReflexive": False,
                        "isNested": False, "isUnsafe": False,
                    }
                ],
                "ctors": [
                    {
                        "name": 2, "levelParams": [], "type": 1, "induct": 1, "cidx": 0,
                        "numParams": 0, "numFields": 0, "isUnsafe": False,
                    }
                ],
                "recs": [
                    {
                        "name": 3, "levelParams": [4], "type": 6, "all": [1], "numParams": 0,
                        "numIndices": 0, "numMotives": 1, "numMinors": 1, "k": True,
                        "rules": [{"ctor": 2, "nfields": 0, "rhs": 5}], "isUnsafe": False,
                    }
                ],
            }
        },
        {
            "def": {
                "name": 5, "levelParams": [], "type": 0, "value": 11,
                "safety": "safe", "all": [5],
            }
        },
    ]
    if extra_decls:
        recs.extend(extra_decls)
    return recs


def _full_export_from_stmt(
    stmt_recs: list[object],
    *,
    target_name: str = "_erdos_verifier_target",
    target_kind: str = "thm",
    target_lps: list[int] | None = None,
    target_type_ie: int = 20,
    proof_extra_recs: list[object] | None = None,
) -> list[object]:
    recs = list(stmt_recs)
    recs.extend(
        [
            {"in": 20, "str": {"pre": 0, "str": target_name}},
            {"in": 21, "num": {"pre": 20, "i": 1}},
            {"in": 22, "num": {"pre": 0, "i": 9}},
            {"ie": 20, "const": {"name": 5, "us": []}},
            {"ie": 21, "const": {"name": 2, "us": []}},
        ]
    )
    if proof_extra_recs:
        recs.extend(proof_extra_recs)
    if target_kind == "thm":
        recs.append(
            {
                "thm": {
                    "name": 20,
                    "levelParams": target_lps if target_lps is not None else [],
                    "type": target_type_ie,
                    "value": 21,
                    "all": [20],
                }
            }
        )
    else:
        recs.append(
            {"axiom": {"name": 20, "levelParams": [], "type": target_type_ie, "isUnsafe": False}}
        )
    return recs


def test_ndjson_parser_and_closure_verification_branches() -> None:
    """Exercise every NDJSON record kind, core axiom/quot check, and refusal branch."""
    core_bytes = _ndjson_bytes(_minimal_core_records())
    stmt_recs = _minimal_stmt_records()
    stmt_bytes = _ndjson_bytes(stmt_recs)
    ok_recs = _full_export_from_stmt(
        stmt_recs,
        proof_extra_recs=[
            {"in": 30, "str": {"pre": 0, "str": "propext"}},
            {"in": 31, "str": {"pre": 0, "str": "Quot"}},
            {"in": 32, "str": {"pre": 0, "str": "opHelper"}},
            {"in": 34, "str": {"pre": 0, "str": "Classical"}},
            {"in": 35, "str": {"pre": 34, "str": "choice"}},
            {"in": 36, "str": {"pre": 0, "str": "CoreDep"}},
            {"def": {"name": 36, "levelParams": [], "type": 0, "value": 0, "safety": "safe"}},
            {"ie": 34, "const": {"name": 36, "us": []}},
            {"axiom": {"name": 30, "levelParams": [], "type": 0, "isUnsafe": False}},
            {"axiom": {"name": 35, "levelParams": [], "type": 34, "isUnsafe": False}},
            {"quot": {"name": 31, "levelParams": [4], "type": 0, "kind": "type"}},
            {"opaque": {"name": 32, "levelParams": [], "type": 0, "value": 7, "isUnsafe": False}},
            {"ie": 22, "const": {"name": 30, "us": []}},
            {"ie": 23, "const": {"name": 31, "us": [3]}},
            {"ie": 24, "const": {"name": 32, "us": []}},
            {"ie": 25, "app": {"fn": 22, "arg": 23}},
            {"ie": 26, "app": {"fn": 25, "arg": 24}},
            {"ie": 27, "app": {"fn": 26, "arg": 8}},
            {"ie": 28, "app": {"fn": 27, "arg": 9}},
            {"ie": 29, "app": {"fn": 28, "arg": 10}},
            {"ie": 30, "const": {"name": 3, "us": [4]}},
            {"ie": 31, "app": {"fn": 29, "arg": 30}},
            {"ie": 37, "const": {"name": 35, "us": []}},
            {"ie": 38, "app": {"fn": 31, "arg": 37}},
            {"ie": 39, "const": {"name": 21, "us": []}},
            {"ie": 40, "app": {"fn": 38, "arg": 39}},
        ],
    )
    last_thm = ok_recs[-1]
    assert isinstance(last_thm, dict) and isinstance(last_thm["thm"], dict)
    last_thm["thm"]["value"] = 40
    ok_bytes = _ndjson_bytes(ok_recs)

    audit = _verify_mock(ok_bytes, stmt_bytes, core_bytes)
    assert audit.target_declaration == "_erdos_verifier_target"
    assert audit.axioms == ("Classical.choice", "propext")
    assert audit.statement_closure_count >= 2 and len(audit.core_ref_sha256) == 64

    with pytest.raises(ExportCertificateError, match="Core reference SHA-256 mismatch"):
        _verify_mock(ok_bytes, stmt_bytes, core_bytes, core_sha=PINNED_CORE_REF_SHA256)
    with pytest.raises(ExportCertificateError, match="non-empty forbidden_constants"):
        _verify_mock(ok_bytes, stmt_bytes, core_bytes, forb=())

    for bad_recs, pattern in (
        (_full_export_from_stmt(stmt_recs, target_kind="axiom"), "Export missing theorem"),
        (_full_export_from_stmt(stmt_recs, target_lps=[4]), "universe params"),
        (_full_export_from_stmt(stmt_recs, target_type_ie=1), "does not match sealed"),
    ):
        with pytest.raises(ExportCertificateError, match=pattern):
            _verify_mock(_ndjson_bytes(bad_recs), stmt_bytes, core_bytes)

    # Exercise every Expr/Level kind inside canonicalProp's ref closure too
    stmt_rich = _minimal_stmt_records(
        extra_decls=[
            {"in": 30, "str": {"pre": 0, "str": "propext"}},
            {"in": 31, "str": {"pre": 0, "str": "Quot"}},
            {"in": 32, "str": {"pre": 0, "str": "opHelper"}},
            {"axiom": {"name": 30, "levelParams": [], "type": 0, "isUnsafe": False}},
            {"quot": {"name": 31, "levelParams": [4], "type": 0, "kind": "type"}},
            {"opaque": {"name": 32, "levelParams": [], "type": 0, "value": 7, "isUnsafe": False}},
            {"ie": 22, "const": {"name": 30, "us": []}},
            {"ie": 23, "const": {"name": 31, "us": [3]}},
            {"ie": 24, "const": {"name": 32, "us": []}},
            {"ie": 25, "app": {"fn": 22, "arg": 23}},
            {"ie": 26, "app": {"fn": 25, "arg": 24}},
            {"ie": 27, "app": {"fn": 26, "arg": 8}},
            {"ie": 28, "app": {"fn": 27, "arg": 9}},
            {"ie": 29, "app": {"fn": 28, "arg": 10}},
            {"ie": 30, "const": {"name": 3, "us": [4]}},
            {"ie": 31, "app": {"fn": 29, "arg": 30}},
        ]
    )
    for rec in stmt_rich:
        if isinstance(rec, dict) and "def" in rec and isinstance(rec["def"], dict):
            rec["def"]["value"] = 31
    rich_audit = _verify_mock(
        _ndjson_bytes(_full_export_from_stmt(stmt_rich)), _ndjson_bytes(stmt_rich), core_bytes
    )
    assert rich_audit.axioms == ("propext",) and rich_audit.statement_closure_count >= 5

    # (s1) Statement reference incomplete (references undeclared constant) -> REFUSED (no skip!)
    incomp_stmt = _minimal_stmt_records(
        extra_decls=[
            {"in": 33, "str": {"pre": 0, "str": "extUnresolved"}},
            {"ie": 33, "const": {"name": 33, "us": []}},
        ]
    )
    for rec in incomp_stmt:
        if isinstance(rec, dict) and isinstance(rec.get("def"), dict):
            rec["def"]["value"] = 33
    with pytest.raises(ExportCertificateError, match="Statement reference incomplete"):
        _verify_mock(
            _ndjson_bytes(_full_export_from_stmt(incomp_stmt)),
            _ndjson_bytes(incomp_stmt),
            core_bytes,
        )

    # Tampered canonicalProp definition
    tampered_recs = _full_export_from_stmt(_minimal_stmt_records())
    for rec in tampered_recs:
        if isinstance(rec, dict) and "def" in rec and isinstance(rec["def"], dict):
            rec["def"]["value"] = 0
    with pytest.raises(ExportCertificateError, match="Sealed statement mismatch"):
        _verify_mock(_ndjson_bytes(tampered_recs), stmt_bytes, core_bytes)

    # Missing sealed statement dependency
    missing_dep_ref = _minimal_stmt_records(
        extra_decls=[
            {"in": 40, "str": {"pre": 0, "str": "ExtraHelper"}},
            {"def": {"name": 40, "levelParams": [], "type": 0, "value": 1, "safety": "safe"}},
            {"ie": 40, "const": {"name": 40, "us": []}},
        ]
    )
    for rec in missing_dep_ref:
        if (
            isinstance(rec, dict)
            and isinstance(rec.get("def"), dict)
            and rec["def"].get("name") == 5
        ):
            rec["def"]["value"] = 40
    cand_omit_extra = [
        r for r in _full_export_from_stmt(missing_dep_ref)
        if not (isinstance(r, dict) and isinstance(r.get("def"), dict)
                and r["def"].get("name") == 40)
    ]
    with pytest.raises(ExportCertificateError, match="missing sealed statement dependency"):
        _verify_mock(_ndjson_bytes(cand_omit_extra), _ndjson_bytes(missing_dep_ref), core_bytes)

    # Disallowed axiom, unsafe def, raw bypass constant (sorryAx), forbidden constant
    def _with_proof_const(cname: str, decl_rec: dict[str, object] | None) -> bytes:
        extra: list[object] = [
            {"in": 50, "str": {"pre": 0, "str": cname}},
            {"ie": 50, "const": {"name": 50, "us": []}},
        ]
        if decl_rec is not None:
            extra.append(decl_rec)
        recs = _full_export_from_stmt(stmt_recs, proof_extra_recs=extra)
        last = recs[-1]
        assert isinstance(last, dict) and isinstance(last["thm"], dict)
        last["thm"]["value"] = 50
        return _ndjson_bytes(recs)

    ax50: dict[str, object] = {"axiom": {"name": 50, "levelParams": [], "type": 0}}
    un50: dict[str, object] = {
        "def": {"name": 50, "levelParams": [], "type": 0, "value": 1, "safety": "unsafe"}
    }
    th50: dict[str, object] = {"thm": {"name": 50, "levelParams": [], "type": 0, "value": 21}}
    for bad_bytes, pattern in (
        (_with_proof_const("MyCustomAxiom", ax50), "disallowed axioms"),
        (_with_proof_const("unsafeHelper", un50), "unsafe/partial"),
        (_with_proof_const("sorryAx", None), "forbidden bypass constants"),
        (_with_proof_const("Nat.add_comm", th50), "forbidden target/excluded constants"),
    ):
        with pytest.raises(ExportCertificateError, match=pattern):
            _verify_mock(bad_bytes, stmt_bytes, core_bytes)


def test_b1_forged_core_axioms_quots_trusted_names_and_guillemet_spoof_refused(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """(B1, B1-k, s1) Forged propext, Nat.ble, «Classical.choice», quot, incomplete core ref."""
    core_bytes = _ndjson_bytes(_minimal_core_records())
    stmt_recs = _minimal_stmt_records()
    stmt_bytes = _ndjson_bytes(stmt_recs)

    def _set_thm_val(recs: list[object], val_ie: int) -> bytes:
        last = recs[-1]
        assert isinstance(last, dict) and isinstance(last["thm"], dict)
        last["thm"]["value"] = val_ie
        return _ndjson_bytes(recs)

    # 1) Core reference missing axiom, quot, or kernel-trusted Nat.ble -> refused fail-closed!
    for omit_name, pattern in (
        ("propext", "missing axiom"),
        ("Quot.ind", "missing quot"),
        ("Nat.ble", "missing kernel-trusted name"),
    ):
        with pytest.raises(ExportCertificateError, match=pattern):
            _verify_mock(
                _ndjson_bytes(_full_export_from_stmt(stmt_recs)),
                stmt_bytes,
                _ndjson_bytes(_minimal_core_records(omit_decl=omit_name)),
            )

    # 2) Forged `axiom propext : canonicalProp` -> refused!
    forged_propext_bytes = _set_thm_val(
        _full_export_from_stmt(
            stmt_recs,
            proof_extra_recs=[
                {"in": 60, "str": {"pre": 0, "str": "propext"}},
                {"axiom": {"name": 60, "levelParams": [], "type": 20, "isUnsafe": False}},
                {"ie": 60, "const": {"name": 60, "us": []}},
            ],
        ),
        60,
    )
    with pytest.raises(ExportCertificateError, match=r"Core axiom/quot/trusted mismatch.*propext"):
        _verify_mock(forged_propext_bytes, stmt_bytes, core_bytes)

    # 3) (B1-k) Forged `Nat.ble` referenced in proof -> refused even without axioms!
    forged_ble_bytes = _set_thm_val(
        _full_export_from_stmt(
            stmt_recs,
            proof_extra_recs=[
                {"in": 70, "str": {"pre": 0, "str": "Nat"}},
                {"in": 71, "str": {"pre": 70, "str": "ble"}},
                {"def": {"name": 71, "levelParams": [], "type": 0, "value": 1, "safety": "safe"}},
                {"ie": 70, "const": {"name": 71, "us": []}},
            ],
        ),
        70,
    )
    with pytest.raises(ExportCertificateError, match=r"Core axiom/quot/trusted mismatch.*Nat\.ble"):
        _verify_mock(forged_ble_bytes, stmt_bytes, core_bytes)

    # 4) Single-component `«Classical.choice»` -> refused as disallowed axiom!
    spoof_bytes = _set_thm_val(
        _full_export_from_stmt(
            stmt_recs,
            proof_extra_recs=[
                {"in": 61, "str": {"pre": 0, "str": "Classical.choice"}},
                {"axiom": {"name": 61, "levelParams": [], "type": 20, "isUnsafe": False}},
                {"ie": 61, "const": {"name": 61, "us": []}},
            ],
        ),
        61,
    )
    with pytest.raises(ExportCertificateError, match="disallowed axioms"):
        _verify_mock(spoof_bytes, stmt_bytes, core_bytes)

    # 5) Disallowed quot primitive (`quot MyQuot`) AND forged `Quot` type -> both refused!
    bad_quot_bytes = _set_thm_val(
        _full_export_from_stmt(
            stmt_recs,
            proof_extra_recs=[
                {"in": 62, "str": {"pre": 0, "str": "MyQuot"}},
                {"quot": {"name": 62, "levelParams": [], "type": 20, "kind": "type"}},
                {"ie": 62, "const": {"name": 62, "us": []}},
            ],
        ),
        62,
    )
    with pytest.raises(ExportCertificateError, match="disallowed quot"):
        _verify_mock(bad_quot_bytes, stmt_bytes, core_bytes)

    forged_quot_bytes = _set_thm_val(
        _full_export_from_stmt(
            stmt_recs,
            proof_extra_recs=[
                {"in": 63, "str": {"pre": 0, "str": "Quot"}},
                {"quot": {"name": 63, "levelParams": [4], "type": 20, "kind": "type"}},
                {"ie": 63, "const": {"name": 63, "us": [3]}},
            ],
        ),
        63,
    )
    with pytest.raises(ExportCertificateError, match=r"Core axiom/quot/trusted mismatch.*Quot"):
        _verify_mock(forged_quot_bytes, stmt_bytes, core_bytes)

    # 6) Missing transitive core dep in export AND incomplete core reference (`s1`) -> refused!
    miss_dep_bytes = _set_thm_val(
        _full_export_from_stmt(
            stmt_recs,
            proof_extra_recs=[
                {"in": 64, "str": {"pre": 0, "str": "Classical"}},
                {"in": 65, "str": {"pre": 64, "str": "choice"}},
                {"in": 66, "str": {"pre": 0, "str": "CoreDep"}},
                {"ie": 64, "const": {"name": 66, "us": []}},
                {"axiom": {"name": 65, "levelParams": [], "type": 64, "isUnsafe": False}},
                {"ie": 67, "const": {"name": 65, "us": []}},
            ],
        ),
        67,
    )
    with pytest.raises(ExportCertificateError, match=r"missing core primitive dependency.*CoreDep"):
        _verify_mock(miss_dep_bytes, stmt_bytes, core_bytes)
    with pytest.raises(ExportCertificateError, match=r"Core primitives reference incomplete"):
        _verify_mock(
            miss_dep_bytes, stmt_bytes, _ndjson_bytes(_minimal_core_records(omit_core_dep=True))
        )

    # 7) Broken-invariant: disconnecting `_verify_core_axioms_and_quots` allows forged propext!
    monkeypatch.setattr(ndjson_cert, "_verify_core_axioms_and_quots", lambda *_a: None)
    assert _verify_mock(forged_propext_bytes, stmt_bytes, core_bytes).axioms == ("propext",)


def test_ndjson_parser_error_paths(tmp_path: Path) -> None:
    """Cover every fail-closed parser validation error on malformed NDJSON files."""
    core_bytes = _ndjson_bytes(_minimal_core_records())
    missing = tmp_path / "nope.ndjson"
    with pytest.raises(ExportCertificateError, match="regular file"):
        parse_lean4export_ndjson(missing)

    real_f = tmp_path / "empty.ndjson"
    real_f.write_text("   \n", encoding="utf-8")
    with pytest.raises(ExportCertificateError, match="empty"):
        parse_lean4export_ndjson(real_f)

    sym = tmp_path / "sym.ndjson"
    sym.symlink_to(real_f)
    with pytest.raises(ExportCertificateError, match="regular file"):
        parse_lean4export_ndjson(sym)

    meta = {"meta": {"format": {"version": "3.1.0"}}}
    rec_base = {
        "name": 1, "levelParams": [], "type": 0,
        "numParams": 0, "numIndices": 0, "numMotives": 0, "numMinors": 0, "k": False,
    }
    ax1 = {"axiom": {"name": 1, "levelParams": [], "type": 0}}
    in_a = {"in": 1, "str": {"pre": 0, "str": "A"}}
    in_r = {"in": 1, "str": {"pre": 0, "str": "R"}}
    s0 = {"ie": 0, "sort": 0}
    bad_let = {"ie": 0, "letE": {"type": 0, "value": 0, "body": 0, "nondep": "yes"}}
    ind_t_bad = {"inductive": {"types": "x", "ctors": [], "recs": []}}
    ind_i_bad = {"inductive": {"types": [1], "ctors": [], "recs": []}}
    rec_bad_l = {"inductive": {"types": [], "ctors": [], "recs": [{**rec_base, "rules": "bad"}]}}
    rec_bad_o = {"inductive": {"types": [], "ctors": [], "recs": [{**rec_base, "rules": [1]}]}}
    bad_cases: list[tuple[str, list[object] | str, str]] = [
        ("bad_json", "{broken\n", "Invalid JSON"),
        ("not_obj", "[1,2,3]\n", "not a JSON object"),
        ("no_meta", [in_a], "missing meta"),
        ("dup_in", [meta, in_a, {"in": 1, "str": {"pre": 0, "str": "B"}}], "Duplicate name"),
        ("bad_in_kind", [meta, {"in": 1, "weird": {}}], "Unknown name"),
        ("dangling_name", [meta, {"in": 1, "str": {"pre": 99, "str": "A"}}], "Dangling name"),
        ("bad_int", [meta, {"in": True, "str": {"pre": 0, "str": "A"}}], "non-negative int"),
        ("bad_str", [meta, {"in": 1, "str": {"pre": 0, "str": 7}}], "Expected str"),
        ("bad_dict", [meta, {"in": 1, "str": "nope"}], "JSON object"),
        ("dup_il", [meta, {"il": 1, "succ": 0}, {"il": 1, "succ": 0}], "Duplicate level"),
        ("bad_max", [meta, {"il": 1, "max": [0]}], "2 elements"),
        ("bad_il", [meta, {"il": 1, "unknown": 0}], "Unknown level"),
        ("bad_intlist", [meta, {"il": 1, "max": "nope"}], "int list"),
        ("bad_intlist_el", [meta, {"il": 1, "max": [0, True]}], "Invalid int element"),
        ("dup_ie", [meta, s0, s0], "Duplicate expr"),
        ("bad_ie", [meta, {"ie": 0, "weird": 1}], "Unknown expr"),
        ("bad_bool", [meta, bad_let], "Expected bool"),
        ("bad_decl", [meta, {"unknown_decl": {}}], "Unknown NDJSON"),
        ("dup_decl", [meta, in_a, s0, ax1, ax1], "Duplicate declaration"),
        ("bad_ind_types", [meta, ind_t_bad], "must be a list"),
        ("bad_ind_item", [meta, ind_i_bad], "must be an object"),
        ("bad_rec_rules", [meta, in_r, s0, rec_bad_l], "must be a list"),
        ("bad_rec_rule_obj", [meta, in_r, s0, rec_bad_o], "must be an object"),
        ("dup_json_key", '{"meta":{"format":{"version":"3.1.0"}},"meta":{}}\n', "Duplicate JSON"),
        ("two_name_kinds", [meta, {"in": 1, "str": {"pre": 0, "str": "A"}, "num": {}}], "one kind"),
        ("two_decl_kinds", [meta, in_a, s0, {**ax1, "thm": {}}], "single declaration key"),
        ("extra_meta_key", [{"meta": {"format": {"version": "3.1.0"}, "bogus": 1}}], "Schema key"),
        ("extra_expr_key", [meta, in_a, {"ie": 0, "const": {"name": 1, "us": [], "x": 1}}], "key"),
    ]
    for label, payload, pattern in bad_cases:
        p = tmp_path / f"{label}.ndjson"
        if isinstance(payload, str):
            p.write_text(payload, encoding="utf-8")
        else:
            _write_lines(p, payload)
        with pytest.raises(ExportCertificateError, match=pattern):
            parse_lean4export_ndjson(p)

    # Blank line tolerance, missing root, dangling level/expr during closure/fingerprint
    def_p0 = {"def": {"name": 1, "levelParams": [], "type": 0, "value": 0, "safety": "safe"}}
    blank_bytes = (
        json.dumps(meta) + "\n\n" + json.dumps({"in": 1, "str": {"pre": 0, "str": "P"}}) + "\n"
        + json.dumps({"ie": 0, "sort": 99}) + "\n" + json.dumps(def_p0) + "\n"
    ).encode("utf-8")
    with pytest.raises(ExportCertificateError, match="missing from NDJSON"):
        _verify_mock(blank_bytes, blank_bytes, core_bytes, prop="Missing", forb=("X",))
    bad_lvl_bytes = blank_bytes + (
        json.dumps({"in": 2, "str": {"pre": 0, "str": "_erdos_verifier_target"}}) + "\n"
        + json.dumps({"ie": 1, "const": {"name": 1, "us": []}}) + "\n"
        + json.dumps({"thm": {"name": 2, "levelParams": [], "type": 1, "value": 0}}) + "\n"
    ).encode("utf-8")
    with pytest.raises(ExportCertificateError, match="Dangling level id"):
        _verify_mock(bad_lvl_bytes, blank_bytes, core_bytes, prop="P", forb=("X",))
    bad_expr_bytes = _ndjson_bytes([
        meta, {"in": 1, "str": {"pre": 0, "str": "P"}},
        {"def": {"name": 1, "levelParams": [], "type": 77, "value": 77, "safety": "safe"}},
    ])
    with pytest.raises(ExportCertificateError, match="Dangling expr id"):
        _verify_mock(bad_expr_bytes, bad_expr_bytes, core_bytes, prop="P", forb=("X",))
    stmt_simple = _ndjson_bytes([
        meta, {"in": 1, "str": {"pre": 0, "str": "P"}}, {"ie": 0, "sort": 0},
        {"def": {"name": 1, "levelParams": [], "type": 0, "value": 0, "safety": "safe"}},
    ])
    cand_bad_e = _ndjson_bytes([
        meta, {"in": 1, "str": {"pre": 0, "str": "P"}},
        {"in": 2, "str": {"pre": 0, "str": "_erdos_verifier_target"}},
        {"ie": 0, "sort": 0}, {"ie": 1, "const": {"name": 1, "us": []}},
        {"def": {"name": 1, "levelParams": [], "type": 0, "value": 88, "safety": "safe"}},
        {"thm": {"name": 2, "levelParams": [], "type": 1, "value": 0}},
    ])
    with pytest.raises(ExportCertificateError, match="Dangling expr id"):
        _verify_mock(cand_bad_e, stmt_simple, core_bytes, prop="P", forb=("X",))

    # (s9) Strict parser checks reachable past core-ref digest in verify_exported_certificate_bytes
    core_sha = __import__("hashlib").sha256(core_bytes).hexdigest()
    meta_ln = json.dumps(meta) + "\n"
    for bad_ndjson, err_pat in (
        (meta_ln + '{"in":1,"str":{"pre":0,"str":"P"},"str":{"pre":0,"str":"Q"}}\n', "Duplicate"),
        (meta_ln + '{"in":1,"str":{"pre":0,"str":"P"},"num":{"pre":0,"i":1}}\n', "kind"),
        (meta_ln + '{"in":1,"str":{"pre":0,"str":"P","extra":1}}\n', "Schema key mismatch"),
    ):
        with pytest.raises(ExportCertificateError, match=err_pat):
            verify_exported_certificate_bytes(
                export_bytes=bad_ndjson.encode("utf-8"), statement_ref_bytes=stmt_simple,
                core_ref_bytes=core_bytes, canonical_prop="P", forbidden_constants=("X",),
                expected_core_ref_sha256=core_sha,
            )

