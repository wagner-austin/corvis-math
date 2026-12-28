"""Pure-RUP proof-term renderer for kernel-checked LRAT replay in Lean 4.33.1.

Turns a pure-RUP LRAT certificate (zero `addRat` steps) into an untrusted Lean 4 proof module
proving `Statement.targetProp` (`targetCnf.Unsat`) by direct propositional RUP step theorems
and stride-16 clause extraction. Avoids `decide +kernel` array reduction, cutting peak RSS by
roughly an order of magnitude while staying strictly within `propext` and `Quot.sound` (zero
`Lean.ofReduceBool`, zero `sorry`, zero `set_option`), verified by Lean 4.33.1 + `leanchecker`
+ `nanoda_bin`.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from math_engine.solvers.sat_lrat_parse import LratCompactedAction

_CLAUSE_BLOCK_STRIDE = 16

_RUP_PREAMBLE: tuple[str, ...] = (
    "namespace RupTerm",
    "def litsSat (a : Nat -> Bool) : List (Prod Nat Bool) -> Prop",
    "  | [] => False",
    "  | (v, b) :: rest => Or (a v = b) (litsSat a rest)",
    "",
    "theorem litsSat_of_eval {a : Nat -> Bool} {cl : Std.Sat.CNF.Clause Nat}",
    "    (h : cl.eval a = true) : litsSat a cl := by",
    "  induction cl with",
    "  | nil => simp [Std.Sat.CNF.Clause.eval] at h",
    "  | cons hd tl ih =>",
    "    simp only [Std.Sat.CNF.Clause.eval, List.any_cons, Bool.or_eq_true, beq_iff_eq] at h",
    "    exact h.imp id ih",
    "",
    "theorem contra {a : Nat -> Bool} {v : Nat} {b : Bool}",
    "    (h1 : a v = b) (h2 : a v = !b) : False := by",
    "  rw [h1] at h2; cases b <;> contradiction",
    "",
    "theorem elimL {a : Nat -> Bool} {v : Nat} {b : Bool} {r : List (Prod Nat Bool)}",
    "    (h : litsSat a ((v, b) :: r)) (hf : a v = !b) : litsSat a r :=",
    "  h.elim (fun ht => False.elim (contra ht hf)) id",
    "",
    "theorem elimR {a : Nat -> Bool} {v : Nat} {b : Bool} {r : List (Prod Nat Bool)}",
    "    (h : litsSat a ((v, b) :: r)) (hr : litsSat a r -> False) : a v = b :=",
    "  h.elim id (fun hrest => False.elim (hr hrest))",
    "",
    "theorem elimSame {a : Nat -> Bool} {v : Nat} {b : Bool} {r : List (Prod Nat Bool)}",
    "    (h : litsSat a ((v, b) :: r)) (hr : litsSat a r -> a v = b) : a v = b :=",
    "  h.elim id hr",
    "",
    "theorem ofUnit {a : Nat -> Bool} {v : Nat} {b : Bool}",
    "    (h : litsSat a [(v, b)]) : a v = b :=",
    "  h.elim id False.elim",
    "",
    "theorem rupCons {a : Nat -> Bool} {v : Nat} {b : Bool} {r : List (Prod Nat Bool)}",
    "    (h : a v = !b -> litsSat a r) : litsSat a ((v, b) :: r) := by",
    "  cases hv : a v <;> cases b <;> simp_all [litsSat]",
    "",
    "theorem cnf_list_all {a : Nat -> Bool} {cs : Array (Std.Sat.CNF.Clause Nat)}",
    "    (h : (Std.Sat.CNF.mk cs).eval a = true) : cs.toList.all (fun c => c.eval a) = true := by",
    "  simpa [Std.Sat.CNF.eval, Array.all_eq_true, List.all_eq_true] using h",
    "",
    "theorem dropAll {a : Nat -> Bool} {l : List (Std.Sat.CNF.Clause Nat)} (k : Nat)",
    "    (h : l.all (fun c => c.eval a) = true) : (l.drop k).all (fun c => c.eval a) = true := by",
    "  rw [List.all_eq_true] at h ⊢",
    "  intro x hx; exact h x (List.mem_of_mem_drop hx)",
    "",
    "theorem getOpt {a : Nat -> Bool} {l : List (Std.Sat.CNF.Clause Nat)}",
    "    (h : l.all (fun c => c.eval a) = true) (i : Nat) {c : Std.Sat.CNF.Clause Nat}",
    "    (hi : l[i]? = some c) : litsSat a c := by",
    "  rw [List.all_eq_true] at h",
    "  exact litsSat_of_eval (h c (List.mem_of_getElem? hi))",
    "end RupTerm",
)


def _lit_lean(lit: int) -> str:
    return f"({abs(lit) - 1}, {'true' if lit > 0 else 'false'})"


def _clause_lean(cl: tuple[int, ...]) -> str:
    return "[" + ", ".join(_lit_lean(x) for x in cl) + "]"


def _refute_tail(expr: str, tail: Sequence[int], known: Mapping[int, str]) -> str:
    cur = expr
    for lit in tail:
        cur = f"(RupTerm.elimL {cur} {known[-lit]})"
    return cur


def _extract_unit(
    expr: str, tail: Sequence[int], unit_lit: int, known: Mapping[int, str]
) -> str:
    cur = expr
    pos = 0
    total = len(tail)
    wrappers: list[str] = []
    while True:
        while tail[pos] != unit_lit:
            cur = f"(RupTerm.elimL {cur} {known[-tail[pos]]})"
            pos += 1
        pos += 1
        if pos >= total:
            result = f"(RupTerm.ofUnit {cur})"
            break
        if unit_lit in tail[pos:]:
            wrappers.append(f"(RupTerm.elimSame {cur} (fun ht => ")
            cur = "ht"
        else:
            result = f"(RupTerm.elimR {cur} (fun ht => {_refute_tail('ht', tail[pos:], known)}))"
            break
    for prefix in reversed(wrappers):
        result = f"{prefix}{result}))"
    return result


def _hint_ref(hid: int, num_orig: int) -> str:
    return f"(orig_{hid} a h)" if hid <= num_orig else f"(der_{hid} a h)"


def _prove_hint(
    expr: str, cid: int, cl: tuple[int, ...], known: Mapping[int, str]
) -> tuple[int | None, str]:
    unassigned = {lit for lit in cl if -lit not in known}
    if not unassigned:
        return None, _refute_tail(expr, cl, known)
    if len(unassigned) > 1:
        raise ValueError(
            f"Pure-RUP hint clause {cid} is neither unit nor conflict "
            f"({len(unassigned)} unassigned literals)"
        )
    unit_lit = next(iter(unassigned))
    return unit_lit, _extract_unit(expr, cl, unit_lit, known)


def render_rup_proof_term_lean(
    *,
    clauses: Sequence[tuple[int, ...]],
    actions: Sequence[LratCompactedAction],
    statement_module: str = "Statement",
    statement_prop: str = "targetProp",
    proof_declaration: str = "lrat_unsat_theorem",
    cnf_ident: str = "targetCnf",
) -> str:
    """Render an untrusted pure-RUP proof-term Lean module proving `cnf_ident.Unsat`."""
    lines: list[str] = [f"import {statement_module}", "", *_RUP_PREAMBLE, ""]
    num_orig = len(clauses)
    clause_db: dict[int, tuple[int, ...]] = {i: cl for i, cl in enumerate(clauses, start=1)}
    step_lines: list[str] = []
    used_orig: set[int] = set()
    saw_empty = False

    for act in actions:
        if act.kind == "del":
            continue
        if act.kind == "addRat":
            raise ValueError("Pure-RUP proof-term renderer does not accept addRat actions")

        known: dict[int, str] = {}
        prefix = ""
        conflict_expr: str | None = None
        for idx, lit in enumerate(act.clause):
            hname = f"_a{idx}"
            prefix += f"RupTerm.rupCons fun {hname} => "
            if lit in known and conflict_expr is None:
                conflict_expr = f"(RupTerm.contra {known[lit]} {hname})"
            if -lit not in known:
                known[-lit] = hname

        body_lines: list[str] = []
        u_idx = 0
        if conflict_expr is None:
            for hid in act.rup_hints:
                if hid not in clause_db:
                    raise ValueError(f"Pure-RUP step {act.step_id} references unknown clause {hid}")
                hcl = clause_db[hid]
                if hid <= num_orig:
                    used_orig.add(hid)
                unit_lit, proof_expr = _prove_hint(_hint_ref(hid, num_orig), hid, hcl, known)
                if unit_lit is None:
                    conflict_expr = proof_expr
                    break
                if unit_lit not in known:
                    uname = f"u{u_idx}"
                    u_idx += 1
                    body_lines.append(f"    let {uname} := {proof_expr}")
                    known[unit_lit] = uname

        if conflict_expr is None:
            raise ValueError(f"Pure-RUP step {act.step_id} did not derive conflict")

        if act.kind == "addEmpty":
            step_lines.append("")
            step_lines.append(f"theorem {proof_declaration} : {statement_prop} :=")
            step_lines.append("  fun a => eq_false_of_ne_true fun h =>")
            step_lines.extend(body_lines)
            step_lines.append(f"    {conflict_expr}")
            saw_empty = True
            break
        clause_db[act.step_id] = act.clause
        step_lines.append(
            f"private theorem der_{act.step_id} (a : Nat -> Bool) "
            f"(h : {cnf_ident}.eval a = true) : "
            f"RupTerm.litsSat a {_clause_lean(act.clause)} :="
        )
        step_lines.append(f"  {prefix}False.elim (")
        step_lines.extend(body_lines)
        step_lines.append(f"    {conflict_expr}")
        step_lines.append("  )")

    if not saw_empty:
        raise ValueError("Pure-RUP proof-term renderer requires an addEmpty step")

    max_orig = max(used_orig) if used_orig else 0
    num_blocks = max(1, (max_orig + _CLAUSE_BLOCK_STRIDE - 1) // _CLAUSE_BLOCK_STRIDE)
    lines.append(
        f"private def blkList_0 : List (Std.Sat.CNF.Clause Nat) := {cnf_ident}.clauses.toList"
    )
    lines.append(
        f"private theorem blk_0 (a : Nat -> Bool) (h : {cnf_ident}.eval a = true) : "
        "blkList_0.all (fun c => c.eval a) = true := RupTerm.cnf_list_all h"
    )
    for b in range(1, num_blocks):
        lines.append(
            f"private def blkList_{b} : List (Std.Sat.CNF.Clause Nat) := "
            f"blkList_{b - 1}.drop {_CLAUSE_BLOCK_STRIDE}"
        )
        lines.append(
            f"private theorem blk_{b} (a : Nat -> Bool) (h : {cnf_ident}.eval a = true) : "
            f"blkList_{b}.all (fun c => c.eval a) = true := "
            f"RupTerm.dropAll {_CLAUSE_BLOCK_STRIDE} (blk_{b - 1} a h)"
        )
    for oid in sorted(used_orig):
        idx0 = oid - 1
        b = idx0 // _CLAUSE_BLOCK_STRIDE
        off = idx0 % _CLAUSE_BLOCK_STRIDE
        lines.append(
            f"private theorem orig_{oid} (a : Nat -> Bool) (h : {cnf_ident}.eval a = true) : "
            f"RupTerm.litsSat a {_clause_lean(clauses[idx0])} :="
        )
        lines.append(f"  RupTerm.getOpt (blk_{b} a h) {off} rfl")

    lines.extend(step_lines)
    return "\n".join(lines) + "\n"
