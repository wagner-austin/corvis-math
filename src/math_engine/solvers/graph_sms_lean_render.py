"""Deterministic graph6 encoder and Lean 4.33.1 disproof renderer for E5 path-decomposition bridge.

Renders a self-contained untrusted `PathDecompDisproof.lean` module combining:
1. The once-for-all-inputs `PathDecompBridge.lean` theorem (`no_path_decomp_ulift_of_cnf_unsat`),
2. Shallow block-wise `rfl` proof `cnf_matches_encoder : witnessCnf = encodePathDecompCnf n edges k`
   over the exact clause list emitted by the Python per-graph CNF encoder (so a faulty encoder
   that drops even a redundant clause whose loss leaves CNF UNSAT is refused inside Lean's kernel),
3. Pure-RUP proof-term `witness_cnf_unsat : witnessCnf.Unsat` from `render_rup_proof_term_lean`,
4. Universe-polymorphic `disproof_theorem.{u} : ¬ canonicalProp.{u}` (with explicit BFS spanning
   walks when `target_variant == "erdos_583_connected"`).
"""

from __future__ import annotations

import itertools
from collections import deque
from collections.abc import Sequence
from pathlib import Path

from pydantic import BaseModel, Field

from erdos_verifier.lean_audit import ALLOWED_AXIOMS
from erdos_verifier.models import StatementLock
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.brain.state import canonical_statement_sha256, lock_closure_sha256
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.solvers.path_decomp_targets import PathDecompTargetVariant
from math_engine.solvers.sat_lrat_parse import (
    LratCompactedAction,
    LratReceiptProofStrategy,
    parse_and_compact_lrat,
)
from math_engine.solvers.sat_lrat_rup_term import render_rup_proof_term_lean

PATH_DECOMP_BRIDGE_LEAN_PATH = Path(__file__).resolve().with_name("PathDecompBridge.lean")
DISPROOF_PROOF_MODULE = "PathDecompDisproof"
DISPROOF_PROOF_DECLARATION = "disproof_theorem"
LEAN_DISPROOF_PROOF_FILENAME = f"{DISPROOF_PROOF_MODULE}.lean"
LEAN_DISPROOF_REPORT_FILENAME = "lean_disproof_report.json"
LEAN_DISPROOF_RECEIPT_FILENAME = "lean_disproof_receipt.json"
LEAN_DISPROOF_SECOND_KERNEL_SUBDIR = "second_kernel_lrat"
WITNESS_LRAT_FILENAME = "witness_refutation.lrat"


class PathDecompLeanReceipt(BaseModel):
    """Typed provenance & dual-kernel binding receipt for a Lean path-decomposition disproof."""

    model_config = STRICT_CONFIG

    target_variant: PathDecompTargetVariant
    problem_key: str = Field(min_length=1)
    vertices: int = Field(ge=3, le=62)
    max_paths: int = Field(ge=1, le=31)
    witness_edges: tuple[tuple[int, int], ...]
    cnf_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    drat_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    lrat_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    proof_strategy: LratReceiptProofStrategy
    statement_lean_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    lock_json_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    proof_lean_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    lean_report_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    axioms: tuple[str, ...]
    second_kernel_status: str = Field(min_length=1)


def encode_graph6_python(vertices: int, edges: Sequence[tuple[int, int]]) -> str:
    """Encode an undirected simple graph on `vertices` (`0 <= n <= 62`) into canonical graph6."""
    if vertices < 0 or vertices > 62:
        raise ValueError(f"encode_graph6_python supports 0 <= vertices <= 62, got {vertices}")
    edge_set: set[tuple[int, int]] = set()
    for u, v in edges:
        if u < 0 or v >= vertices or u >= v:
            raise ValueError(f"Invalid simple edge ({u}, {v}) for vertices={vertices}")
        edge_set.add((u, v))
    bits: list[int] = [
        1 if (i, j) in edge_set else 0 for j in range(1, vertices) for i in range(j)
    ]
    chars: list[str] = [chr(vertices + 63)]
    for pos in range(0, len(bits), 6):
        chunk = bits[pos : pos + 6]
        val = 0
        for idx, bit in enumerate(chunk):
            val |= bit << (5 - idx)
        chars.append(chr(val + 63))
    return "".join(chars)


def _fmt_edges(edges: Sequence[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({u}, {v})" for u, v in edges) + "]"


def _fmt_clause(clause: tuple[int, ...]) -> str:
    return "[" + ", ".join(f"({abs(x) - 1}, {'true' if x > 0 else 'false'})" for x in clause) + "]"


def _fmt_clauses(clauses: Sequence[tuple[int, ...]]) -> str:
    return "[" + ", ".join(_fmt_clause(cl) for cl in clauses) + "]"


def emit_block_cnf_equality_lean(
    prefix: str,
    vertices: int,
    edges: tuple[tuple[int, int], ...],
    max_paths: int,
    py_clauses: Sequence[tuple[int, ...]],
) -> tuple[list[str], str]:
    """Emit a block-structured clause list equal to `py_clauses` and prove `= encodePathDecompCnf`.

    Preserves `py_clauses` verbatim (never adding, removing, or reordering any clause) so any
    divergence from the canonical Lean encoder fails kernel typechecking at `cnf_matches_encoder`.
    """
    edges_lit = _fmt_edges(edges)
    cl_ty = "List (Std.Sat.CNF.Clause Nat)"
    if not edges:
        lines = [
            f"private def {prefix}_py : {cl_ty} := {_fmt_clauses(py_clauses)}",
            f"private theorem {prefix}_cnf_eq : Std.Sat.CNF.mk (Array.mk {prefix}_py) = "
            f"PathDecompBridge.encodePathDecompCnf {vertices} {edges_lit} {max_paths} := rfl",
        ]
        return lines, f"{prefix}_py"

    av = sorted({v for edge in edges for v in edge})
    m = len(edges)
    a = len(av)
    rl = max(0, vertices - 1)
    deg_map: dict[int, int] = {v: 0 for v in av}
    for u, v in edges:
        deg_map[u] += 1
        deg_map[v] += 1

    edge_cover_len = m * (1 + (2 * max_paths) * (2 * max_paths - 1) // 2)
    deg_len = sum(2 * (deg_map[v] * (deg_map[v] - 1) // 2) for v in av)
    mono_len = a * max(0, rl - 1)
    prog_len = 2 * m * (2 + max(0, rl - 1))
    start_def_len = sum(2 * deg_map[v] + 3 for v in av)
    amo_len = a * (a - 1) // 2

    pos = 0

    def _take(cnt: int) -> tuple[tuple[int, ...], ...]:
        nonlocal pos
        sl = tuple(py_clauses[pos : pos + cnt])
        pos += len(sl)
        return sl

    ec_sl = _take(edge_cover_len)
    color_blocks: list[tuple[tuple[tuple[int, ...], ...], ...]] = []
    for c in range(max_paths):
        b_deg = _take(deg_len)
        b_mono = _take(mono_len)
        b_prog = _take(prog_len)
        b_sd = _take(start_def_len)
        b_amo = _take(amo_len)
        if c == max_paths - 1 and pos < len(py_clauses):
            b_amo = b_amo + tuple(py_clauses[pos:])
            pos = len(py_clauses)
        color_blocks.append((b_deg, b_mono, b_prog, b_sd, b_amo))

    av_lit = "[" + ", ".join(str(v) for v in av) + "]"
    lines = [
        f"private def {prefix}_ec : {cl_ty} := {_fmt_clauses(ec_sl)}",
        f"private theorem {prefix}_ec_eq : {prefix}_ec = "
        f"PathDecompBridge.encodeEdgeCoverClauses {max_paths} {m} {edges_lit} := rfl",
    ]
    for c, (b_deg, b_mono, b_prog, b_sd, b_amo) in enumerate(color_blocks):
        lines.extend(
            [
                f"private def {prefix}_c{c}_deg : {cl_ty} := {_fmt_clauses(b_deg)}",
                f"private def {prefix}_c{c}_mono : {cl_ty} := {_fmt_clauses(b_mono)}",
                f"private def {prefix}_c{c}_prog : {cl_ty} := {_fmt_clauses(b_prog)}",
                f"private def {prefix}_c{c}_sd : {cl_ty} := {_fmt_clauses(b_sd)}",
                f"private def {prefix}_c{c}_amo : {cl_ty} := {_fmt_clauses(b_amo)}",
                f"private def {prefix}_c{c} : {cl_ty} := "
                f"{prefix}_c{c}_deg ++ {prefix}_c{c}_mono ++ {prefix}_c{c}_prog ++ "
                f"{prefix}_c{c}_sd ++ {prefix}_c{c}_amo",
                f"private theorem {prefix}_c{c}_deg_eq : {prefix}_c{c}_deg = "
                f"PathDecompBridge.encodeDegClauses {m} {c} {edges_lit} {av_lit} := rfl",
                f"private theorem {prefix}_c{c}_mono_eq : {prefix}_c{c}_mono = "
                f"PathDecompBridge.encodeMonoClauses {vertices} {max_paths} {m} {a} {c} := rfl",
                f"private theorem {prefix}_c{c}_prog_eq : {prefix}_c{c}_prog = "
                f"PathDecompBridge.encodeProgClauses {vertices} {max_paths} {m} {a} {c} "
                f"{edges_lit} {av_lit} := rfl",
                f"private theorem {prefix}_c{c}_sd_eq : {prefix}_c{c}_sd = "
                f"PathDecompBridge.encodeStartDefClauses {vertices} {max_paths} {m} {a} {c} "
                f"{edges_lit} {av_lit} := rfl",
                f"private theorem {prefix}_c{c}_amo_eq : {prefix}_c{c}_amo = "
                f"PathDecompBridge.encodeStartAmoClauses {vertices} {max_paths} {m} {a} {c} := rfl",
                f"private theorem {prefix}_c{c}_eq : {prefix}_c{c} = "
                f"PathDecompBridge.encodeColorClauses {vertices} {max_paths} {m} {a} "
                f"{edges_lit} {av_lit} {c} :=\n"
                "  PathDecompBridge.append_eq_of_eq\n"
                "    (PathDecompBridge.append_eq_of_eq\n"
                "      (PathDecompBridge.append_eq_of_eq\n"
                f"        (PathDecompBridge.append_eq_of_eq "
                f"{prefix}_c{c}_deg_eq {prefix}_c{c}_mono_eq)\n"
                f"        {prefix}_c{c}_prog_eq)\n"
                f"      {prefix}_c{c}_sd_eq)\n"
                f"    {prefix}_c{c}_amo_eq",
            ]
        )

    tail_expr = "[]"
    tail_proof = "rfl"
    for c in range(max_paths - 1, -1, -1):
        tail_expr = f"({prefix}_c{c} ++ {tail_expr})"
        tail_proof = f"(PathDecompBridge.append_eq_of_eq {prefix}_c{c}_eq {tail_proof})"

    lines.extend(
        [
            f"private def {prefix}_py : {cl_ty} := {prefix}_ec ++ {tail_expr}",
            f"private theorem {prefix}_eq_list : {prefix}_py = "
            f"PathDecompBridge.encodePathDecompClauses {vertices} {edges_lit} {max_paths} :=\n"
            f"  PathDecompBridge.append_eq_of_eq {prefix}_ec_eq {tail_proof}",
            f"private theorem {prefix}_cnf_eq : Std.Sat.CNF.mk (Array.mk {prefix}_py) = "
            f"PathDecompBridge.encodePathDecompCnf {vertices} {edges_lit} {max_paths} :=\n"
            f"  PathDecompBridge.cnf_mk_eq_of_clauses_eq {prefix}_eq_list",
        ]
    )
    return lines, f"{prefix}_py"


def emit_connected_walk_lines(vertices: int, edges: tuple[tuple[int, int], ...]) -> list[str]:
    """Emit explicit BFS reachability proof for `((edgeGraph n edges).comap down).Connected`."""
    adj: list[list[int]] = [[] for _ in range(vertices)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    parent: dict[int, int] = {0: 0}
    queue: deque[int] = deque([0])
    while queue:
        cur = queue.popleft()
        for nxt in sorted(adj[cur]):
            if nxt not in parent:
                parent[nxt] = cur
                queue.append(nxt)
    if len(parent) != vertices:
        raise ValueError("Cannot emit Connected proof for a disconnected witness graph")

    edges_lit = _fmt_edges(edges)
    g_expr = f"((PathDecompBridge.edgeGraph {vertices} {edges_lit}).comap ULift.down.{{u}})"
    lines: list[str] = [
        f"  have hConn : {g_expr}.Connected := by",
        f"    have : Nonempty (ULift.{{u}} (Fin {vertices})) := "
        f"⟨ULift.up.{{u}} (⟨0, by decide⟩ : Fin {vertices})⟩",
        "    refine SimpleGraph.Connected.mk (fun a b => ?_)",
        f"    have hFromZero : ∀ v : ULift.{{u}} (Fin {vertices}), "
        f"{g_expr}.Reachable (ULift.up.{{u}} (⟨0, by decide⟩ : Fin {vertices})) v := by",
        "      intro v",
        "      rcases v with ⟨⟨val, hlt⟩⟩",
    ]
    for target in range(vertices):
        path: list[int] = []
        node = target
        while node != 0:
            path.append(node)
            node = parent[node]
        path.append(0)
        path.reverse()
        walk_expr = "SimpleGraph.Walk.nil"
        for src, dst in reversed(list(itertools.pairwise(path))):
            walk_expr = (
                f"(SimpleGraph.Walk.cons "
                f"(u := ULift.up.{{u}} (⟨{src}, by decide⟩ : Fin {vertices})) "
                f"(v := ULift.up.{{u}} (⟨{dst}, by decide⟩ : Fin {vertices})) "
                f"(by dsimp [SimpleGraph.comap, PathDecompBridge.edgeGraph]; decide) {walk_expr})"
            )
        lines.append(
            f"      have h_{target} : val = {target} → {g_expr}.Reachable "
            f"(ULift.up.{{u}} (⟨0, by decide⟩ : Fin {vertices})) "
            "(ULift.up.{u} ⟨val, hlt⟩) := by"
        )
        lines.append(f"        intro hv; subst hv; exact ⟨{walk_expr}⟩")
    cases_chain = " | ".join(f"exact h_{i} rfl" for i in range(vertices))
    lines.append(f"      interval_cases val <;> (first | {cases_chain})")
    lines.append("    exact (hFromZero a).symm.trans (hFromZero b)")
    return lines


def render_path_decomp_disproof_lean(
    *,
    vertices: int,
    edges: tuple[tuple[int, int], ...],
    max_paths: int,
    clauses: Sequence[tuple[int, ...]],
    actions: Sequence[LratCompactedAction],
    target_variant: PathDecompTargetVariant,
) -> tuple[str, LratReceiptProofStrategy]:
    """Render `PathDecompDisproof.lean` proving `disproof_theorem.{u} : ¬ canonicalProp.{u}`."""
    if any(act.kind == "addRat" for act in actions):
        raise ValueError(
            "LRAT proof contains addRat steps unsupported by pure-RUP path-decomp bridge"
        )
    rup_src = render_rup_proof_term_lean(
        clauses=clauses,
        actions=actions,
        statement_module="Statement",
        statement_prop="witnessCnf.Unsat",
        proof_declaration="witness_cnf_unsat",
        cnf_ident="witnessCnf",
    )
    bridge_body = "\n".join(
        ln
        for ln in PATH_DECOMP_BRIDGE_LEAN_PATH.read_text(encoding="utf-8").splitlines()
        if ln.strip() != "import Statement"
    )
    rup_body = "\n".join(
        ln for ln in rup_src.splitlines() if ln.strip() != "import Statement"
    )
    eq_lines, py_ident = emit_block_cnf_equality_lean("w", vertices, edges, max_paths, clauses)
    edges_lit = _fmt_edges(edges)

    theorem_lines: list[str] = [
        f"theorem {DISPROOF_PROOF_DECLARATION}.{{u}} : ¬ canonicalProp.{{u}} := by",
        "  intro h",
    ]
    if target_variant == "erdos_583_connected":
        theorem_lines.extend(emit_connected_walk_lines(vertices, edges))
        theorem_lines.append(
            f"  obtain ⟨D, hPaths, hDecomp, hCard⟩ := h (V := ULift.{{u}} (Fin {vertices})) "
            f"((PathDecompBridge.edgeGraph {vertices} {edges_lit}).comap ULift.down) hConn"
        )
    else:
        theorem_lines.append(
            f"  obtain ⟨D, hPaths, hDecomp, hCard⟩ := h (V := ULift.{{u}} (Fin {vertices})) "
            f"((PathDecompBridge.edgeGraph {vertices} {edges_lit}).comap ULift.down)"
        )
    theorem_lines.extend(
        [
            f"  have hBound : D.card ≤ {max_paths} := by",
            f"    have hceil : Nat.ceil ((({vertices} : Nat) : Rat) / 2) ≤ {max_paths} := "
            "by norm_num",
            "    simpa [Fintype.card_ulift, Fintype.card_fin] using hCard.trans hceil",
            f"  exact PathDecompBridge.no_path_decomp_ulift_of_cnf_unsat.{{u}} {vertices} "
            f"{max_paths} {edges_lit} (by decide) (cnf_matches_encoder ▸ witness_cnf_unsat) "
            "⟨D, hPaths, hDecomp, hBound⟩",
        ]
    )

    source = (
        "\n".join(
            [
                "import Statement",
                bridge_body,
                "",
                *eq_lines,
                f"private def witnessCnf : Std.Sat.CNF Nat := Std.Sat.CNF.mk (Array.mk {py_ident})",
                f"private theorem cnf_matches_encoder : witnessCnf = "
                f"PathDecompBridge.encodePathDecompCnf {vertices} {edges_lit} {max_paths} := "
                "w_cnf_eq",
                "",
                rup_body,
                "",
                *theorem_lines,
                "",
            ]
        )
        + "\n"
    )
    return source, "rup_proof_term"


def render_path_decomp_disproof_from_lrat(
    *,
    vertices: int,
    edges: tuple[tuple[int, int], ...],
    max_paths: int,
    num_vars: int,
    clauses: Sequence[tuple[int, ...]],
    lrat_text: str,
    target_variant: PathDecompTargetVariant,
) -> tuple[str, LratReceiptProofStrategy]:
    """Parse compacted LRAT against `(num_vars, clauses)` and render `PathDecompDisproof.lean`."""
    _max_var, actions = parse_and_compact_lrat(
        lrat_text,
        num_cnf_clauses=len(clauses),
        num_vars=num_vars,
    )
    return render_path_decomp_disproof_lean(
        vertices=vertices,
        edges=edges,
        max_paths=max_paths,
        clauses=clauses,
        actions=actions,
        target_variant=target_variant,
    )


def verify_path_decomp_report_binding(
    *,
    report: SharedLeanVerificationReport,
    receipt: PathDecompLeanReceipt,
    lock: StatementLock,
    expected_proof_sha: str,
    expected_strategy: LratReceiptProofStrategy,
    label: str,
    expected_export_sha: str | None = None,
) -> tuple[bool, str]:
    """Bind a saved or replayed Lean verification report to the sealed proof, lock, and receipt."""
    if (
        not report.passed
        or not report.lock_verified
        or not report.all_owned_expr_passed
        or not report.stock_replay_passed
        or report.axiom_check is None
        or report.dual_kernel_receipt is None
    ):
        return (
            False,
            f"{label} Lean disproof report is incomplete or failed: {report.failure_summary()}",
        )
    if (
        report.problem_id != lock.problem_id
        or report.proof_module != DISPROOF_PROOF_MODULE
        or report.proof_declaration != DISPROOF_PROOF_DECLARATION
        or report.canonical_prop != lock.canonical_prop
    ):
        return False, f"{label} Lean disproof report target metadata does not match locked target"
    dual = report.dual_kernel_receipt
    if dual.proof_artifact_sha256 != expected_proof_sha:
        return False, f"{label} Lean disproof report proof_artifact_sha256 mismatch"
    if dual.statement_sha256 != canonical_statement_sha256(lock):
        return False, f"{label} Lean disproof report statement_sha256 mismatch"
    if dual.lock_closure_sha256 != lock_closure_sha256(lock):
        return False, f"{label} Lean disproof report lock_closure_sha256 mismatch"
    if not dual.dual_kernel_certified or dual.second_kernel_status != "PASS":
        return False, f"{label} Lean disproof report is not dual-kernel PASS"
    if expected_export_sha is not None and dual.export_ndjson_sha256 != expected_export_sha:
        return (
            False,
            f"{label} Lean disproof report export_ndjson_sha256 does not match retained export",
        )
    ax = report.axiom_check
    bad_axioms = [a for a in ax.axioms if a not in ALLOWED_AXIOMS]
    if not ax.passed or bad_axioms:
        return False, f"{label} Lean disproof report failed axiom check: axioms={bad_axioms}"
    if receipt.proof_strategy != expected_strategy:
        return (
            False,
            f"PathDecompLeanReceipt proof_strategy={receipt.proof_strategy!r} "
            f"!= {expected_strategy!r}",
        )
    if receipt.axioms != ax.axioms:
        return False, f"PathDecompLeanReceipt axioms do not match {label.lower()} Lean report"
    if receipt.second_kernel_status != dual.second_kernel_status:
        return (
            False,
            f"PathDecompLeanReceipt second_kernel_status does not match "
            f"{label.lower()} Lean report",
        )
    return True, "ok"


def verify_path_decomp_receipt_matches(
    *,
    receipt: PathDecompLeanReceipt,
    target_variant: PathDecompTargetVariant,
    problem_key: str,
    vertices: int,
    max_paths: int,
    witness_edges: tuple[tuple[int, int], ...],
    cnf_sha256: str | None,
    drat_sha256: str | None,
    lrat_sha256: str,
    statement_lean_sha256: str,
    lock_json_sha256: str,
    proof_lean_sha256: str,
    lean_report_sha256: str,
) -> tuple[bool, str]:
    """Check that `PathDecompLeanReceipt` fields match the sealed artifact and locked target."""
    if (
        receipt.target_variant != target_variant
        or receipt.problem_key != problem_key
        or receipt.vertices != vertices
        or receipt.max_paths != max_paths
        or receipt.witness_edges != witness_edges
        or receipt.cnf_sha256 != cnf_sha256
        or receipt.drat_sha256 != drat_sha256
        or receipt.lrat_sha256 != lrat_sha256
        or receipt.statement_lean_sha256 != statement_lean_sha256
        or receipt.lock_json_sha256 != lock_json_sha256
        or receipt.proof_lean_sha256 != proof_lean_sha256
        or receipt.lean_report_sha256 != lean_report_sha256
    ):
        return False, "PathDecompLeanReceipt fields do not match sealed artifact or locked target"
    return True, "ok"
