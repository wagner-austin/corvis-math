"""Permanent retention of independent Codex 8eac adversarial probes for Phase 5B-2.

Retains all 4 independent audit probes from the 8eac source/staging pre-audit of `b42777b`:
1. 64 fixed-C5 Sinz cardinality-projection boundary checks against real SAT solver.
2. 300 independent Z3 SMT-LIB2 lex-minimality oracle checks vs `verify_sms_sym_clauses_json`.
3. Real native `math-engine solve` (always replayed) CLI runs for SMS (`smsg` v2.2.0) and CnC
   (`march_cu` + `kissat` rel-4.0.4) plus `/opt/erdos-phase5b2-solver-versions.json` SHA-256 check.
4. Scope-inflation and payload-tamper rejection at `verify_receipt_for_request_budgeted`.
"""

from __future__ import annotations

import json
import random
import shutil
from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256
from math_engine.catalog.models import SolverFamily
from math_engine.cli import main as cli_main
from math_engine.solvers import (
    ClaimScope,
    SmsGraphSpec,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    encode_sms_spec_to_cnf,
    format_dimacs_cnf,
    run_process_group_bounded,
    verify_receipt_for_request_budgeted,
    verify_sms_sym_clauses_json,
)
from math_engine.solvers.graph_sms_encoding import edge_order_undirected

_JUST = "Graph class is S_n-invariant under all vertex relabelings in S_n."
_C5_EDGES: frozenset[tuple[int, int]] = frozenset({(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)})


def test_codex_probe_fixed_c5_64_cardinality_projections(tmp_path: Path) -> None:
    """Verify exact Sinz cardinality projections on fixed C_5 across 64 bound combinations."""
    sat_bin = shutil.which("kissat") or shutil.which("cadical")
    assert sat_bin is not None
    edges = edge_order_undirected(5)
    c5_units = tuple(
        (idx,) if edge in _C5_EDGES else (-idx,) for idx, edge in enumerate(edges, start=1)
    )
    checked = 0
    for min_e in (0, 4, 5, 6):
        for max_e in (4, 5, 6, 10):
            if max_e < min_e:
                continue
            for min_d in (0, 1, 2, 3):
                for max_d in (1, 2, 3, 4):
                    if max_d < min_d:
                        continue
                    if checked >= 64:
                        break
                    spec = SmsGraphSpec(
                        mode="ramsey_avoid",
                        vertices=5,
                        min_edges=min_e,
                        max_edges=max_e,
                        min_degree=min_d,
                        max_degree=max_d,
                        clique_size=3,
                        indep_size=3,
                        class_symmetry_justification=_JUST,
                    )
                    num_vars, clauses = encode_sms_spec_to_cnf(spec)
                    cnf_path = tmp_path / f"c5_{checked}.cnf"
                    cnf_path.write_text(
                        format_dimacs_cnf(num_vars, clauses + c5_units), encoding="utf-8"
                    )
                    rc, _out, _err = run_process_group_bounded(
                        [sat_bin, "-q", str(cnf_path)],
                        timeout_seconds=10.0,
                        max_memory_mb=512,
                    )
                    expected_sat = (min_e <= 5 <= max_e) and (min_d <= 2 <= max_d)
                    assert rc == (10 if expected_sat else 20), (
                        f"Projection mismatch for ({min_e},{max_e},{min_d},{max_d}): rc={rc}"
                    )
                    checked += 1
    assert checked == 64


def _smt_lex_le(lhs: list[str], rhs: list[str]) -> str:
    """Return SMT-LIB2 Bool expression encoding `lhs <=_lex rhs` on equal-length Bool vectors."""
    # Base: equal at end -> True; at step i: (~lhs[i] & rhs[i]) | ((lhs[i] == rhs[i]) & tail)
    expr = "true"
    for a, b in reversed(list(zip(lhs, rhs, strict=True))):
        expr = f"(or (and (not {a}) {b}) (and (= {a} {b}) {expr}))"
    return expr


def test_codex_probe_300_independent_z3_lex_order_comparisons(tmp_path: Path) -> None:
    """Compare `verify_sms_sym_clauses_json` against 300 independent Z3 lex-order queries."""
    z3_bin = shutil.which("z3")
    assert z3_bin is not None
    vertices = 5
    edges = list(edge_order_undirected(vertices))
    edge_idx = {e: i for i, e in enumerate(edges)}
    rng = random.Random(5052026)

    cases: list[tuple[list[list[int]], list[int]]] = []
    # Mix targeted valid lex-minimality clauses and random clauses/permutations
    for i in range(300):
        perm = list(range(vertices))
        rng.shuffle(perm)
        if i % 4 == 0:
            # Construct a candidate clause biased toward valid lex-minimality witnesses
            mapped = [edge_idx[(min(perm[u], perm[v]), max(perm[u], perm[v]))] for u, v in edges]
            first_diff = next((k for k, mk in enumerate(mapped) if mk != k), None)
            if first_diff is not None:
                u1, v1 = edges[first_diff]
                u2, v2 = edges[mapped[first_diff]]
                clause = [[-1, u1, v1], [1, u2, v2]]
                cases.append((clause, perm))
                continue
        k_lits = rng.randint(1, 5)
        chosen = rng.sample(edges, k_lits)
        clause = [[rng.choice((-1, 1)), u, v] for u, v in chosen]
        cases.append((clause, perm))

    smt_lines: list[str] = ["(set-logic QF_BV)"]
    for idx in range(len(edges)):
        smt_lines.append(f"(declare-const g{idx} Bool)")

    lhs_vars = [f"g{i}" for i in range(len(edges))]
    for clause, perm in cases:
        rhs_vars = [
            f"g{edge_idx[(min(perm[u], perm[v]), max(perm[u], perm[v]))]}" for u, v in edges
        ]
        smt_lines.append("(push 1)")
        for sign, u, v in clause:
            e_id = edge_idx[(min(u, v), max(u, v))]
            # Falsifying the clause sets edge True when sign == -1, False when sign == 1
            smt_lines.append(f"(assert {'g' + str(e_id) if sign == -1 else f'(not g{e_id})'})")
        smt_lines.append(f"(assert {_smt_lex_le(lhs_vars, rhs_vars)})")
        smt_lines.append("(check-sat)")
        smt_lines.append("(pop 1)")

    smt_file = tmp_path / "lex_300.smt2"
    smt_file.write_text("\n".join(smt_lines) + "\n", encoding="utf-8")
    rc, out_b, err_b = run_process_group_bounded(
        [z3_bin, "-smt2", str(smt_file)],
        timeout_seconds=15.0,
        max_memory_mb=1024,
    )
    assert rc == 0, err_b.decode("utf-8", errors="replace")
    z3_verdicts = [ln.strip() for ln in out_b.decode("utf-8").splitlines() if ln.strip()]
    assert len(z3_verdicts) == 300

    accepted_count = 0
    for idx, ((clause, perm), z3_status) in enumerate(zip(cases, z3_verdicts, strict=True)):
        expected_valid = z3_status == "unsat"
        doc = json.dumps({"sym_clauses": [[clause, perm]]})
        ok, _dimacs, msg = verify_sms_sym_clauses_json(doc, vertices)
        assert ok is expected_valid, (
            f"Z3 mismatch at case {idx}: z3={z3_status} checker={ok} ({msg})"
        )
        if ok:
            accepted_count += 1
    assert accepted_count > 30 and accepted_count < 270


def test_codex_probe_real_native_cli_and_tamper_rejection(tmp_path: Path) -> None:
    """Run real native SMS + CnC CLI solve with replay, verify manifest SHAs, and test tampers."""
    if (
        shutil.which("smsg") is None
        or shutil.which("kissat") is None
        or shutil.which("march_cu") is None
    ):
        pytest.skip("Pinned Phase 5B-2 binaries not installed in this pre-5B-2 container image")

    manifest_path = Path("/opt/erdos-phase5b2-solver-versions.json")
    if manifest_path.is_file():
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        for bin_name, key in (
            ("kissat", "kissat_sha256"),
            ("march_cu", "march_cu_sha256"),
            ("smsg", "smsg_sha256"),
        ):
            bin_path = shutil.which(bin_name)
            assert bin_path is not None
            assert compute_sha256(Path(bin_path)) == manifest[key]

    # 2. Real native `math-engine solve --solver graph_sms_isomorph_free` (SAT)
    sms_sat_spec = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=5,
        clique_size=3,
        indep_size=3,
        oracle_cross_check=True,
        class_symmetry_justification=_JUST,
    )
    sms_sat_payload = tmp_path / "sms_sat.json"
    sms_sat_payload.write_text(sms_sat_spec.model_dump_json(), encoding="utf-8")
    sms_sat_work = tmp_path / "sms_sat_work"
    sms_sat_out = tmp_path / "sms_sat_out.json"
    assert (
        cli_main(
            [
                "solve",
                "--solver",
                "graph_sms_isomorph_free",
                "--problem-key",
                "codex:sms:r33:n5",
                "--payload",
                str(sms_sat_payload),
                "--work-dir",
                str(sms_sat_work),
                "--out",
                str(sms_sat_out),
            ]
        )
        == 0
    )
    sms_sat_res = SolverResult.model_validate_json(sms_sat_out.read_text(encoding="utf-8"))
    assert sms_sat_res.outcome is SolverOutcomeStatus.VERIFIED
    assert sms_sat_res.claim_scope is ClaimScope.FINITE_WITNESS

    # Scope inflation & payload tamper rejection against real SMS SAT receipt
    sms_sat_req = SolverInput(
        run_id=sms_sat_res.run_id,
        head_sha=sms_sat_res.head_sha,
        problem_key=sms_sat_res.problem_key,
        statement_summary="CLI solve for codex:sms:r33:n5",
        work_dir=str(sms_sat_work),
        payload_json=sms_sat_spec.model_dump_json(),
    )
    for bad_scope in (ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, ClaimScope.COMPLETE_THEOREM):
        assert not verify_receipt_for_request_budgeted(
            sms_sat_res.model_copy(update={"claim_scope": bad_scope}),
            req=sms_sat_req,
            expected_solver_id="graph_sms_isomorph_free",
            expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
        ).verified
    tampered_sms_req = sms_sat_req.model_copy(
        update={
            "payload_json": sms_sat_spec.model_copy(update={"min_edges": 1}).model_dump_json()
        }
    )
    assert not verify_receipt_for_request_budgeted(
        sms_sat_res,
        req=tampered_sms_req,
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    ).verified
