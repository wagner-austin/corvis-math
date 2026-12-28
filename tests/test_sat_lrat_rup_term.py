"""Tests for unified pure-RUP proof-term LRAT replay, real RAT dispatch, and sweep notes."""

from __future__ import annotations

from pathlib import Path

import pytest

from erdos_verifier.lean_audit import preflight_lean_source
from math_engine.solvers.sat_lrat_parse import (
    PROOF_MODULE,
    LratCompactedAction,
    build_cadical_drat_cmd,
    render_lrat_proof_lean,
    select_lrat_proof_strategy,
)
from math_engine.solvers.sat_lrat_rup_term import render_rup_proof_term_lean

HEAD_SHA = "e" * 40
SHA_A = "a" * 64
SHA_B = "b" * 64
SHA_C = "c" * 64


def test_rup_proof_term_renderer_all_branches_and_refusals() -> None:
    """Cover every RUP helper branch (ofUnit, elimL, elimR, elimSame, contra, >64) & errors."""
    # 70 clauses so stride-16 generates blkList_0..blkList_4 (plus dropAll).
    padding = tuple((2, 3) for _ in range(65))
    clauses: tuple[tuple[int, ...], ...] = (
        *padding,
        (-1, 3, 3),  # 66: falsified lit first + dup unit lit -> exercises elimL + elimSame + ofUnit
        (2, -3),     # 67: unit lit first -> exercises elimR
        (-1, -2),    # 68: conflict clause
        (-2, 1),     # 69
        (1,),        # 70: unit clause -> exercises ofUnit
    )
    actions = (
        LratCompactedAction(kind="del", step_id=71, del_ids=(1,)),
        # Tautological clause (1, -1) -> exercises contra without hints
        LratCompactedAction(kind="addRup", step_id=71, clause=(1, -1), rup_hints=()),
        # Duplicate literal in clause + repeated hint id + unit already known
        LratCompactedAction(
            kind="addRup",
            step_id=72,
            clause=(-1, -1),
            rup_hints=(66, 66, 67, 68),
        ),
        LratCompactedAction(kind="addEmpty", step_id=73, rup_hints=(70, 72)),
    )
    assert select_lrat_proof_strategy(actions) == "rup_proof_term"
    strategy, src = render_lrat_proof_lean(num_vars=3, clauses=clauses, actions=actions)
    assert strategy == "rup_proof_term"
    assert "blkList_1" in src
    assert "RupTerm.elimSame" in src
    assert "RupTerm.elimR" in src
    assert "RupTerm.ofUnit" in src
    assert "RupTerm.contra" in src
    assert "decide +kernel" not in src
    assert not preflight_lean_source(f"{PROOF_MODULE}.lean", src).findings

    # Shared CaDiCaL command helper
    assert build_cadical_drat_cmd(Path("/a.cnf"), Path("/b.drat")) == [
        "cadical",
        "--no-binary",
        "/a.cnf",
        "/b.drat",
    ]

    # Refusals
    with pytest.raises(ValueError, match="does not accept addRat"):
        render_rup_proof_term_lean(
            clauses=((1,), (-1,)),
            actions=(
                LratCompactedAction(
                    kind="addRat",
                    step_id=3,
                    clause=(2,),
                    pivot=2,
                    rup_hints=(),
                    rat_hints=(),
                ),
            ),
        )
    with pytest.raises(ValueError, match="references unknown clause 99"):
        render_rup_proof_term_lean(
            clauses=((1,), (-1,)),
            actions=(LratCompactedAction(kind="addEmpty", step_id=3, rup_hints=(99,)),),
        )
    with pytest.raises(ValueError, match="neither unit nor conflict"):
        render_rup_proof_term_lean(
            clauses=((1, 2), (-1, -2)),
            actions=(LratCompactedAction(kind="addEmpty", step_id=3, rup_hints=(1,)),),
        )
    with pytest.raises(ValueError, match="did not derive conflict"):
        render_rup_proof_term_lean(
            clauses=((1,), (-2,)),
            actions=(LratCompactedAction(kind="addEmpty", step_id=3, rup_hints=(1,)),),
        )
    with pytest.raises(ValueError, match="requires an addEmpty step"):
        render_rup_proof_term_lean(
            clauses=((1,), (-1,)),
            actions=(LratCompactedAction(kind="addRup", step_id=3, clause=(1, -1), rup_hints=()),),
        )
