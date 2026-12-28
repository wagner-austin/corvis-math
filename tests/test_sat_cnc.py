"""Tests for atomic bundle publication and standalone SAT CnC artifact verification."""

from __future__ import annotations

import os
import shutil
import stat
import subprocess
from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256
from math_engine.solvers import (
    SatCncArtifact,
    SatCncCubeProof,
    SatCncSpec,
    atomic_publish_bundle,
    build_cover_cnf,
    parse_icnf_cubes,
    parse_sat_model_output,
    verify_sat_assignment,
    verify_sat_cnc_artifact,
)
from math_engine.solvers.sat_cnc_verify import (
    verify_drat_proof_bounded,
    verify_sat_cnc_receipt_on_disk,
)
from math_engine.solvers.sat_drat import format_dimacs_cnf


def _write_exec(path: Path, body: str) -> str:
    path.write_text(body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return str(path)


def test_atomic_publish_bundle_happy_and_rollback(tmp_path: Path) -> None:
    stage = tmp_path / "stage"
    target = tmp_path / "target"
    stage.mkdir()
    target.mkdir()

    (stage / "a.txt").write_text("new-a", encoding="utf-8")
    (stage / "b.txt").write_text("new-b", encoding="utf-8")
    (target / "a.txt").write_text("sentinel-a", encoding="utf-8")

    # Input validation guards
    with pytest.raises(ValueError, match="at least one"):
        atomic_publish_bundle(stage, target, ())
    with pytest.raises(ValueError, match="flat regular"):
        atomic_publish_bundle(stage, target, ("../bad.txt",))
    with pytest.raises(ValueError, match="Duplicate"):
        atomic_publish_bundle(stage, target, ("a.txt", "a.txt"))
    with pytest.raises(ValueError, match="missing or symlink"):
        atomic_publish_bundle(stage, target, ("missing.txt",))

    sym_dst = target / "sym.txt"
    sym_dst.symlink_to(target / "a.txt")
    (stage / "sym.txt").write_text("x", encoding="utf-8")
    with pytest.raises(ValueError, match="symlink destination"):
        atomic_publish_bundle(stage, target, ("sym.txt",))
    sym_dst.unlink()

    # Mid-bundle failure rolls back overwritten sentinel AND removes newly created file
    calls = 0

    def _boom_on_second(src: Path, dst: Path) -> None:
        nonlocal calls
        calls += 1
        if calls == 2:
            raise OSError("simulated disk full on second replace")
        os.replace(src, dst)

    (stage / "c.txt").write_text("new-c", encoding="utf-8")
    with pytest.raises(OSError, match="disk full"):
        atomic_publish_bundle(stage, target, ("a.txt", "b.txt"), replace_fn=_boom_on_second)
    assert (target / "a.txt").read_text(encoding="utf-8") == "sentinel-a"
    assert not (target / "b.txt").exists()

    # Also exercise rollback of newly created file before failure on third file
    calls2 = 0

    def _boom_on_third(src: Path, dst: Path) -> None:
        nonlocal calls2
        calls2 += 1
        if calls2 == 3:
            raise RuntimeError("mid-bundle crash")
        os.replace(src, dst)

    with pytest.raises(RuntimeError, match="mid-bundle crash"):
        atomic_publish_bundle(
            stage, target, ("a.txt", "b.txt", "c.txt"), replace_fn=_boom_on_third
        )
    assert (target / "a.txt").read_text(encoding="utf-8") == "sentinel-a"
    assert not (target / "b.txt").exists()
    assert not (target / "c.txt").exists()

    # Happy path
    atomic_publish_bundle(stage, target, ("a.txt", "b.txt"))
    assert (target / "a.txt").read_text(encoding="utf-8") == "new-a"
    assert (target / "b.txt").read_text(encoding="utf-8") == "new-b"


def test_sat_cnc_parsers_and_validators(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="out-of-range"):
        SatCncSpec(
            num_vars=2,
            base_clauses=((1, 3),),
            symmetry_justification="none",
            encoding_bridge_note="test",
        )
    with pytest.raises(ValueError, match="out-of-range"):
        SatCncSpec(
            num_vars=2,
            base_clauses=((0,),),
            symmetry_justification="none",
            encoding_bridge_note="test",
        )

    assert parse_icnf_cubes("c header\n\na 1 -2 0\na 0\n", 2) == ((1, -2), ())
    with pytest.raises(ValueError, match="Unsupported iCNF"):
        parse_icnf_cubes("x 1 0\n", 2)
    with pytest.raises(ValueError, match="missing terminating"):
        parse_icnf_cubes("a 1 2\n", 2)
    with pytest.raises(ValueError, match="Non-integer"):
        parse_icnf_cubes("a foo 0\n", 2)
    with pytest.raises(ValueError, match="Out-of-range"):
        parse_icnf_cubes("a 5 0\n", 2)
    with pytest.raises(ValueError, match="zero cubes"):
        parse_icnf_cubes("c only comment\n\n", 2)

    assert parse_sat_model_output("s SATISFIABLE\nv 1 -2 0\n", 2) == {1: True, 2: False}
    assert parse_sat_model_output("v\nv 1 -2\n", 2) == {1: True, 2: False}
    assert parse_sat_model_output("s UNSAT\n", 2) is None
    assert parse_sat_model_output("v bad 0\n", 2) is None
    assert parse_sat_model_output("v 99 0\n", 2) is None
    assert parse_sat_model_output("v 0\n", 2) is None

    spec = SatCncSpec(
        num_vars=2,
        base_clauses=((1, 2), (-1,)),
        symmetry_justification="none",
        encoding_bridge_note="test",
    )
    ok_a, _ = verify_sat_assignment(spec, {1: False, 2: True})
    assert ok_a
    ok_b, msg_b = verify_sat_assignment(spec, {1: True, 2: True})
    assert not ok_b and "clause 2" in msg_b
    ok_u, _ = verify_sat_assignment(spec, {})
    assert not ok_u

    assert "p cnf 2 2" in build_cover_cnf(spec, ((1,), (-1,)), "tautology_dual_drat")
    assert build_cover_cnf(spec, ((),), "tautology_dual_drat") == "p cnf 2 2\n1 0\n-1 0\n"
    assert "p cnf 2 4" in build_cover_cnf(spec, ((1,), (-1,)), "residual_cnf_drat")

    ok_to, timed_out, _ = verify_drat_proof_bounded(
        tmp_path / "x.cnf",
        tmp_path / "x.drat",
        drat_trim_bin="drat-trim",
        timeout_seconds=0.0,
        max_memory_mb=256,
    )
    assert not ok_to and timed_out

    slow_drat = _write_exec(tmp_path / "slow_drat.sh", "#!/bin/sh\nsleep 2\n")
    ok_to2, timed_out2, _ = verify_drat_proof_bounded(
        tmp_path / "x.cnf",
        tmp_path / "x.drat",
        drat_trim_bin=slow_drat,
        timeout_seconds=0.05,
        max_memory_mb=256,
    )
    assert not ok_to2 and timed_out2


def test_sat_cnc_verify_artifact_direct_and_negative_branches(tmp_path: Path) -> None:
    drat_bin = shutil.which("drat-trim")
    cadical = shutil.which("cadical")
    if drat_bin is None or cadical is None:
        pytest.skip("drat-trim or cadical not installed on host")

    spec = SatCncSpec(
        num_vars=2,
        base_clauses=((1,), (-1,)),
        symmetry_clauses=(),
        symmetry_justification="none",
        encoding_bridge_note="trivial unsat",
    )
    work = tmp_path / "cnc_verified"
    work.mkdir()
    problem_cnf = work / "problem.cnf"
    problem_cnf.write_text(
        format_dimacs_cnf(spec.num_vars, spec.base_clauses + spec.symmetry_clauses),
        encoding="utf-8",
    )
    cubes_file = work / "cubes.icnf"
    cubes_file.write_text("a 1 0\na -1 0\n", encoding="utf-8")
    cover_cnf = work / "cover.cnf"
    cover_cnf.write_text(
        build_cover_cnf(spec, ((1,), (-1,)), "tautology_dual_drat"), encoding="utf-8"
    )
    cover_drat = work / "cover.drat"
    subprocess.run([cadical, "--no-binary", str(cover_cnf), str(cover_drat)], check=False)

    cube_proofs: list[SatCncCubeProof] = []
    for idx, cube in enumerate(((1,), (-1,))):
        c_cnf = work / f"cube_{idx}.cnf"
        c_drat = work / f"cube_{idx}.drat"
        c_cnf.write_text(
            format_dimacs_cnf(
                spec.num_vars, spec.base_clauses + spec.symmetry_clauses + ((cube[0],),)
            ),
            encoding="utf-8",
        )
        subprocess.run([cadical, "--no-binary", str(c_cnf), str(c_drat)], check=False)
        cube_proofs.append(
            SatCncCubeProof(
                cube_index=idx,
                literals=cube,
                proof_filename=c_drat.name,
                proof_sha256=compute_sha256(c_drat),
            )
        )

    art = SatCncArtifact(
        problem_key="trivial:unsat",
        spec=spec,
        combined_cnf_sha256=compute_sha256(problem_cnf),
        cubes_sha256=compute_sha256(cubes_file),
        cube_count=2,
        outcome_kind="unsat_cnc",
        cover_mode="tautology_dual_drat",
        cover_cnf_sha256=compute_sha256(cover_cnf),
        cover_proof_filename=cover_drat.name,
        cover_proof_sha256=compute_sha256(cover_drat),
        cube_proofs=tuple(cube_proofs),
        kissat_binary_sha256="a" * 64,
        march_binary_sha256="b" * 64,
    )
    art_path = work / "sat_cnc_artifact.json"
    spec_path = work / "solver_input_payload.json"
    art_path.write_text(art.model_dump_json(indent=2) + "\n", encoding="utf-8")
    spec_path.write_text(spec.model_dump_json() + "\n", encoding="utf-8")

    ok, detail = verify_sat_cnc_artifact(art, spec, work)
    assert ok, detail
    ok_d, msg_d = verify_sat_cnc_receipt_on_disk(
        str(art_path), str(spec_path), timeout_seconds=10.0, max_memory_mb=512
    )
    assert ok_d, msg_d

    # Forged incomplete cube cover rejected
    forged_dir = tmp_path / "forged_incomplete_cover"
    shutil.copytree(work, forged_dir)
    (forged_dir / "cubes.icnf").write_text("a 1 0\n", encoding="utf-8")
    (forged_dir / "cover.cnf").write_text(
        build_cover_cnf(spec, ((1,),), "tautology_dual_drat"), encoding="utf-8"
    )
    forged_art = art.model_copy(
        update={
            "cubes_sha256": compute_sha256(forged_dir / "cubes.icnf"),
            "cube_count": 1,
            "cover_cnf_sha256": compute_sha256(forged_dir / "cover.cnf"),
            "cube_proofs": (art.cube_proofs[0],),
        }
    )
    ok_fd, msg_fd = verify_sat_cnc_artifact(forged_art, spec, forged_dir)
    assert not ok_fd and "cover" in msg_fd.lower()

    # Negative guards
    assert not verify_sat_cnc_artifact(
        art, spec.model_copy(update={"encoding_bridge_note": "other"}), work
    )[0]
    bad_sym = spec.model_copy(update={"symmetry_clauses": ((1, 2),)})
    assert not verify_sat_cnc_artifact(art.model_copy(update={"spec": bad_sym}), bad_sym, work)[0]
    assert not verify_sat_cnc_artifact(
        art.model_copy(update={"combined_cnf_sha256": "0" * 64}), spec, work
    )[0]
    assert not verify_sat_cnc_artifact(art, spec, work, which_fn=lambda _n: None)[0]
    assert not verify_sat_cnc_artifact(art.model_copy(update={"cover_mode": None}), spec, work)[0]
    assert not verify_sat_cnc_artifact(art.model_copy(update={"cube_proofs": ()}), spec, work)[0]
