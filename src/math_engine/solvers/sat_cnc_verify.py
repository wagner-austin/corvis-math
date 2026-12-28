"""Independent zero-trust verifier & schemas for Kissat + march_cu Cube-and-Conquer.

Never trusts `march_cu` or `kissat` claims:
- Recomputes `problem.cnf` from `SatCncSpec` and checks symmetry equisatisfiability.
- Independently parses `cubes.icnf` (`a <lits> 0`) and rejects empty/malformed cubes.
- For `sat_witness`, independently verifies the assignment satisfies every clause of
  `base_clauses + symmetry_clauses` (unassigned variables satisfy neither polarity).
- For `unsat_cnc`, independently reconstructs `cover.cnf` (dual tautology `^_i (~C_i)` or
  residual `F ^ (^_i ~C_i)`), runs `drat-trim` on `cover.drat` to certify exhaustive cube
  coverage (rejecting forged incomplete covers), and runs `drat-trim` on every conditional
  `F ^ C_i` proof `cube_i.drat` under bounded wall-time and memory budgets.
"""

from __future__ import annotations

import hashlib
import os
import shutil
import tempfile
import time
from collections.abc import Callable
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, Field, model_validator

from erdos_verifier.lock import compute_sha256
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.solvers.contracts import run_process_group_bounded
from math_engine.solvers.sat_drat import (
    format_dimacs_cnf,
    verify_symmetry_clauses_equisatisfiable,
)

CubeCoverMode = Literal["tautology_dual_drat", "residual_cnf_drat"]
WhichFn = Callable[[str], str | None]


class SatCncSpec(BaseModel):
    """Typed Cube-and-Conquer CNF specification for `march_cu` + `kissat` + `drat-trim`."""

    model_config = STRICT_CONFIG

    num_vars: int = Field(ge=1)
    base_clauses: tuple[tuple[int, ...], ...] = Field(min_length=1)
    symmetry_clauses: tuple[tuple[int, ...], ...] = ()
    symmetry_justification: str = Field(min_length=1)
    encoding_bridge_note: str = Field(min_length=1)
    cube_depth: int | None = Field(default=None, ge=1, le=20)
    cube_free_vars: int | None = Field(default=None, ge=1)
    max_cubes: int = Field(default=128, ge=1, le=4096)
    require_tautology_cover: bool = False

    @model_validator(mode="after")
    def _validate_literals(self) -> SatCncSpec:
        for group_name, clauses in (
            ("base_clauses", self.base_clauses),
            ("symmetry_clauses", self.symmetry_clauses),
        ):
            for idx, clause in enumerate(clauses):
                for lit in clause:
                    if lit == 0 or abs(lit) > self.num_vars:
                        raise ValueError(
                            f"{group_name}[{idx}] contains out-of-range literal {lit} "
                            f"(num_vars={self.num_vars})"
                        )
        return self


class SatCncCubeProof(BaseModel):
    """Sealed conditional DRAT proof reference for a single cube `C_i`."""

    model_config = STRICT_CONFIG

    cube_index: int = Field(ge=0)
    literals: tuple[int, ...]
    proof_filename: str = Field(pattern=r"^cube_\d+\.drat$")
    proof_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")


class SatCncArtifact(BaseModel):
    """Immutable Cube-and-Conquer artifact binding CNF, cube cover, and conditional proofs."""

    model_config = STRICT_CONFIG

    problem_key: str = Field(min_length=1)
    spec: SatCncSpec
    outcome_kind: Literal["sat_witness", "unsat_cnc"]
    combined_cnf_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    cubes_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    cube_count: int = Field(ge=1)
    sat_cube_index: int | None = Field(default=None, ge=0)
    sat_assignment: dict[int, bool] | None = None
    cover_mode: CubeCoverMode | None = None
    cover_cnf_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    cover_proof_filename: str | None = Field(default=None, pattern=r"^cover\.drat$")
    cover_proof_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    cube_proofs: tuple[SatCncCubeProof, ...] = ()
    kissat_binary_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    march_binary_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")


def parse_icnf_cubes(raw_text: str, num_vars: int) -> tuple[tuple[int, ...], ...]:
    """Strictly parse `march_cu` iCNF cube lines (`a <lit1> ... 0`) into literal tuples."""
    cubes: list[tuple[int, ...]] = []
    for line_no, raw_line in enumerate(raw_text.splitlines(), start=1):
        line = raw_line.strip()
        if not line or line.startswith("c"):
            continue
        tokens = line.split()
        if tokens[0] != "a":
            raise ValueError(f"Unsupported iCNF line {line_no}: expected 'a ... 0'")
        if len(tokens) < 2 or tokens[-1] != "0":
            raise ValueError(f"Malformed iCNF cube line {line_no}: missing terminating '0'")
        lits: list[int] = []
        for tok in tokens[1:-1]:
            try:
                lit = int(tok)
            except ValueError as exc:
                raise ValueError(f"Non-integer literal {tok!r} on iCNF line {line_no}") from exc
            if lit == 0 or abs(lit) > num_vars:
                raise ValueError(
                    f"Out-of-range cube literal {lit} on iCNF line {line_no} (num_vars={num_vars})"
                )
            lits.append(lit)
        cubes.append(tuple(lits))
    if not cubes:
        raise ValueError("Empty iCNF cube file: zero cubes parsed")
    return tuple(cubes)


def parse_sat_model_output(stdout: str, num_vars: int) -> dict[int, bool] | None:
    """Parse standard DIMACS/Kissat `v <lit> ... 0` model lines into `{var: bool}`."""
    assignment: dict[int, bool] = {}
    saw_v_line = False
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if not line.startswith("v ") and line != "v":
            continue
        saw_v_line = True
        for tok in line.split()[1:]:
            try:
                lit = int(tok)
            except ValueError:
                return None
            if lit == 0:
                break
            var = abs(lit)
            if var > num_vars:
                return None
            assignment[var] = lit > 0
    if not saw_v_line or not assignment:
        return None
    return assignment


def verify_sat_assignment(spec: SatCncSpec, assignment: dict[int, bool]) -> tuple[bool, str]:
    """Independently check that `assignment` satisfies every clause of `base + symmetry`."""
    all_clauses = spec.base_clauses + spec.symmetry_clauses
    for idx, clause in enumerate(all_clauses, start=1):
        if not any(
            (lit > 0 and assignment.get(abs(lit), False))
            or (lit < 0 and not assignment.get(abs(lit), True))
            for lit in clause
        ):
            return False, f"SAT witness assignment violates clause {idx}"
    return True, f"Verified SAT assignment across all {len(all_clauses)} requested clauses"


def build_cover_cnf(
    spec: SatCncSpec,
    cubes: tuple[tuple[int, ...], ...],
    mode: CubeCoverMode,
) -> str:
    """Construct the deterministic CNF certifying exhaustive coverage of `cubes`."""
    dual_clauses: list[tuple[int, ...]] = []
    for cube in cubes:
        if not cube:
            # Empty cube `a 0` covers the full assignment space; emit `(1,) ^ (-1,)` so
            # `drat-trim` verifies with strict exit code 0 (avoiding `trivial UNSAT` rc=1).
            dual_clauses.extend(((1,), (-1,)))
        else:
            dual_clauses.append(tuple(-lit for lit in cube))
    dual_tuple = tuple(dual_clauses)
    if mode == "tautology_dual_drat":
        return format_dimacs_cnf(spec.num_vars, dual_tuple)
    return format_dimacs_cnf(
        spec.num_vars, spec.base_clauses + spec.symmetry_clauses + dual_tuple
    )


def verify_drat_proof_bounded(
    cnf_path: Path,
    proof_path: Path,
    *,
    drat_trim_bin: str,
    timeout_seconds: float,
    max_memory_mb: int,
) -> tuple[bool, bool, str]:
    """Run independent `drat-trim` verification under bounded wall-time and memory."""
    if timeout_seconds <= 0.0:
        return False, True, "Verification budget exhausted before drat-trim check"
    rc, out_b, err_b = run_process_group_bounded(
        [drat_trim_bin, str(cnf_path), str(proof_path)],
        timeout_seconds=timeout_seconds,
        max_memory_mb=max_memory_mb,
    )
    if rc == 124:
        return False, True, "Independent drat-trim check exceeded verification budget"
    out_txt = out_b.decode("utf-8", errors="replace")
    if rc != 0 or "s VERIFIED" not in out_txt:
        err_s = err_b.decode("utf-8", errors="replace").strip()[:120]
        return False, False, f"drat-trim rejected proof {proof_path.name!r} (rc={rc}): {err_s}"
    return True, False, f"drat-trim s VERIFIED ({proof_path.name})"


def _check_regular_file_sha(path: Path, expected_sha: str, label: str) -> tuple[bool, str]:
    if path.is_symlink() or not path.is_file():
        return False, f"{label} missing or symlink: {path.name!r}"
    actual = compute_sha256(path)
    if actual != expected_sha:
        return False, f"{label} SHA-256 mismatch: expected {expected_sha[:16]} got {actual[:16]}"
    return True, "ok"


def _verify_unsat_cnc_proofs(
    artifact: SatCncArtifact,
    spec: SatCncSpec,
    cubes: tuple[tuple[int, ...], ...],
    artifact_dir: Path,
    *,
    drat_trim_bin: str,
    timeout_seconds: float,
    max_memory_mb: int,
) -> tuple[bool, str]:
    if (
        artifact.cover_mode is None
        or artifact.cover_cnf_sha256 is None
        or artifact.cover_proof_filename is None
        or artifact.cover_proof_sha256 is None
    ):
        return False, "UNSAT CnC artifact missing required cube-cover proof fields"
    if spec.require_tautology_cover and artifact.cover_mode != "tautology_dual_drat":
        return False, "Spec requires tautology_dual_drat cover, got residual_cnf_drat"

    expected_cover_cnf = build_cover_cnf(spec, cubes, artifact.cover_mode)
    expected_cover_sha = hashlib.sha256(expected_cover_cnf.encode("utf-8")).hexdigest()
    if artifact.cover_cnf_sha256 != expected_cover_sha:
        return False, "Sealed cover_cnf_sha256 does not match reconstructed cube cover CNF"

    cover_cnf_path = artifact_dir / "cover.cnf"
    ok_cc, msg_cc = _check_regular_file_sha(cover_cnf_path, expected_cover_sha, "Cube cover CNF")
    if not ok_cc:
        return False, msg_cc

    cover_proof_path = artifact_dir / artifact.cover_proof_filename
    ok_cp, msg_cp = _check_regular_file_sha(
        cover_proof_path, artifact.cover_proof_sha256, "Cube cover DRAT"
    )
    if not ok_cp:
        return False, msg_cp

    deadline = time.monotonic() + timeout_seconds
    ok_cov, _to_cov, msg_cov = verify_drat_proof_bounded(
        cover_cnf_path,
        cover_proof_path,
        drat_trim_bin=drat_trim_bin,
        timeout_seconds=deadline - time.monotonic(),
        max_memory_mb=max_memory_mb,
    )
    if not ok_cov:
        return False, f"Cube cover verification failed: {msg_cov}"

    if len(artifact.cube_proofs) != len(cubes):
        return (
            False,
            f"Incomplete conditional proofs: got {len(artifact.cube_proofs)}, need {len(cubes)}",
        )

    combined_clauses = spec.base_clauses + spec.symmetry_clauses
    with tempfile.TemporaryDirectory(prefix="cnc-verify-") as tmp_str:
        tmp_dir = Path(tmp_str)
        for idx, (cube_lits, proof_entry) in enumerate(
            zip(cubes, artifact.cube_proofs, strict=True)
        ):
            if (
                proof_entry.cube_index != idx
                or proof_entry.literals != cube_lits
                or proof_entry.proof_filename != f"cube_{idx}.drat"
            ):
                return (
                    False,
                    f"Conditional cube proof mismatch at index {idx} "
                    f"(entry={proof_entry.cube_index}, file={proof_entry.proof_filename!r})",
                )
            proof_path = artifact_dir / proof_entry.proof_filename
            ok_pf, msg_pf = _check_regular_file_sha(
                proof_path, proof_entry.proof_sha256, f"Cube {idx} DRAT"
            )
            if not ok_pf:
                return False, msg_pf
            cond_clauses = combined_clauses + tuple((lit,) for lit in cube_lits)
            cond_cnf = tmp_dir / f"cond_{idx}.cnf"
            cond_cnf.write_text(
                format_dimacs_cnf(spec.num_vars, cond_clauses), encoding="utf-8"
            )
            ok_c, _to_c, msg_c = verify_drat_proof_bounded(
                cond_cnf,
                proof_path,
                drat_trim_bin=drat_trim_bin,
                timeout_seconds=deadline - time.monotonic(),
                max_memory_mb=max_memory_mb,
            )
            if not ok_c:
                return False, f"Conditional proof failed for cube {idx}: {msg_c}"

    return (
        True,
        f"Independently verified exhaustive CnC cover ({artifact.cover_mode}) + "
        f"{len(cubes)} conditional DRAT proofs via drat-trim",
    )


def verify_sat_cnc_artifact(
    artifact: SatCncArtifact,
    spec: SatCncSpec,
    artifact_dir: Path,
    *,
    which_fn: WhichFn = shutil.which,
    timeout_seconds: float = 30.0,
    max_memory_mb: int = 1024,
) -> tuple[bool, str]:
    """Independently verify a sealed `SatCncArtifact` (SAT witness or exhaustive UNSAT CnC)."""
    if artifact.spec != spec:
        return False, "SatCncArtifact.spec does not match requested SatCncSpec"
    sym_ok, sym_msg = verify_symmetry_clauses_equisatisfiable(
        spec.num_vars, spec.base_clauses, spec.symmetry_clauses
    )
    if not sym_ok:
        return False, sym_msg

    combined_cnf = format_dimacs_cnf(spec.num_vars, spec.base_clauses + spec.symmetry_clauses)
    expected_cnf_sha = hashlib.sha256(combined_cnf.encode("utf-8")).hexdigest()
    if artifact.combined_cnf_sha256 != expected_cnf_sha:
        return False, "SatCncArtifact.combined_cnf_sha256 does not match requested CNF"
    ok_cnf, msg_cnf = _check_regular_file_sha(
        artifact_dir / "problem.cnf", expected_cnf_sha, "DIMACS CNF"
    )
    if not ok_cnf:
        return False, msg_cnf

    cubes_path = artifact_dir / "cubes.icnf"
    ok_cubes, msg_cubes = _check_regular_file_sha(
        cubes_path, artifact.cubes_sha256, "iCNF cubes"
    )
    if not ok_cubes:
        return False, msg_cubes
    try:
        cubes = parse_icnf_cubes(cubes_path.read_text(encoding="utf-8"), spec.num_vars)
    except ValueError as exc:
        return False, f"Invalid cubes.icnf: {exc}"
    if len(cubes) != artifact.cube_count:
        return False, f"Cube count mismatch: parsed={len(cubes)} claimed={artifact.cube_count}"

    if artifact.outcome_kind == "sat_witness":
        if (
            artifact.sat_assignment is None
            or artifact.sat_cube_index is None
            or artifact.sat_cube_index >= len(cubes)
        ):
            return False, "SAT CnC artifact missing valid sat_assignment or sat_cube_index"
        return verify_sat_assignment(spec, artifact.sat_assignment)

    drat_bin = which_fn("drat-trim")
    if drat_bin is None:
        return False, "drat-trim binary unavailable for independent CnC verification"
    return _verify_unsat_cnc_proofs(
        artifact,
        spec,
        cubes,
        artifact_dir,
        drat_trim_bin=drat_bin,
        timeout_seconds=timeout_seconds,
        max_memory_mb=max_memory_mb,
    )


def verify_sat_cnc_receipt_on_disk(
    artifact_path_str: str,
    payload_path_str: str,
    *,
    timeout_seconds: float | None = None,
    max_memory_mb: int | None = None,
    which_fn: WhichFn = shutil.which,
) -> tuple[bool, str]:
    """Replay-verify a sealed `SatCncArtifact` file against a sealed `SatCncSpec` file."""
    art_path = Path(artifact_path_str)
    art = SatCncArtifact.model_validate_json(art_path.read_text(encoding="utf-8"))
    spec = SatCncSpec.model_validate_json(Path(payload_path_str).read_text(encoding="utf-8"))
    eff_timeout = (
        timeout_seconds
        if timeout_seconds is not None
        else float(os.environ.get("CORVIS_REPLAY_TIMEOUT_SECONDS", "30.0"))
    )
    eff_mem = (
        max_memory_mb
        if max_memory_mb is not None
        else int(os.environ.get("CORVIS_REPLAY_MAX_MEMORY_MB", "1024"))
    )
    return verify_sat_cnc_artifact(
        art,
        spec,
        art_path.parent,
        which_fn=which_fn,
        timeout_seconds=eff_timeout,
        max_memory_mb=eff_mem,
    )
