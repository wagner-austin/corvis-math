"""Independent zero-trust artifact & disk receipt verifier for the SMS solver plugin.

Replays every SMS witness (`decode_graph6_python`, degree/edge bounds, `nauty-planarg`),
every DRAT-certified UNSAT (`verify_sms_sym_clauses_json` + `drat-trim` on `augmented.cnf`),
and every small-n exact `nauty-geng` (+ `nauty-planarg`) ground-truth cross-check.
"""

from __future__ import annotations

import hashlib
import os
import shlex
import shutil
import time
from collections.abc import Callable
from pathlib import Path
from typing import Literal

from math_engine.solvers.contracts import run_process_group_bounded
from math_engine.solvers.graph_nauty_verify import (
    GraphNautyRawOutput,
    GraphNautySpec,
    build_nauty_geng_args,
    decode_graph6_python,
    verify_graph6_planar,
    verify_graph_witness_against_spec,
)
from math_engine.solvers.graph_predicates import _is_connected
from math_engine.solvers.graph_sms_encoding import (
    SmsArtifact,
    SmsGraphSpec,
    SmsOracleCheckResult,
    encode_sms_spec_to_cnf,
    is_pure_cnf_certifiable,
    verify_sms_sym_clauses_json,
)
from math_engine.solvers.graph_sms_lean_bridge import (
    verify_path_decomp_lean_disproof_on_disk,
)
from math_engine.solvers.graph_sms_qbf import (
    check_sms_regular_sha as _check_regular_sha,
)
from math_engine.solvers.graph_sms_qbf import (
    verify_qcir_file_binding,
    verify_universal_property_witness,
)
from math_engine.solvers.sat_cnc_verify import verify_drat_proof_bounded
from math_engine.solvers.sat_drat import format_dimacs_cnf

WhichFn = Callable[[str], str | None]


def _to_graph_nauty_spec(spec: SmsGraphSpec) -> GraphNautySpec:
    if spec.mode == "universal_property":
        assert spec.universal_property is not None
        return GraphNautySpec(
            mode="path_decomposition_gt",
            vertices=spec.vertices,
            min_edges=spec.min_edges,
            max_edges=spec.max_edges,
            connected=spec.connected,
            planar=spec.planar,
            max_paths=spec.universal_property.max_paths,
            max_graphs=0,
            class_coverage_justification=spec.class_symmetry_justification,
        )
    return GraphNautySpec(
        mode=spec.mode,
        vertices=spec.vertices,
        min_edges=spec.min_edges,
        max_edges=spec.max_edges,
        connected=spec.connected,
        planar=spec.planar,
        clique_size=spec.clique_size,
        indep_size=spec.indep_size,
        forbidden_subgraph=spec.forbidden_subgraph,
        target_min_edges=spec.target_min_edges,
        min_girth=spec.min_girth,
        min_chromatic=spec.min_chromatic,
        max_graphs=0,
        class_coverage_justification=spec.class_symmetry_justification,
    )


def _check_degree_bounds(adj: list[set[int]], spec: SmsGraphSpec) -> tuple[bool, str]:
    for v, nbrs in enumerate(adj):
        deg = len(nbrs)
        if spec.min_degree is not None and deg < spec.min_degree:
            return False, f"Vertex {v} degree={deg} < min_degree={spec.min_degree}"
        if spec.max_degree is not None and deg > spec.max_degree:
            return False, f"Vertex {v} degree={deg} > max_degree={spec.max_degree}"
    return True, "ok"


def verify_sms_graph_witness(
    witness_g6: str,
    expected_edges: tuple[tuple[int, int], ...],
    spec: SmsGraphSpec,
    *,
    which_fn: WhichFn = shutil.which,
    timeout_seconds: float = 15.0,
    max_memory_mb: int = 1024,
) -> tuple[bool, str]:
    """Independently verify a graph6 witness against every constraint of `SmsGraphSpec`."""
    try:
        n, adj, edges = decode_graph6_python(witness_g6)
    except ValueError as exc:
        return False, f"Invalid witness_graph6: {exc}"
    if n != spec.vertices:
        return False, f"Witness vertex count {n} != spec.vertices={spec.vertices}"
    if edges != expected_edges:
        return False, "Decoded graph6 edges do not match artifact witness_edges"
    ok_deg, msg_deg = _check_degree_bounds(adj, spec)
    if not ok_deg:
        return False, msg_deg
    if spec.mode == "universal_property":
        if len(edges) < spec.min_edges:
            return False, f"Edge count {len(edges)} < spec.min_edges={spec.min_edges}"
        if spec.max_edges is not None and len(edges) > spec.max_edges:
            return False, f"Edge count {len(edges)} > spec.max_edges={spec.max_edges}"
        if spec.connected and not _is_connected(n, adj):
            return False, "Witness graph is not connected"
        if spec.planar:
            if len(edges) > 3 * n - 6:
                return False, f"Non-planar witness: {len(edges)} edges exceeds Euler bound 3n-6"
            return verify_graph6_planar(
                witness_g6,
                which_fn=which_fn,
                timeout_seconds=timeout_seconds,
                max_memory_mb=max_memory_mb,
            )
        return True, f"Verified graph class constraints on n={n}"
    raw = GraphNautyRawOutput(
        mode=spec.mode,
        checked_graphs=1,
        found=True,
        witness_graph6=witness_g6,
        n=n,
        edges=len(edges),
        adjacency_edges=edges,
    )
    return verify_graph_witness_against_spec(
        raw,
        _to_graph_nauty_spec(spec),
        which_fn=which_fn,
        timeout_seconds=timeout_seconds,
        max_memory_mb=max_memory_mb,
    )


def run_sms_nauty_oracle(
    spec: SmsGraphSpec,
    *,
    which_fn: WhichFn = shutil.which,
    timeout_seconds: float = 15.0,
    max_memory_mb: int = 1024,
) -> tuple[SmsOracleCheckResult | None, str]:
    """Independently exhaustively check small-n (`<= 8`) `SmsGraphSpec` via `nauty-geng`."""
    if spec.vertices > 8:
        return None, "Small-n exact nauty oracle is restricted to vertices <= 8"
    if timeout_seconds <= 0.0:
        return None, "Verification budget exhausted before nauty oracle cross-check"
    geng_bin = which_fn("nauty-geng")
    planarg_bin = which_fn("nauty-planarg") if spec.planar else None
    if geng_bin is None or (spec.planar and planarg_bin is None):
        return None, "Required nauty binaries missing for small-n exact oracle cross-check"

    g_spec = _to_graph_nauty_spec(spec)
    geng_args = build_nauty_geng_args(g_spec)
    geng_cmd = " ".join(shlex.quote(x) for x in (geng_bin, *geng_args))
    if spec.planar:
        assert planarg_bin is not None
        cmd: list[str] = [
            "bash",
            "-o",
            "pipefail",
            "-c",
            f"{geng_cmd} | {shlex.quote(planarg_bin)} -q",
        ]
        tool_name: Literal["nauty-geng", "nauty-geng+nauty-planarg"] = "nauty-geng+nauty-planarg"
    else:
        cmd = [geng_bin, *geng_args]
        tool_name = "nauty-geng"

    deadline = time.monotonic() + timeout_seconds
    rc, out_b, err_b = run_process_group_bounded(
        cmd, timeout_seconds=timeout_seconds, max_memory_mb=max_memory_mb
    )
    if rc == 124:
        return None, "Small-n nauty oracle enumeration exceeded verification budget"
    if rc != 0:
        err_s = err_b.decode("utf-8", errors="replace").strip()[:120]
        return None, f"Small-n nauty oracle failed (rc={rc}): {err_s}"

    checked = 0
    found_g6: str | None = None
    g_spec_no_replan = g_spec.model_copy(update={"planar": False})
    for line in out_b.decode("utf-8", errors="replace").splitlines():
        g6 = line.strip()
        if not g6:
            continue
        if time.monotonic() >= deadline:
            return None, "Small-n nauty oracle predicate sweep exceeded verification budget"
        checked += 1
        if found_g6 is not None:
            continue
        n, adj, edges = decode_graph6_python(g6)
        ok_deg, _ = _check_degree_bounds(adj, spec)
        if not ok_deg:
            continue
        raw = GraphNautyRawOutput(
            mode=g_spec.mode,
            checked_graphs=checked,
            found=True,
            witness_graph6=g6,
            n=n,
            edges=len(edges),
            adjacency_edges=edges,
        )
        ok_p, _ = verify_graph_witness_against_spec(
            raw,
            g_spec_no_replan,
            which_fn=which_fn,
            timeout_seconds=max(0.01, deadline - time.monotonic()),
            max_memory_mb=max_memory_mb,
        )
        if ok_p:
            found_g6 = g6

    return (
        SmsOracleCheckResult(
            oracle_tool=tool_name,
            checked_isomorph_classes=checked,
            oracle_found_witness=found_g6 is not None,
            oracle_sample_graph6=found_g6,
        ),
        "ok",
    )


def _verify_oracle_agreement(
    artifact: SmsArtifact,
    spec: SmsGraphSpec,
    *,
    expect_found: bool,
    which_fn: WhichFn,
    timeout_seconds: float,
    max_memory_mb: int,
) -> tuple[bool, SmsOracleCheckResult | None, str]:
    if artifact.oracle_check is None:
        return False, None, "Spec requires oracle_cross_check but artifact.oracle_check is missing"
    oracle_res, oracle_msg = run_sms_nauty_oracle(
        spec,
        which_fn=which_fn,
        timeout_seconds=timeout_seconds,
        max_memory_mb=max_memory_mb,
    )
    if oracle_res is None:
        return False, None, oracle_msg
    if oracle_res.oracle_found_witness != expect_found:
        if oracle_res.oracle_found_witness:
            return (
                False,
                oracle_res,
                f"Lying SMS non-existence claim: independent nauty oracle found counterexample "
                f"{oracle_res.oracle_sample_graph6!r}",
            )
        return False, oracle_res, "SMS SAT witness disagrees with independent small-n nauty oracle"
    if oracle_res.checked_isomorph_classes != artifact.oracle_check.checked_isomorph_classes:
        return (
            False,
            oracle_res,
            f"SMS oracle class count mismatch: replayed={oracle_res.checked_isomorph_classes} "
            f"claimed={artifact.oracle_check.checked_isomorph_classes}",
        )
    return True, oracle_res, "ok"


def _verify_unsat_drat(
    artifact: SmsArtifact,
    spec: SmsGraphSpec,
    num_vars: int,
    base_clauses: tuple[tuple[int, ...], ...],
    artifact_dir: Path,
    *,
    which_fn: WhichFn,
    deadline: float,
    max_memory_mb: int,
) -> tuple[bool, str]:
    if not is_pure_cnf_certifiable(spec):
        return (
            False,
            "Refused unsat_sms_drat for spec with non-CNF propagators "
            "(connected/planar/chromatic_girth cannot be certified by base.cnf DRAT alone)",
        )
    if (
        artifact.sym_clauses_sha256 is None
        or artifact.augmented_cnf_sha256 is None
        or artifact.drat_proof_sha256 is None
    ):
        return False, "unsat_sms_drat artifact missing required sym_clauses/augmented/DRAT hashes"
    sym_path = artifact_dir / "sym_clauses.json"
    ok_s, msg_s = _check_regular_sha(sym_path, artifact.sym_clauses_sha256, "SMS sym_clauses")
    if not ok_s:
        return False, msg_s
    ok_sc, sym_dimacs, sc_msg = verify_sms_sym_clauses_json(
        sym_path.read_text(encoding="utf-8"), spec.vertices
    )
    if not ok_sc:
        return False, sc_msg
    if len(sym_dimacs) != artifact.sym_clause_count:
        return (
            False,
            f"SMS sym_clause_count mismatch: parsed={len(sym_dimacs)} "
            f"claimed={artifact.sym_clause_count}",
        )
    aug_cnf = format_dimacs_cnf(num_vars, base_clauses + sym_dimacs)
    expected_aug_sha = hashlib.sha256(aug_cnf.encode("utf-8")).hexdigest()
    if artifact.augmented_cnf_sha256 != expected_aug_sha:
        return False, "augmented_cnf_sha256 does not match base.cnf + verified sym_clauses"
    aug_path = artifact_dir / "augmented.cnf"
    ok_a, msg_a = _check_regular_sha(aug_path, expected_aug_sha, "SMS augmented CNF")
    if not ok_a:
        return False, msg_a
    drat_path = artifact_dir / "unsat.drat"
    ok_d, msg_d = _check_regular_sha(drat_path, artifact.drat_proof_sha256, "SMS DRAT proof")
    if not ok_d:
        return False, msg_d
    drat_bin = which_fn("drat-trim")
    if drat_bin is None:
        return False, "drat-trim binary unavailable for independent SMS UNSAT replay"
    ok_v, _to_v, msg_v = verify_drat_proof_bounded(
        aug_path,
        drat_path,
        drat_trim_bin=drat_bin,
        timeout_seconds=deadline - time.monotonic(),
        max_memory_mb=max_memory_mb,
    )
    if not ok_v:
        return False, msg_v
    if spec.oracle_cross_check:
        ok_o, _or, msg_o = _verify_oracle_agreement(
            artifact,
            spec,
            expect_found=False,
            which_fn=which_fn,
            timeout_seconds=deadline - time.monotonic(),
            max_memory_mb=max_memory_mb,
        )
        if not ok_o:
            return False, msg_o
    return (
        True,
        f"Independently verified {len(sym_dimacs)} SMS lex-minimality clauses + "
        f"drat-trim ('s VERIFIED') on n={spec.vertices}",
    )


def verify_sms_artifact(
    artifact: SmsArtifact,
    spec: SmsGraphSpec,
    artifact_dir: Path,
    *,
    which_fn: WhichFn = shutil.which,
    timeout_seconds: float = 30.0,
    max_memory_mb: int = 1024,
    repo_root: Path | None = None,
    replay_lean: bool = True,
) -> tuple[bool, str]:
    """Independently verify a sealed `SmsArtifact` (SAT witness, DRAT UNSAT, or oracle UNSAT)."""
    if artifact.spec != spec:
        return False, "SmsArtifact.spec does not match requested SmsGraphSpec"
    deadline = time.monotonic() + timeout_seconds

    num_vars, base_clauses = encode_sms_spec_to_cnf(spec)
    expected_base_cnf = format_dimacs_cnf(num_vars, base_clauses)
    expected_base_sha = hashlib.sha256(expected_base_cnf.encode("utf-8")).hexdigest()
    if artifact.base_cnf_sha256 != expected_base_sha:
        return False, "SmsArtifact.base_cnf_sha256 does not match deterministic CNF encoding"
    ok_b, msg_b = _check_regular_sha(artifact_dir / "base.cnf", expected_base_sha, "SMS base CNF")
    if not ok_b:
        return False, msg_b
    if spec.mode == "universal_property":
        ok_q, msg_q = verify_qcir_file_binding(spec, num_vars, artifact, artifact_dir)
        if not ok_q:
            return False, msg_q

    if artifact.outcome_kind == "sat_witness":
        if artifact.witness_graph6 is None:
            return False, "SMS sat_witness artifact missing witness_graph6"
        ok_w, msg_w = verify_sms_graph_witness(
            artifact.witness_graph6, artifact.witness_edges, spec,
            which_fn=which_fn, timeout_seconds=deadline - time.monotonic(),
            max_memory_mb=max_memory_mb,
        )
        if not ok_w:
            return False, msg_w
        if spec.mode == "universal_property":
            ok_u, msg_u = verify_universal_property_witness(
                artifact, spec, artifact.witness_edges, artifact_dir,
                which_fn=which_fn, deadline=deadline, max_memory_mb=max_memory_mb,
            )
            if not ok_u:
                return False, msg_u
            msg_w = msg_u
            if spec.lean_disproof_target is not None:
                ok_l, msg_l = verify_path_decomp_lean_disproof_on_disk(
                    artifact, spec, artifact_dir, which_fn=which_fn,
                    timeout_seconds=deadline - time.monotonic(),
                    max_memory_mb=max_memory_mb, repo_root=repo_root,
                    replay_lean=replay_lean,
                )
                if not ok_l:
                    return False, msg_l
                msg_w = msg_l
        if spec.oracle_cross_check:
            ok_o, _or, msg_o = _verify_oracle_agreement(
                artifact, spec, expect_found=True, which_fn=which_fn,
                timeout_seconds=deadline - time.monotonic(), max_memory_mb=max_memory_mb,
            )
            if not ok_o:
                return False, msg_o
        return True, msg_w

    if artifact.outcome_kind == "unsat_sms_drat":
        return _verify_unsat_drat(
            artifact,
            spec,
            num_vars,
            base_clauses,
            artifact_dir,
            which_fn=which_fn,
            deadline=deadline,
            max_memory_mb=max_memory_mb,
        )

    if not spec.oracle_cross_check:
        return False, "unsat_sms_oracle requires spec.oracle_cross_check=True"
    ok_o, oracle_res, msg_o = _verify_oracle_agreement(
        artifact,
        spec,
        expect_found=False,
        which_fn=which_fn,
        timeout_seconds=deadline - time.monotonic(),
        max_memory_mb=max_memory_mb,
    )
    if not ok_o or oracle_res is None:
        return False, msg_o
    return (
        True,
        f"Independently verified SMS non-existence via exact {oracle_res.oracle_tool} oracle "
        f"across {oracle_res.checked_isomorph_classes} non-isomorphic graphs (n={spec.vertices})",
    )


def verify_sms_receipt_on_disk(
    artifact_path_str: str,
    payload_path_str: str,
    *,
    timeout_seconds: float | None = None,
    max_memory_mb: int | None = None,
    which_fn: WhichFn = shutil.which,
) -> tuple[bool, str]:
    """Replay-verify a sealed `SmsArtifact` file against a sealed `SmsGraphSpec` file."""
    art_path = Path(artifact_path_str)
    art = SmsArtifact.model_validate_json(art_path.read_text(encoding="utf-8"))
    spec = SmsGraphSpec.model_validate_json(Path(payload_path_str).read_text(encoding="utf-8"))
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
    return verify_sms_artifact(
        art,
        spec,
        art_path.parent,
        which_fn=which_fn,
        timeout_seconds=eff_timeout,
        max_memory_mb=eff_mem,
    )
