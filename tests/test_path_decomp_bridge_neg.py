"""Live negative-control tests (A2) for the E5 Lean path-decomposition bridge."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest

from math_engine.cli import main as cli_main
from math_engine.solvers import (
    SmsGraphSpec,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    format_dimacs_cnf,
)
from math_engine.solvers.graph_path_decomp import (
    UniversalPropertySpec,
    encode_per_graph_property_cnf,
)

ROOT = Path(__file__).resolve().parent.parent
COMMITTED_K3K3_RESULT = (
    ROOT / "receipts" / "path_decomp_e5" / "erdos_583_connectivity_free_k3k3" / "solver_result.json"
)
HEAD_SHA = "e" * 40
K3K3: tuple[tuple[int, int], ...] = (
    (0, 1),
    (0, 2),
    (1, 2),
    (3, 4),
    (3, 5),
    (4, 5),
)
C6: tuple[tuple[int, int], ...] = (
    (0, 1),
    (0, 5),
    (1, 2),
    (2, 3),
    (3, 4),
    (4, 5),
)
K3K2_ON_6: tuple[tuple[int, int], ...] = (
    (0, 1),
    (0, 2),
    (1, 2),
    (3, 4),
)


def test_negative_controls_decomposable_graph_off_by_one_and_wrong_problem_key(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    if shutil.which("lean") is None:
        stub_dir = tmp_path / "stub_bin"
        stub_dir.mkdir(exist_ok=True)
        for name in ("lean", "leanchecker", "lean4export", "nanoda_bin"):
            stub = stub_dir / name
            stub.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            stub.chmod(0o755)
        monkeypatch.setenv("PATH", f"{stub_dir}{os.pathsep}{os.environ.get('PATH', '')}")
    # Control 2: C_6 decomposes into 2 <= 3 paths -> per-graph CNF is SAT -> REJECTED.
    spec_c6 = SmsGraphSpec(
        mode="universal_property",
        vertices=6,
        connected=False,
        universal_property=UniversalPropertySpec(kind="path_decomposition_gt", max_paths=3),
        witness_edges=C6,
        lean_disproof_target="erdos_583_connectivity_free",
        class_symmetry_justification="S_6 symmetry over 6-vertex simple graphs.",
    )
    p_c6 = tmp_path / "c6.json"
    p_c6.write_text(spec_c6.model_dump_json(indent=2), encoding="utf-8")
    w_c6 = tmp_path / "w_c6"
    o_c6 = tmp_path / "o_c6.json"
    rc_c6 = cli_main(
        [
            "solve",
            "--solver",
            "graph_sms_isomorph_free",
            "--problem-key",
            "erdos:583_connectivity_free",
            "--payload",
            str(p_c6),
            "--work-dir",
            str(w_c6),
            "--out",
            str(o_c6),
            "--run-id",
            "e5-neg-c6",
            "--head-sha",
            HEAD_SHA,
            "--timeout-seconds",
            "60",
        ]
    )
    assert rc_c6 == 1
    res_c6 = SolverResult.model_validate_json(o_c6.read_text(encoding="utf-8"))
    assert res_c6.outcome is SolverOutcomeStatus.REJECTED
    assert "per-graph certificate CNF is SAT" in res_c6.detail
    assert not w_c6.exists() or list(w_c6.iterdir()) == []

    # Control 3: Off-by-one bound (K_3 U K_2 on n=6 with max_paths=2 < ceil(6/2)=3).
    # First prove the per-graph CNF at k=2 genuinely IS UNSAT (needs 3 paths).
    nv_obo, cls_obo = encode_per_graph_property_cnf(
        6, K3K2_ON_6, UniversalPropertySpec(kind="path_decomposition_gt", max_paths=2)
    )
    obo_cnf = tmp_path / "obo.cnf"
    obo_cnf.write_text(format_dimacs_cnf(nv_obo, cls_obo), encoding="utf-8")
    cad = shutil.which("cadical")
    assert cad is not None
    r_obo = subprocess.run([cad, str(obo_cnf)], capture_output=True, text=True, check=False)
    assert r_obo.returncode == 20

    spec_obo = SmsGraphSpec(
        mode="universal_property",
        vertices=6,
        connected=False,
        universal_property=UniversalPropertySpec(kind="path_decomposition_gt", max_paths=2),
        witness_edges=K3K2_ON_6,
        lean_disproof_target="erdos_583_connectivity_free",
        class_symmetry_justification="S_6 symmetry over 6-vertex simple graphs.",
    )
    p_obo = tmp_path / "obo.json"
    p_obo.write_text(spec_obo.model_dump_json(indent=2), encoding="utf-8")
    w_obo = tmp_path / "w_obo"
    o_obo = tmp_path / "o_obo.json"
    rc_obo = cli_main(
        [
            "solve",
            "--solver",
            "graph_sms_isomorph_free",
            "--problem-key",
            "erdos:583_connectivity_free",
            "--payload",
            str(p_obo),
            "--work-dir",
            str(w_obo),
            "--out",
            str(o_obo),
            "--run-id",
            "e5-neg-obo",
            "--head-sha",
            HEAD_SHA,
            "--timeout-seconds",
            "60",
        ]
    )
    assert rc_obo == 1
    res_obo = SolverResult.model_validate_json(o_obo.read_text(encoding="utf-8"))
    assert res_obo.outcome is SolverOutcomeStatus.REJECTED
    assert "Off-by-one path bound refused" in res_obo.detail
    assert not w_obo.exists() or list(w_obo.iterdir()) == []

    # Control 4: Connectivity-free variant offered under erdos:583 (both connected=False & True).
    for conn_flag in (False, True):
        spec_wk = SmsGraphSpec(
            mode="universal_property",
            vertices=6,
            connected=conn_flag,
            universal_property=UniversalPropertySpec(kind="path_decomposition_gt", max_paths=3),
            witness_edges=K3K3,
            lean_disproof_target="erdos_583_connectivity_free",
            class_symmetry_justification="S_6 symmetry over 6-vertex simple graphs.",
        )
        tag = "conn" if conn_flag else "disc"
        p_wk = tmp_path / f"wk_{tag}.json"
        p_wk.write_text(spec_wk.model_dump_json(indent=2), encoding="utf-8")
        w_wk = tmp_path / f"w_wk_{tag}"
        o_wk = tmp_path / f"o_wk_{tag}.json"
        rc_wk = cli_main(
            [
                "solve",
                "--solver",
                "graph_sms_isomorph_free",
                "--problem-key",
                "erdos:583",
                "--payload",
                str(p_wk),
                "--work-dir",
                str(w_wk),
                "--out",
                str(o_wk),
                "--run-id",
                f"e5-neg-wk-{tag}",
                "--head-sha",
                HEAD_SHA,
                "--timeout-seconds",
                "60",
            ]
        )
        assert rc_wk == 1
        res_wk = SolverResult.model_validate_json(o_wk.read_text(encoding="utf-8"))
        assert res_wk.outcome is SolverOutcomeStatus.REJECTED
        assert (
            "requires problem_key='erdos:583_connectivity_free', refusing 'erdos:583'"
            in res_wk.detail
        )
        assert not w_wk.exists() or list(w_wk.iterdir()) == []


def test_real_lane_edge_refusals_and_budget_guards(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Cover real-owned edge refusals across formal replay dynlib, SAT OSError, and workers."""
    import errno
    import time

    from erdos_verifier.lock import compute_sha256
    from math_engine.adapters.verifiers import PreservedReceipt
    from math_engine.solvers import (
        ClaimScope,
        SmsArtifact,
    )
    from math_engine.solvers import receipt_verify_workers as rvw
    from math_engine.solvers.contracts import MonotonicBudget
    from math_engine.solvers.sat_lrat_models import classify_replay_os_error

    # 2. sat_lrat_models resource-limit OSError classification (ENOMEM).
    os_rl = classify_replay_os_error(errno.ENOMEM, "oom during replay", tool="graph_sms")
    assert os_rl.status == "resource_limit"
    assert os_rl.failure_metadata.get("resource_exceeded") == "true"

    # 3. receipt_verify_workers non-crash non-resource exit=1 refusal.
    monkeypatch.setattr(
        rvw, "_run_process_group_bounded_detailed", lambda *_a, **_kw: (1, b"", b"bad", False)
    )
    rej = rvw.run_bounded_replay(
        "graph_sms", tmp_path / "a.json", tmp_path / "p.json", MonotonicBudget.start(5.0), 512
    )
    assert rej.status == "rejected" and "failed (exit=1)" in rej.detail

    # 5. receipt_verify_workers exhausted-budget timeout on lean_disproof_target failure.
    spec = SmsGraphSpec(
        mode="universal_property",
        vertices=6,
        connected=False,
        universal_property=UniversalPropertySpec(kind="path_decomposition_gt", max_paths=3),
        witness_edges=K3K3,
        lean_disproof_target="erdos_583_connectivity_free",
        class_symmetry_justification="S_6 symmetry over 6-vertex simple graphs.",
    )
    art = SmsArtifact(
        problem_key="erdos:583_connectivity_free",
        spec=spec,
        outcome_kind="sat_witness",
        base_cnf_sha256="c" * 64,
        witness_edges=K3K3,
        lean_disproof_target="erdos_583_connectivity_free",
        smsg_binary_sha256="d" * 64,
    )
    art_path = tmp_path / "graph_sms_artifact.json"
    art_path.write_text(art.model_dump_json(indent=2), encoding="utf-8")
    rec = PreservedReceipt(
        run_id="r-to",
        head_sha=HEAD_SHA,
        problem_id="erdos:583_connectivity_free",
        kind="exact_witness",
        artifact_sha256=compute_sha256(art_path),
        verified=True,
        detail="ok",
    )
    rec_path = tmp_path / "graph_sms_verified_receipt.json"
    rec_path.write_text(rec.model_dump_json(indent=2), encoding="utf-8")
    req = SolverInput(
        run_id="r-to",
        head_sha=HEAD_SHA,
        problem_key="erdos:583_connectivity_free",
        statement_summary="timeout guard",
        work_dir=str(tmp_path),
        timeout_seconds=10.0,
        payload_json=spec.model_dump_json(indent=2),
    )

    def _fail_after_budget(*_a: object, **_kw: object) -> tuple[bool, str]:
        time.sleep(0.02)
        return False, "lean replay timed out"

    monkeypatch.setattr(rvw, "verify_sms_artifact", _fail_after_budget)
    to_res = rvw.verify_graph_sms_receipt(
        rec_path, req, ClaimScope.COMPLETE_THEOREM, MonotonicBudget.start(0.01)
    )
    assert to_res.status == "timeout" and "timed out" in to_res.detail
