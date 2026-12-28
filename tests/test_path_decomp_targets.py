"""Unit and contract tests for E5 path-decomposition target locks, renderer, and Lean bridge."""

from __future__ import annotations

import shutil
import time
from pathlib import Path

import pytest
from pydantic import ValidationError

from erdos_verifier.lock import compute_sha256
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.solvers.contracts import (
    MonotonicBudget,
    SolverInput,
    SolverOutcomeStatus,
)
from math_engine.solvers.graph_nauty_verify import decode_graph6_python
from math_engine.solvers.graph_path_decomp import (
    UniversalPropertySpec,
    encode_per_graph_property_cnf,
)
from math_engine.solvers.graph_sms import GraphSmsSolverPlugin
from math_engine.solvers.graph_sms_encoding import SmsGraphSpec
from math_engine.solvers.graph_sms_lean_bridge import (
    WITNESS_LRAT_FILENAME,
    certify_path_decomp_lean_disproof,
)
from math_engine.solvers.graph_sms_lean_render import (
    emit_block_cnf_equality_lean,
    encode_graph6_python,
    render_path_decomp_disproof_lean,
)
from math_engine.solvers.path_decomp_targets import (
    CONNECTED_HYPOTHESIS_TOKEN,
    PATH_DECOMP_TARGET_LOCKS,
    UPSTREAM_ERDOS_583_STATEMENT_REL,
    default_repo_root,
    derive_disconnected_variant_statement,
    resolve_path_decomp_target_lock,
)
from math_engine.solvers.sat_lrat_parse import LratCompactedAction
from math_engine.telemetry import TraceCollector

ROOT = default_repo_root()
HEAD_SHA = "b" * 40
K3K3: tuple[tuple[int, int], ...] = ((0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5))


def test_connectivity_free_statement_differs_only_by_removing_connected_hypothesis() -> None:
    """Change 4: connectivity-free Statement.lean is programmatically derived from locked #583."""
    base_text = (ROOT / UPSTREAM_ERDOS_583_STATEMENT_REL).read_text(encoding="utf-8")
    variant_entry = PATH_DECOMP_TARGET_LOCKS["erdos_583_connectivity_free"]
    variant_text = (ROOT / variant_entry.statement_root_rel / "Statement.lean").read_text(
        encoding="utf-8"
    )
    assert derive_disconnected_variant_statement(base_text) == variant_text
    assert CONNECTED_HYPOTHESIS_TOKEN in base_text
    assert CONNECTED_HYPOTHESIS_TOKEN not in variant_text
    assert base_text.replace(CONNECTED_HYPOTHESIS_TOKEN, "", 1) == variant_text

    with pytest.raises(ValueError, match="exactly once"):
        derive_disconnected_variant_statement("theorem t : True := trivial")
    with pytest.raises(ValueError, match="exactly once"):
        derive_disconnected_variant_statement(
            f"a{CONNECTED_HYPOTHESIS_TOKEN}b{CONNECTED_HYPOTHESIS_TOKEN}c"
        )


def test_target_lock_table_fail_closed_and_refuses_variant_under_erdos_583(
    tmp_path: Path,
) -> None:
    """Changes 5 & 6: single src lock table refuses wrong problem_key, tampering, and symlinks."""
    resolved_cf = resolve_path_decomp_target_lock(
        "erdos_583_connectivity_free",
        problem_key="erdos:583_connectivity_free",
        connected=False,
    )
    assert resolved_cf.lock.canonical_prop == "¬ canonicalProp"
    resolved_conn = resolve_path_decomp_target_lock(
        "erdos_583_connected",
        problem_key="erdos:583",
        connected=True,
    )
    assert resolved_conn.lock.canonical_prop == "¬ canonicalProp"

    with pytest.raises(ValueError, match="Unknown path_decomp target_variant"):
        resolve_path_decomp_target_lock("bogus", problem_key="erdos:583", connected=True)
    for conn in (False, True):
        with pytest.raises(ValueError, match="refusing 'erdos:583'"):
            resolve_path_decomp_target_lock(
                "erdos_583_connectivity_free", problem_key="erdos:583", connected=conn
            )
    with pytest.raises(ValueError, match="requires a connected graph"):
        resolve_path_decomp_target_lock(
            "erdos_583_connected", problem_key="erdos:583", connected=False
        )

    # Tampered copy of the repo tree fails closed on missing, symlink, hash, and diff drift.
    entry = PATH_DECOMP_TARGET_LOCKS["erdos_583_connectivity_free"]
    fake_root = tmp_path / "repo"
    var_dir = fake_root / entry.statement_root_rel
    base_path = fake_root / UPSTREAM_ERDOS_583_STATEMENT_REL
    var_dir.mkdir(parents=True)
    base_path.parent.mkdir(parents=True)
    shutil.copy2(ROOT / entry.statement_root_rel / "lock.json", var_dir / "lock.json")
    shutil.copy2(ROOT / entry.statement_root_rel / "Statement.lean", var_dir / "Statement.lean")
    shutil.copy2(ROOT / UPSTREAM_ERDOS_583_STATEMENT_REL, base_path)

    # Valid mirror succeeds.
    assert resolve_path_decomp_target_lock(
        "erdos_583_connectivity_free",
        problem_key="erdos:583_connectivity_free",
        connected=False,
        repo_root=fake_root,
    )

    # Missing file refused.
    (var_dir / "lock.json").unlink()
    with pytest.raises(ValueError, match="missing or symlink"):
        resolve_path_decomp_target_lock(
            "erdos_583_connectivity_free",
            problem_key="erdos:583_connectivity_free",
            connected=False,
            repo_root=fake_root,
        )

    # Tampered lock.json refused.
    (var_dir / "lock.json").write_text("{}\n", encoding="utf-8")
    with pytest.raises(ValueError, match="SHA-256 mismatch"):
        resolve_path_decomp_target_lock(
            "erdos_583_connectivity_free",
            problem_key="erdos:583_connectivity_free",
            connected=False,
            repo_root=fake_root,
        )

    # Programmatic-diff drift refused even if synthetic lock entry matches tampered hash.
    shutil.copy2(ROOT / entry.statement_root_rel / "lock.json", var_dir / "lock.json")
    drifted = (var_dir / "Statement.lean").read_text(encoding="utf-8") + "\n-- drift\n"
    (var_dir / "Statement.lean").write_text(drifted, encoding="utf-8")
    drifted_entry = PATH_DECOMP_TARGET_LOCKS["erdos_583_connectivity_free"].__class__(
        variant="erdos_583_connectivity_free",
        allowed_problem_key="erdos:583_connectivity_free",
        requires_connected=False,
        statement_root_rel=entry.statement_root_rel,
        lock_json_sha256=entry.lock_json_sha256,
        statement_lean_sha256=compute_sha256(var_dir / "Statement.lean"),
        lean_base_dir=entry.lean_base_dir,
        derived_from_base_statement_rel=entry.derived_from_base_statement_rel,
        derived_from_base_statement_sha256=entry.derived_from_base_statement_sha256,
    )
    with pytest.raises(ValueError, match="programmatic removal"):
        resolve_path_decomp_target_lock(
            "erdos_583_connectivity_free",
            problem_key="erdos:583_connectivity_free",
            connected=False,
            repo_root=fake_root,
            locks={"erdos_583_connectivity_free": drifted_entry},
        )


def test_sms_spec_graph6_and_renderer_contracts() -> None:
    """Validate SmsGraphSpec witness_edges/lean_disproof_target, graph6, and Lean rendering."""
    # Extra payload fields like lock_path / statement_root / supplied_cnf_path are forbidden.
    base_kw: dict[str, object] = {
        "mode": "universal_property",
        "vertices": 6,
        "universal_property": {"kind": "path_decomposition_gt", "max_paths": 3},
        "class_symmetry_justification": "S_6 symmetry over 6-vertex simple graphs.",
    }
    for forbidden in ("lock_path", "statement_root", "supplied_cnf_path", "expected_cnf_sha256"):
        with pytest.raises(ValidationError):
            SmsGraphSpec.model_validate({**base_kw, forbidden: "x"})

    # witness_edges bounds and sorting enforced.
    with pytest.raises(ValidationError, match="0 <= u < v"):
        SmsGraphSpec.model_validate({**base_kw, "witness_edges": ((2, 2),)})
    with pytest.raises(ValidationError, match="0 <= u < v"):
        SmsGraphSpec.model_validate({**base_kw, "witness_edges": ((0, 6),)})
    with pytest.raises(ValidationError, match="strictly sorted"):
        SmsGraphSpec.model_validate({**base_kw, "witness_edges": ((1, 2), (0, 1))})
    with pytest.raises(ValidationError, match="forbids lean_disproof_target"):
        SmsGraphSpec.model_validate(
            {
                "mode": "ramsey_avoid",
                "vertices": 5,
                "clique_size": 3,
                "indep_size": 3,
                "lean_disproof_target": "erdos_583_connectivity_free",
                "class_symmetry_justification": "S_5 symmetry over 5-vertex simple graphs.",
            }
        )

    # encode_graph6_python round-trips with decode_graph6_python and refuses invalid inputs.
    for n, edges in ((3, ()), (4, ((0, 1), (2, 3))), (6, K3K3)):
        g6 = encode_graph6_python(n, edges)
        dn, _adj, dedges = decode_graph6_python(g6)
        assert (dn, dedges) == (n, edges)
    with pytest.raises(ValueError, match="0 <= vertices <= 62"):
        encode_graph6_python(63, ())
    with pytest.raises(ValueError, match="Invalid simple edge"):
        encode_graph6_python(4, ((2, 1),))

    # Block CNF equality handles empty edges and extra leftover clauses verbatim.
    lines_empty, ident_empty = emit_block_cnf_equality_lean("e", 3, (), 1, ((1, -1),))
    assert ident_empty == "e_py" and any("encodePathDecompCnf 3 [] 1" in ln for ln in lines_empty)
    _nv, k3_cls = encode_per_graph_property_cnf(
        3,
        ((0, 1), (0, 2), (1, 2)),
        UniversalPropertySpec(kind="path_decomposition_gt", max_paths=1),
    )
    lines_extra, _ = emit_block_cnf_equality_lean(
        "x", 3, ((0, 1), (0, 2), (1, 2)), 1, (*k3_cls, (1,))
    )
    assert any("x_c0_amo" in ln and "(0, true)" in ln for ln in lines_extra)

    # Renderer handles connected walks, refuses disconnected connected-target, refuses addRat.
    unit_cls: tuple[tuple[int, ...], ...] = ((1,), (-1,))
    dummy_actions = (LratCompactedAction(kind="addEmpty", step_id=3, rup_hints=(1, 2)),)
    conn_src, strat = render_path_decomp_disproof_lean(
        vertices=3,
        edges=((0, 1), (0, 2), (1, 2)),
        max_paths=2,
        clauses=unit_cls,
        actions=dummy_actions,
        target_variant="erdos_583_connected",
    )
    assert strat == "rup_proof_term" and "have hConn" in conn_src and "hConn" in conn_src
    with pytest.raises(ValueError, match="disconnected witness graph"):
        render_path_decomp_disproof_lean(
            vertices=6,
            edges=K3K3,
            max_paths=3,
            clauses=unit_cls,
            actions=dummy_actions,
            target_variant="erdos_583_connected",
        )
    with pytest.raises(ValueError, match="addRat"):
        render_path_decomp_disproof_lean(
            vertices=6,
            edges=K3K3,
            max_paths=3,
            clauses=k3_cls,
            actions=(
                LratCompactedAction(
                    kind="addRat", step_id=2, clause=(1,), rup_hints=(1,), rat_hints=()
                ),
            ),
            target_variant="erdos_583_connectivity_free",
        )


def test_lean_bridge_error_branches_and_retention_relpaths(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Exercise every fail-closed branch in producer, disk verifier, worker, and retention."""
    spec = SmsGraphSpec(
        mode="universal_property",
        vertices=6,
        universal_property=UniversalPropertySpec(kind="path_decomposition_gt", max_paths=3),
        witness_edges=K3K3,
        lean_disproof_target="erdos_583_connectivity_free",
        class_symmetry_justification="S_6 symmetry over 6-vertex simple graphs.",
    )
    tracer = TraceCollector("t", budget_seconds=10.0)

    # Wrong problem_key -> REJECTED.
    out_pk = certify_path_decomp_lean_disproof(
        problem_key="erdos:583",
        sms_spec=spec,
        witness_edges=K3K3,
        stage_dir=tmp_path,
        which_fn=shutil.which,
        budget=MonotonicBudget.start(10.0),
        max_memory_mb=1024,
        tracer=tracer,
    )
    assert out_pk.error_status is SolverOutcomeStatus.REJECTED

    # Off-by-one bound -> REJECTED.
    spec_obo = spec.model_copy(
        update={
            "universal_property": UniversalPropertySpec(kind="path_decomposition_gt", max_paths=2)
        }
    )
    out_obo = certify_path_decomp_lean_disproof(
        problem_key="erdos:583_connectivity_free",
        sms_spec=spec_obo,
        witness_edges=K3K3,
        stage_dir=tmp_path,
        which_fn=shutil.which,
        budget=MonotonicBudget.start(10.0),
        max_memory_mb=1024,
        tracer=tracer,
    )
    assert out_obo.error_status is SolverOutcomeStatus.REJECTED
    assert "Off-by-one" in out_obo.detail

    # Missing binary -> UNSUPPORTED.
    out_bin = certify_path_decomp_lean_disproof(
        problem_key="erdos:583_connectivity_free",
        sms_spec=spec,
        witness_edges=K3K3,
        stage_dir=tmp_path,
        which_fn=lambda _name: None,
        budget=MonotonicBudget.start(10.0),
        max_memory_mb=1024,
        tracer=tracer,
    )
    assert out_bin.error_status is SolverOutcomeStatus.UNSUPPORTED

    # Exhausted budget before CaDiCaL -> TIMEOUT.
    out_to = certify_path_decomp_lean_disproof(
        problem_key="erdos:583_connectivity_free",
        sms_spec=spec,
        witness_edges=K3K3,
        stage_dir=tmp_path,
        which_fn=lambda name: f"/bin/{name}",
        budget=MonotonicBudget(started_monotonic=time.monotonic() - 1.0, budget_seconds=0.01),
        max_memory_mb=1024,
        tracer=tracer,
    )
    assert out_to.error_status is SolverOutcomeStatus.TIMEOUT

    # Stub subprocesses to cover CaDiCaL timeout/rc!=20, drat-trim timeout/fail, lrat-check fail,
    # parse error, and verify_shared_lean_proof failure.
    import math_engine.solvers.graph_sms_lean_bridge as bridge_mod

    def _run_stub(
        cmd: list[str], *, timeout_seconds: float, max_memory_mb: int
    ) -> tuple[int, bytes, bytes]:
        del timeout_seconds, max_memory_mb
        return (124, b"", b"to")

    monkeypatch.setattr(bridge_mod, "run_process_group_bounded", _run_stub)
    out_c_to = certify_path_decomp_lean_disproof(
        problem_key="erdos:583_connectivity_free",
        sms_spec=spec,
        witness_edges=K3K3,
        stage_dir=tmp_path,
        which_fn=lambda name: f"/bin/{name}",
        budget=MonotonicBudget.start(10.0),
        max_memory_mb=1024,
        tracer=tracer,
    )
    assert out_c_to.error_status is SolverOutcomeStatus.TIMEOUT

    monkeypatch.setattr(
        bridge_mod,
        "run_process_group_bounded",
        lambda cmd, **kw: (1, b"", b"cad-err"),
    )
    out_c_err = certify_path_decomp_lean_disproof(
        problem_key="erdos:583_connectivity_free",
        sms_spec=spec,
        witness_edges=K3K3,
        stage_dir=tmp_path,
        which_fn=lambda name: f"/bin/{name}",
        budget=MonotonicBudget.start(10.0),
        max_memory_mb=1024,
        tracer=tracer,
    )
    assert out_c_err.error_status is SolverOutcomeStatus.REJECTED

    # Helper to advance through CaDiCaL -> drat-trim -> lrat-check.
    calls: list[str] = []

    def _stage_runner(
        cmd: list[str], *, timeout_seconds: float, max_memory_mb: int
    ) -> tuple[int, bytes, bytes]:
        del timeout_seconds, max_memory_mb
        tool = Path(cmd[0]).name
        calls.append(tool)
        if tool == "cadical":
            Path(cmd[-1]).write_text("0\n", encoding="utf-8")
            return (20, b"", b"")
        if tool == "drat-trim":
            if len(calls) == 2:
                return (124, b"", b"dt-to")
            if len(calls) == 4:
                return (1, b"s NOT VERIFIED\n", b"")
            Path(cmd[-1]).write_text("bad lrat\n", encoding="utf-8")
            return (0, b"s VERIFIED\n", b"")
        return (1, b"FAILED\n", b"")

    monkeypatch.setattr(bridge_mod, "run_process_group_bounded", _stage_runner)
    assert (
        certify_path_decomp_lean_disproof(
            problem_key="erdos:583_connectivity_free",
            sms_spec=spec,
            witness_edges=K3K3,
            stage_dir=tmp_path,
            which_fn=lambda name: f"/bin/{name}",
            budget=MonotonicBudget.start(10.0),
            max_memory_mb=1024,
            tracer=tracer,
        ).error_status
        is SolverOutcomeStatus.TIMEOUT
    )
    assert (
        certify_path_decomp_lean_disproof(
            problem_key="erdos:583_connectivity_free",
            sms_spec=spec,
            witness_edges=K3K3,
            stage_dir=tmp_path,
            which_fn=lambda name: f"/bin/{name}",
            budget=MonotonicBudget.start(10.0),
            max_memory_mb=1024,
            tracer=tracer,
        ).error_status
        is SolverOutcomeStatus.REJECTED
    )
    # 3rd pass hits lrat-check failure.
    assert (
        certify_path_decomp_lean_disproof(
            problem_key="erdos:583_connectivity_free",
            sms_spec=spec,
            witness_edges=K3K3,
            stage_dir=tmp_path,
            which_fn=lambda name: f"/bin/{name}",
            budget=MonotonicBudget.start(10.0),
            max_memory_mb=1024,
            tracer=tracer,
        ).error_status
        is SolverOutcomeStatus.REJECTED
    )

    # Bad LRAT parse -> REJECTED.
    def _ok_lrat_bad_body(
        cmd: list[str], *, timeout_seconds: float, max_memory_mb: int
    ) -> tuple[int, bytes, bytes]:
        del timeout_seconds, max_memory_mb
        tool = Path(cmd[0]).name
        if tool == "cadical":
            Path(cmd[-1]).write_text("0\n", encoding="utf-8")
            return (20, b"", b"")
        if tool == "drat-trim":
            Path(cmd[-1]).write_text("not_an_int\n", encoding="utf-8")
            return (0, b"s VERIFIED\n", b"")
        return (0, b"c VERIFIED\n", b"")

    monkeypatch.setattr(bridge_mod, "run_process_group_bounded", _ok_lrat_bad_body)
    out_parse = certify_path_decomp_lean_disproof(
        problem_key="erdos:583_connectivity_free",
        sms_spec=spec,
        witness_edges=K3K3,
        stage_dir=tmp_path,
        which_fn=lambda name: f"/bin/{name}",
        budget=MonotonicBudget.start(10.0),
        max_memory_mb=1024,
        tracer=tracer,
    )
    assert out_parse.error_status is SolverOutcomeStatus.REJECTED
    assert "Failed to render" in out_parse.detail

    # Producer verify_shared_lean_proof failure with and without "error:" marker in diagnostic.
    real_k3k3_lrat = (
        ROOT
        / "receipts"
        / "path_decomp_e5"
        / "erdos_583_connectivity_free_k3k3"
        / WITNESS_LRAT_FILENAME
    ).read_text(encoding="utf-8")

    def _ok_lrat_valid(
        cmd: list[str], *, timeout_seconds: float, max_memory_mb: int
    ) -> tuple[int, bytes, bytes]:
        del timeout_seconds, max_memory_mb
        tool = Path(cmd[0]).name
        if tool == "cadical":
            Path(cmd[-1]).write_text("0\n", encoding="utf-8")
            return (20, b"", b"")
        if tool == "drat-trim":
            Path(cmd[-1]).write_text(real_k3k3_lrat, encoding="utf-8")
            return (0, b"s VERIFIED\n", b"")
        return (0, b"c VERIFIED\n", b"")

    monkeypatch.setattr(bridge_mod, "run_process_group_bounded", _ok_lrat_valid)
    for diag_txt, expect_sub in (
        ("warn\nerror: cnf mismatch", "error: cnf mismatch"),
        ("plain-err", "plain-err"),
    ):
        failed_rep = SharedLeanVerificationReport(
            problem_id="p",
            proof_module="PathDecompDisproof",
            proof_declaration="disproof_theorem",
            canonical_prop="¬ canonicalProp",
            lock_verified=True,
            static_findings=(),
            all_owned_expr_passed=False,
            stock_replay_passed=False,
            failure_reason="PROOF_COMPILE_FAILED",
            passed=False,
            stdout=diag_txt,
            stderr="",
        )

        def _fake_verify_fail(
            _rep: SharedLeanVerificationReport = failed_rep, **_kw: object
        ) -> SharedLeanVerificationReport:
            return _rep

        monkeypatch.setattr(bridge_mod, "verify_shared_lean_proof", _fake_verify_fail)
        out_vf = certify_path_decomp_lean_disproof(
            problem_key="erdos:583_connectivity_free",
            sms_spec=spec,
            witness_edges=K3K3,
            stage_dir=tmp_path,
            which_fn=lambda name: f"/bin/{name}",
            budget=MonotonicBudget.start(10.0),
            max_memory_mb=1024,
            tracer=tracer,
        )
        assert out_vf.error_status is SolverOutcomeStatus.REJECTED and expect_sub in out_vf.detail

    # _run_lrat_check_bounded timeout<=0 & rc=124, plus budget exhausted before drat-trim.
    ok_t0, to_t0, _ = bridge_mod._run_lrat_check_bounded(
        cnf_path=tmp_path / "witness_refutation.cnf",
        lrat_path=tmp_path / WITNESS_LRAT_FILENAME,
        lrat_check_bin="/bin/lrat-check",
        timeout_seconds=0.0,
        max_memory_mb=1024,
    )
    assert not ok_t0 and to_t0
    monkeypatch.setattr(bridge_mod, "run_process_group_bounded", lambda cmd, **kw: (124, b"", b""))
    ok_124, to_124, _ = bridge_mod._run_lrat_check_bounded(
        cnf_path=tmp_path / "witness_refutation.cnf",
        lrat_path=tmp_path / WITNESS_LRAT_FILENAME,
        lrat_check_bin="/bin/lrat-check",
        timeout_seconds=1.0,
        max_memory_mb=1024,
    )
    assert not ok_124 and to_124
    # Budget exhausted after CaDiCaL before drat-trim.
    rem_calls = 0

    class _TwoStepBudget(MonotonicBudget):
        def remaining(self) -> float:
            nonlocal rem_calls
            rem_calls += 1
            return 1.0 if rem_calls == 1 else 0.0

        def exhausted(self) -> bool:
            return False

    def _cad_ok_only(
        cmd: list[str], *, timeout_seconds: float, max_memory_mb: int
    ) -> tuple[int, bytes, bytes]:
        del timeout_seconds, max_memory_mb
        Path(cmd[-1]).write_text("0\n", encoding="utf-8")
        return (20, b"", b"")

    monkeypatch.setattr(bridge_mod, "run_process_group_bounded", _cad_ok_only)
    out_dt_b = certify_path_decomp_lean_disproof(
        problem_key="erdos:583_connectivity_free",
        sms_spec=spec,
        witness_edges=K3K3,
        stage_dir=tmp_path,
        which_fn=lambda name: f"/bin/{name}",
        budget=_TwoStepBudget(started_monotonic=time.monotonic(), budget_seconds=10.0),
        max_memory_mb=1024,
        tracer=tracer,
    )
    assert out_dt_b.error_status is SolverOutcomeStatus.TIMEOUT

    # CaDiCaL SAT (rc=10) -> REJECTED.
    monkeypatch.setattr(bridge_mod, "run_process_group_bounded", lambda cmd, **kw: (10, b"", b""))
    out_sat = certify_path_decomp_lean_disproof(
        problem_key="erdos:583_connectivity_free",
        sms_spec=spec,
        witness_edges=K3K3,
        stage_dir=tmp_path,
        which_fn=lambda name: f"/bin/{name}",
        budget=MonotonicBudget.start(10.0),
        max_memory_mb=1024,
        tracer=tracer,
    )
    assert out_sat.error_status is SolverOutcomeStatus.REJECTED
    assert "per-graph certificate CNF is SAT" in out_sat.detail

    # Producer happy path with stubbed verify_shared_lean_proof -> emits receipt & report.
    from erdos_verifier.models import AxiomCheckResult
    from math_engine.brain.state import DualKernelReceipt
    from math_engine.solvers.graph_sms_lean_bridge import LEAN_DISPROOF_SECOND_KERNEL_SUBDIR

    monkeypatch.setattr(bridge_mod, "run_process_group_bounded", _ok_lrat_valid)
    ok_stage = tmp_path / "ok_stage"
    ok_stage.mkdir()

    def _fake_verify_pass(**kw: object) -> SharedLeanVerificationReport:
        sk_arg = kw.get("second_kernel_artifact_dir")
        assert isinstance(sk_arg, Path)
        (sk_arg / "nanoda.stdout.txt").write_text("ok\n", encoding="utf-8")
        return SharedLeanVerificationReport(
            problem_id="erdos:583_connectivity_free",
            proof_module="PathDecompDisproof",
            proof_declaration="disproof_theorem",
            canonical_prop="¬ canonicalProp",
            lock_verified=True,
            static_findings=(),
            all_owned_expr_passed=True,
            stock_replay_passed=True,
            axiom_check=AxiomCheckResult(
                declaration="_erdos_verifier_target",
                axioms=("propext", "Classical.choice", "Quot.sound"),
                disallowed_axioms=(),
                passed=True,
            ),
            dual_kernel_receipt=DualKernelReceipt(
                statement_sha256="a" * 64,
                lock_closure_sha256="a" * 64,
                proof_artifact_sha256="a" * 64,
                primary_lean_passed=True,
                stock_replay_passed=True,
                all_owned_expr_passed=True,
                second_kernel_status="PASS",
                second_kernel_detail="ok",
                dual_kernel_certified=True,
                retained_artifact_dir=LEAN_DISPROOF_SECOND_KERNEL_SUBDIR,
            ),
            passed=True,
            stdout="",
            stderr="",
        )

    monkeypatch.setattr(bridge_mod, "verify_shared_lean_proof", _fake_verify_pass)
    out_ok = certify_path_decomp_lean_disproof(
        problem_key="erdos:583_connectivity_free",
        sms_spec=spec,
        witness_edges=K3K3,
        stage_dir=ok_stage,
        which_fn=lambda name: f"/bin/{name}",
        budget=MonotonicBudget.start(10.0),
        max_memory_mb=1024,
        tracer=tracer,
    )
    assert out_ok.error_status is None
    assert out_ok.second_kernel_files == ("nanoda.stdout.txt",)

    req = SolverInput(
        run_id="r1",
        head_sha=HEAD_SHA,
        problem_key="erdos:583_connectivity_free",
        statement_summary="s",
        work_dir=str(tmp_path),
        payload_json=spec.model_dump_json(),
    )
    plugin = GraphSmsSolverPlugin(which_fn=lambda _n: None)
    assert plugin.solve(req).outcome is SolverOutcomeStatus.UNSUPPORTED


def test_cli_main_solve_routes_graph_sms_complete_theorem_through_consumer(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Prove cli_main(['solve', ...]) routes graph_sms to complete_theorem & consumer replay."""
    from typing import ClassVar

    from pydantic import BaseModel

    from math_engine import cli, result_validation
    from math_engine.catalog.models import SolverFamily
    from math_engine.solvers import (
        ClaimScope,
        ReceiptReplay,
        ReceiptReplayOutcome,
        SolverCapability,
        SolverRegistration,
        SolverRegistry,
        SolverResult,
        SolverSpec,
        compute_payload_sha256,
    )

    spec = SmsGraphSpec(
        mode="universal_property",
        vertices=6,
        connected=False,
        universal_property=UniversalPropertySpec(kind="path_decomposition_gt", max_paths=3),
        witness_edges=K3K3,
        lean_disproof_target="erdos_583_connectivity_free",
        class_symmetry_justification="S_6 symmetry over 6-vertex simple graphs.",
    )
    payload_path = tmp_path / "payload.json"
    payload_path.write_text(spec.model_dump_json(indent=2), encoding="utf-8")
    work_dir = tmp_path / "cli_work"
    out_path = tmp_path / "cli_out.json"
    replay_calls: list[ClaimScope] = []
    validate_calls: list[str] = []

    class _FakeGraphSmsPlugin:
        payload_model: ClassVar[type[BaseModel]] = SmsGraphSpec

        @property
        def spec(self) -> SolverSpec:
            return SolverSpec(
                solver_id="graph_sms_isomorph_free",
                family=SolverFamily.FINITE_COUNTEREXAMPLE,
                capability=SolverCapability.CERTIFIER,
                native_tools=("smsg",),
                description="fake",
            )

        def solve(
            self, req: SolverInput, *, budget: MonotonicBudget | None = None
        ) -> SolverResult:
            del budget
            w = Path(req.work_dir)
            w.mkdir(parents=True, exist_ok=True)
            (w / "solver_input_payload.json").write_text(req.payload_json, encoding="utf-8")
            rec = w / "graph_sms_verified_receipt.json"
            rec.write_text('{"verified": true}\n', encoding="utf-8")
            return SolverResult(
                solver_id="graph_sms_isomorph_free",
                family=SolverFamily.FINITE_COUNTEREXAMPLE,
                capability=SolverCapability.CERTIFIER,
                problem_key=req.problem_key,
                run_id=req.run_id,
                head_sha=req.head_sha,
                payload_sha256=compute_payload_sha256(req.payload_json),
                outcome=SolverOutcomeStatus.VERIFIED,
                claim_scope=ClaimScope.COMPLETE_THEOREM,
                producer_claimed_hit=True,
                independently_verified=True,
                verified_receipt_path=str(rec),
                receipt_sha256=compute_sha256(rec),
                detail="fake complete_theorem",
            )

    def _fake_replay(
        _rec: Path, _req: SolverInput, claim_scope: ClaimScope, _budget: MonotonicBudget
    ) -> ReceiptReplayOutcome:
        replay_calls.append(claim_scope)
        return ReceiptReplayOutcome.verified_ok("consumer verified")

    fake_reg = SolverRegistry(
        (SolverRegistration(_FakeGraphSmsPlugin(), ReceiptReplay(verify=_fake_replay)),)
    )
    real_validate = result_validation.validate_dispatched_result

    def _spy_validate(
        result: SolverResult,
        *,
        req: SolverInput,
        expected_solver_id: str,
        expected_family: SolverFamily,
        expected_host: str,
        require_host_match: bool = True,
        budget: MonotonicBudget | None = None,
        registry: SolverRegistry | None = None,
    ) -> SolverResult:
        validate_calls.append(expected_solver_id)
        return real_validate(
            result,
            req=req,
            expected_solver_id=expected_solver_id,
            expected_family=expected_family,
            expected_host=expected_host,
            require_host_match=require_host_match,
            budget=budget,
            registry=registry or fake_reg,
        )

    monkeypatch.setattr(cli, "build_default_solver_registry", lambda: fake_reg)
    monkeypatch.setattr(cli, "validate_dispatched_result", _spy_validate)

    rc = cli.main(
        [
            "solve",
            "--solver",
            "graph_sms_isomorph_free",
            "--problem-key",
            "erdos:583_connectivity_free",
            "--payload",
            str(payload_path),
            "--work-dir",
            str(work_dir),
            "--out",
            str(out_path),
            "--run-id",
            "cli-route-test",
            "--head-sha",
            HEAD_SHA,
            "--timeout-seconds",
            "30",
        ]
    )
    assert rc == 0
    res = SolverResult.model_validate_json(out_path.read_text(encoding="utf-8"))
    assert res.outcome is SolverOutcomeStatus.VERIFIED
    assert res.claim_scope is ClaimScope.COMPLETE_THEOREM
    assert res.independently_verified is True
    assert validate_calls == ["graph_sms_isomorph_free"]
    assert replay_calls == [ClaimScope.COMPLETE_THEOREM]
