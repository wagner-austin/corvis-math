"""Producer staging and consumer replay broken-invariant tests for kernel-checked LRAT."""

from __future__ import annotations

import hashlib
import json
import os
from collections.abc import Sequence
from pathlib import Path
from typing import Literal
from unittest.mock import patch

import pytest

from erdos_verifier.lock import compute_sha256
from erdos_verifier.models import AxiomCheckResult
from erdos_verifier.sat_verify import CommandResult, CommandRunner
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.adapters.second_kernel import WhichFn
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.brain.state import DualKernelReceipt
from math_engine.catalog.models import SolverFamily
from math_engine.solvers.atomic_publish import ReplaceFn, atomic_publish_bundle
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverCapability,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    compute_payload_sha256,
)
from math_engine.solvers.receipt_verify_formal import verify_sat_drat_receipt
from math_engine.solvers.sat_drat import SatDratSolverPlugin, SatProblemSpec, format_dimacs_cnf
from math_engine.solvers.sat_lrat_lean import LratKernelVerifyOutcome
from math_engine.solvers.sat_lrat_models import SatLratKernelConfig, SatLratKernelReceipt
from math_engine.solvers.sat_lrat_parse import (
    PROOF_DECLARATION,
    PROOF_MODULE,
    SECOND_KERNEL_LRAT_DIR,
    STATEMENT_MODULE,
    render_cnf_statement_lean,
)

HEAD_SHA = "b" * 40
SHA_1 = "1" * 64
SHA_2 = "2" * 64
TINY_CLAUSES = ((1,), (-1,))
TINY_CNF = format_dimacs_cnf(1, TINY_CLAUSES)
# Independent expected SHA-256 of "p cnf 1 2\n1 0\n-1 0\n".
TINY_CNF_SHA = "ac42a371b5a124286c410ed5dfa2e3be7ee7d5b1feac6f08e7e1715f0c3669a8"
TINY_LRAT = "3 0 1 2 0\n"
TINY_DRAT = "0\n"


def _fake_lean_report(
    *,
    stmt_sha: str,
    proof_sha: str,
    work_dir: Path | None = None,
    certified: bool = True,
) -> SharedLeanVerificationReport:
    cfg_sha: str | None = None
    exp_sha: str | None = None
    out_sha: str | None = None
    if work_dir is not None:
        sk = work_dir / SECOND_KERNEL_LRAT_DIR
        sk.mkdir(parents=True, exist_ok=True)
        exp = sk / "_TargetExport.ndjson"
        exp.write_text('{"meta":{}}\n', encoding="utf-8")
        cfg = sk / "nanoda_config.json"
        cfg.write_text(
            json.dumps(
                {
                    "export_file_path": str(exp),
                    "use_stdin": False,
                    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                }
            )
            + "\n",
            encoding="utf-8",
        )
        out_f = sk / "nanoda.stdout.txt"
        out_f.write_text("ok\n", encoding="utf-8")
        (sk / "nanoda.stderr.txt").write_text("", encoding="utf-8")
        (sk / "lean4export.stderr.txt").write_text("", encoding="utf-8")
        cfg_sha = compute_sha256(cfg)
        exp_sha = compute_sha256(exp)
        out_sha = compute_sha256(out_f)

    dual = DualKernelReceipt(
        statement_sha256=stmt_sha,
        lock_closure_sha256=SHA_2,
        proof_artifact_sha256=proof_sha,
        primary_lean_passed=certified,
        stock_replay_passed=certified,
        all_owned_expr_passed=certified,
        second_kernel_status="PASS" if certified else "REJECT",
        second_kernel_detail="ok" if certified else "bad",
        dual_kernel_certified=certified,
        export_ndjson_sha256=exp_sha,
        config_json_sha256=cfg_sha,
        kernel_stdout_sha256=out_sha,
        retained_artifact_dir=SECOND_KERNEL_LRAT_DIR if work_dir is not None else None,
    )
    return SharedLeanVerificationReport(
        problem_id="tiny:unsat",
        proof_module=PROOF_MODULE,
        proof_declaration=PROOF_DECLARATION,
        canonical_prop="targetProp",
        lock_verified=certified,
        static_findings=(),
        all_owned_expr_passed=certified,
        stock_replay_passed=certified,
        axiom_check=AxiomCheckResult(
            declaration="_erdos_verifier_target",
            axioms=("propext", "Classical.choice", "Quot.sound"),
            disallowed_axioms=(),
            passed=certified,
        ),
        dual_kernel_receipt=dual,
        passed=certified,
        stdout="ok\n",
        stderr="",
    )


def write_staged_lrat_bundle(
    work: Path,
    *,
    with_drat: bool = True,
    claim_scope: ClaimScope = ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
    receipt_kind: Literal[
        "sat_witness", "unsat_drat", "unsat_lrat", "exact_witness"
    ] = "unsat_lrat",
    expected_mode: Literal[
        "sat_witness", "unsat_drat", "unsat_lrat_kernel", "auto"
    ] = "unsat_lrat_kernel",
    expected_cnf_sha: str | None = TINY_CNF_SHA,
    certified_report: bool = True,
    drat_trim_stdout: str = "s VERIFIED\n",
) -> tuple[SolverInput, SolverResult, Path]:
    """Write a complete synthetic staged `unsat_lrat` bundle on disk for replay/retention tests."""
    work.mkdir(parents=True, exist_ok=True)
    cfg = SatLratKernelConfig(
        expected_cnf_sha256=expected_cnf_sha,
        lrat_proof_text=TINY_LRAT if not with_drat else None,
    )
    spec = SatProblemSpec(
        num_vars=1,
        base_clauses=TINY_CLAUSES,
        symmetry_clauses=(),
        symmetry_justification="direct",
        encoding_bridge_note="tiny",
        expected_mode=expected_mode,
        lrat_kernel=cfg if expected_mode == "unsat_lrat_kernel" else None,
    )
    payload_json = spec.model_dump_json(indent=2)
    (work / "solver_input_payload.json").write_text(payload_json, encoding="utf-8")
    (work / "problem.cnf").write_text(TINY_CNF, encoding="utf-8")
    stmt_src = render_cnf_statement_lean(1, TINY_CLAUSES, cnf_sha256=TINY_CNF_SHA)
    stmt_p = work / f"{STATEMENT_MODULE}.lean"
    stmt_p.write_text(stmt_src, encoding="utf-8")
    stmt_sha = compute_sha256(stmt_p)

    lrat_p = work / "unsat.lrat"
    lrat_p.write_text(TINY_LRAT, encoding="utf-8")
    lrat_sha = compute_sha256(lrat_p)

    prf_p = work / f"{PROOF_MODULE}.lean"
    prf_p.write_text(
        "import Statement\ntheorem lrat_unsat_theorem : targetProp := by trivial\n",
        encoding="utf-8",
    )
    prf_sha = compute_sha256(prf_p)

    drat_sha: str | None = None
    drat_bytes: int | None = None
    dt_sha: str | None = None
    if with_drat:
        drat_p = work / "unsat.drat"
        drat_p.write_text(TINY_DRAT, encoding="utf-8")
        drat_sha = compute_sha256(drat_p)
        drat_bytes = drat_p.stat().st_size
        dt_p = work / "drat_trim.stdout.txt"
        dt_p.write_text(drat_trim_stdout, encoding="utf-8")
        dt_sha = compute_sha256(dt_p)

    rep = _fake_lean_report(
        stmt_sha=stmt_sha, proof_sha=prf_sha, work_dir=work, certified=certified_report
    )
    rep_p = work / "lrat_lean_verification_report.json"
    rep_p.write_text(rep.model_dump_json(indent=2) + "\n", encoding="utf-8")
    rep_sha = compute_sha256(rep_p)
    assert rep.dual_kernel_receipt is not None

    kr = SatLratKernelReceipt(
        run_id="r1",
        head_sha=HEAD_SHA,
        problem_key="tiny:unsat",
        cnf_sha256=TINY_CNF_SHA,
        drat_sha256=drat_sha,
        drat_bytes=drat_bytes,
        drat_trim_stdout_sha256=dt_sha,
        lrat_sha256=lrat_sha,
        lrat_bytes=lrat_p.stat().st_size,
        lrat_lines=1,
        lrat_actions=1,
        proof_strategy="rup_proof_term",
        lean_statement_sha256=stmt_sha,
        lean_proof_sha256=prf_sha,
        lean_report_sha256=rep_sha,
        lean_elab_wall_ms=10.0,
        lean_elab_peak_rss_mb=50.0,
        leanchecker_wall_ms=5.0,
        lean4export_wall_ms=3.0,
        nanoda_wall_ms=4.0,
        nanoda_peak_rss_mb=20.0,
        axioms=("propext", "Classical.choice", "Quot.sound"),
        dual_kernel_certified=certified_report,
        dual_kernel_receipt=rep.dual_kernel_receipt,
        verified=certified_report,
        detail="ok",
    )
    kr_p = work / "lrat_kernel_receipt.json"
    kr_p.write_text(kr.model_dump_json(indent=2) + "\n", encoding="utf-8")
    kr_sha = compute_sha256(kr_p)

    preserved = PreservedReceipt(
        run_id="r1",
        head_sha=HEAD_SHA,
        problem_id="tiny:unsat",
        kind=receipt_kind,
        artifact_sha256=TINY_CNF_SHA,
        proof_sha256=lrat_sha,
        checker_stdout_sha256=kr_sha,
        verified=True,
        detail="ok",
    )
    rec_p = work / "sat_verified_receipt.json"
    rec_p.write_text(preserved.model_dump_json(indent=2) + "\n", encoding="utf-8")
    req = SolverInput(
        run_id="r1",
        head_sha=HEAD_SHA,
        problem_key="tiny:unsat",
        statement_summary="tiny",
        work_dir=str(work),
        timeout_seconds=30.0,
        max_memory_mb=1024,
        payload_json=payload_json,
    )
    res = SolverResult(
        solver_id="sat_drat_symmetry",
        family=SolverFamily.SAT_DRAT_SYMMETRY,
        capability=SolverCapability.CERTIFIER,
        problem_key="tiny:unsat",
        run_id="r1",
        head_sha=HEAD_SHA,
        payload_sha256=compute_payload_sha256(payload_json),
        outcome=SolverOutcomeStatus.VERIFIED,
        claim_scope=claim_scope,
        producer_claimed_hit=True,
        independently_verified=True,
        verified_receipt_path=str(rec_p),
        receipt_sha256=compute_sha256(rec_p),
        detail="ok",
    )
    return req, res, rec_p


def test_atomic_publish_bundle_subdirs_and_unified_rollback(tmp_path: Path) -> None:
    """Verify flat + subdir files share one atomic rollback when a main file fails."""
    assert hashlib.sha256(TINY_CNF.encode("utf-8")).hexdigest() == TINY_CNF_SHA

    st = tmp_path / "stage"
    (st / SECOND_KERNEL_LRAT_DIR).mkdir(parents=True)
    (st / "main.txt").write_text("new-main", encoding="utf-8")
    (st / SECOND_KERNEL_LRAT_DIR / "cfg.json").write_text("new-cfg", encoding="utf-8")
    (st / SECOND_KERNEL_LRAT_DIR / "extra.txt").write_text("new-extra", encoding="utf-8")

    # Input guards on subdirs.
    with pytest.raises(ValueError, match="Duplicate subdir"):
        atomic_publish_bundle(
            st,
            tmp_path / "g1",
            ("main.txt",),
            subdirs=(
                (SECOND_KERNEL_LRAT_DIR, ("cfg.json",)),
                (SECOND_KERNEL_LRAT_DIR, ("cfg.json",)),
            ),
        )
    with pytest.raises(ValueError, match="requires at least one filename"):
        atomic_publish_bundle(
            st, tmp_path / "g2", ("main.txt",), subdirs=((SECOND_KERNEL_LRAT_DIR, ()),)
        )
    with pytest.raises(ValueError, match="Staged subdir missing"):
        atomic_publish_bundle(st, tmp_path / "g3", ("main.txt",), subdirs=(("missing", ("a",)),))
    with pytest.raises(ValueError, match=r"Duplicate filename 'cfg\.json'"):
        atomic_publish_bundle(
            st,
            tmp_path / "g4",
            ("main.txt",),
            subdirs=((SECOND_KERNEL_LRAT_DIR, ("cfg.json", "cfg.json")),),
        )
    with pytest.raises(ValueError, match="Staged file missing"):
        atomic_publish_bundle(
            st,
            tmp_path / "g5",
            ("main.txt",),
            subdirs=((SECOND_KERNEL_LRAT_DIR, ("nope.json",)),),
        )
    bad_dst = tmp_path / "bad_dst"
    bad_dst.mkdir()
    (bad_dst / SECOND_KERNEL_LRAT_DIR).write_text("not-a-dir", encoding="utf-8")
    with pytest.raises(ValueError, match="symlink or non-directory subdir"):
        atomic_publish_bundle(
            st,
            bad_dst,
            ("main.txt",),
            subdirs=((SECOND_KERNEL_LRAT_DIR, ("cfg.json",)),),
        )

    # Fresh target: subdir files land, main file raises -> subdir and files removed cleanly.
    fresh_dst = tmp_path / "fresh_dst"

    def _fail_on_main(src: Path, dst: Path) -> None:
        if dst.name == "main.txt":
            raise OSError("simulated main-file failure")
        os.replace(src, dst)

    with pytest.raises(OSError, match="simulated main-file failure"):
        atomic_publish_bundle(
            st,
            fresh_dst,
            ("main.txt",),
            subdirs=((SECOND_KERNEL_LRAT_DIR, ("cfg.json", "extra.txt")),),
            replace_fn=_fail_on_main,
        )
    assert not (fresh_dst / "main.txt").exists()
    assert not (fresh_dst / SECOND_KERNEL_LRAT_DIR).exists()

    # Pre-existing verified bundle in work_dir: second run lands second_kernel_lrat/* then fails
    # on a main file -> EVERY byte of main files AND second_kernel_lrat/* matches the old bundle.
    work_old = tmp_path / "work_old"
    write_staged_lrat_bundle(work_old, with_drat=True)
    before_bytes = {
        p.relative_to(work_old).as_posix(): p.read_bytes()
        for p in sorted(work_old.rglob("*"))
        if p.is_file()
    }
    stage_new = tmp_path / "stage_new"
    (stage_new / SECOND_KERNEL_LRAT_DIR).mkdir(parents=True)
    for rel in before_bytes:
        p_new = stage_new / rel
        p_new.parent.mkdir(parents=True, exist_ok=True)
        p_new.write_bytes(b"NEW-RUN:" + before_bytes[rel])
    (stage_new / SECOND_KERNEL_LRAT_DIR / "brand_new.txt").write_bytes(b"brand-new")

    flat_names = tuple(sorted(k for k in before_bytes if "/" not in k))
    prefix = f"{SECOND_KERNEL_LRAT_DIR}/"
    sk_names = (
        *sorted(k.split("/", 1)[1] for k in before_bytes if k.startswith(prefix)),
        "brand_new.txt",
    )
    landed_sk: list[str] = []

    def _fail_after_sk(src: Path, dst: Path) -> None:
        if dst.parent.name == SECOND_KERNEL_LRAT_DIR:
            landed_sk.append(dst.name)
            os.replace(src, dst)
            return
        if dst.name == "problem.cnf":
            raise OSError("main file write failure after second_kernel_lrat landed")
        os.replace(src, dst)

    with pytest.raises(OSError, match="main file write failure"):
        atomic_publish_bundle(
            stage_new,
            work_old,
            flat_names,
            subdirs=((SECOND_KERNEL_LRAT_DIR, sk_names),),
            replace_fn=_fail_after_sk,
        )
    assert set(sk_names) == set(landed_sk)
    after_bytes = {
        p.relative_to(work_old).as_posix(): p.read_bytes()
        for p in sorted(work_old.rglob("*"))
        if p.is_file()
    }
    assert after_bytes == before_bytes


def test_producer_branches_and_resource_failure_telemetry(tmp_path: Path) -> None:
    """Cover every producer staging branch including resource_exceeded and atomic rollback."""

    def _run_plugin(
        cfg: SatLratKernelConfig,
        *,
        run_cmd_fn: CommandRunner | None = None,
        which_fn: WhichFn | None = None,
        verify_outcome: LratKernelVerifyOutcome | None = None,
        replace_fn: ReplaceFn | None = None,
    ) -> SolverResult:
        spec = SatProblemSpec(
            num_vars=1,
            base_clauses=TINY_CLAUSES,
            symmetry_justification="none",
            encoding_bridge_note="test",
            expected_mode="unsat_lrat_kernel",
            lrat_kernel=cfg,
        )
        req = SolverInput(
            run_id="r1",
            head_sha=HEAD_SHA,
            problem_key="tiny:unsat",
            statement_summary="tiny",
            work_dir=str(tmp_path / "work"),
            timeout_seconds=30.0,
            max_memory_mb=1024,
            payload_json=spec.model_dump_json(),
        )
        plugin = SatDratSolverPlugin(
            run_cmd=run_cmd_fn,
            which_fn=which_fn if which_fn is not None else (lambda b: f"/bin/{b}"),
            publish_replace_fn=replace_fn,
        )
        if verify_outcome is not None:

            def _fake_verify(**kwargs: object) -> LratKernelVerifyOutcome:
                sk_dir = kwargs.get("second_kernel_artifact_dir")
                if verify_outcome.ok and isinstance(sk_dir, Path):
                    _fake_lean_report(
                        stmt_sha=verify_outcome.statement_sha256,
                        proof_sha=verify_outcome.proof_sha256,
                        work_dir=sk_dir.parent,
                    )
                return verify_outcome

            with patch(
                "math_engine.solvers.sat_lrat_producer.verify_lrat_kernel_bundle",
                side_effect=_fake_verify,
            ):
                return plugin.solve(req, budget=MonotonicBudget.start(30.0))
        return plugin.solve(req, budget=MonotonicBudget.start(30.0))

    res_no_lrat = _run_plugin(SatLratKernelConfig(lrat_proof_path=str(tmp_path / "nope.lrat")))
    assert res_no_lrat.outcome is SolverOutcomeStatus.REJECTED
    res_no_drat = _run_plugin(SatLratKernelConfig(drat_proof_path=str(tmp_path / "nope.drat")))
    assert res_no_drat.outcome is SolverOutcomeStatus.REJECTED

    res_no_cad = _run_plugin(
        SatLratKernelConfig(),
        which_fn=lambda b: None if b == "cadical" else f"/bin/{b}",
    )
    assert res_no_cad.outcome is SolverOutcomeStatus.ERROR and "cadical" in res_no_cad.detail

    assert (
        _run_plugin(
            SatLratKernelConfig(),
            run_cmd_fn=lambda _c: CommandResult(124, "", "to"),
        ).outcome
        is SolverOutcomeStatus.TIMEOUT
    )
    assert (
        _run_plugin(
            SatLratKernelConfig(),
            run_cmd_fn=lambda _c: CommandResult(10, "s SATISFIABLE\n", ""),
        ).outcome
        is SolverOutcomeStatus.REJECTED
    )

    drat_file = tmp_path / "in.drat"
    drat_file.write_text(TINY_DRAT, encoding="utf-8")
    res_no_dt = _run_plugin(
        SatLratKernelConfig(drat_proof_path=str(drat_file)),
        which_fn=lambda b: None if b == "drat-trim" else f"/bin/{b}",
    )
    assert res_no_dt.outcome is SolverOutcomeStatus.ERROR and "drat-trim" in res_no_dt.detail

    assert (
        _run_plugin(
            SatLratKernelConfig(drat_proof_path=str(drat_file)),
            run_cmd_fn=lambda _c: CommandResult(124, "", "to"),
        ).outcome
        is SolverOutcomeStatus.TIMEOUT
    )
    assert (
        _run_plugin(
            SatLratKernelConfig(drat_proof_path=str(drat_file)),
            run_cmd_fn=lambda _c: CommandResult(1, "s NOT VERIFIED\n", ""),
        ).outcome
        is SolverOutcomeStatus.REJECTED
    )

    def _cad_dt_ok(cmd: Sequence[str]) -> CommandResult:
        if cmd[0] == "cadical":
            Path(cmd[-1]).write_text(TINY_DRAT, encoding="utf-8")
            return CommandResult(20, "s UNSATISFIABLE\n", "")
        Path(cmd[-1]).write_text(TINY_LRAT, encoding="utf-8")
        return CommandResult(0, "s VERIFIED\n", "")

    stmt_sha = hashlib.sha256(
        render_cnf_statement_lean(1, TINY_CLAUSES, cnf_sha256=TINY_CNF_SHA).encode("utf-8")
    ).hexdigest()
    assert (
        _run_plugin(
            SatLratKernelConfig(),
            run_cmd_fn=_cad_dt_ok,
            verify_outcome=LratKernelVerifyOutcome(False, True, "to", stmt_sha, SHA_1),
        ).outcome
        is SolverOutcomeStatus.TIMEOUT
    )
    assert (
        _run_plugin(
            SatLratKernelConfig(),
            run_cmd_fn=_cad_dt_ok,
            verify_outcome=LratKernelVerifyOutcome(
                False, False, "Missing required binary 'nanoda_bin'", stmt_sha, SHA_1
            ),
        ).outcome
        is SolverOutcomeStatus.ERROR
    )
    assert (
        _run_plugin(
            SatLratKernelConfig(),
            run_cmd_fn=_cad_dt_ok,
            verify_outcome=LratKernelVerifyOutcome(False, False, "bad", stmt_sha, SHA_1),
        ).outcome
        is SolverOutcomeStatus.REJECTED
    )
    res_oom = _run_plugin(
        SatLratKernelConfig(),
        run_cmd_fn=_cad_dt_ok,
        verify_outcome=LratKernelVerifyOutcome(
            False,
            False,
            "Kernel LRAT resource limit exceeded in lean (exit=-9)",
            stmt_sha,
            SHA_1,
            lean_elab_wall_ms=1500.0,
            lean_elab_peak_rss_mb=8190.0,
            resource_exceeded=True,
            max_observed_rss_mb=8190.0,
            failed_tool="lean",
            failed_exit_code=-9,
            failed_stderr_excerpt="Killed",
        ),
    )
    assert res_oom.outcome is SolverOutcomeStatus.ERROR
    assert res_oom.trace is not None and res_oom.trace.budget_exhausted is True
    assert res_oom.artifact_hashes["resource_exceeded"] == "true"
    assert res_oom.artifact_hashes["failed_tool"] == "lean"
    assert res_oom.artifact_hashes["failed_exit_code"] == "-9"
    assert res_oom.artifact_hashes["failed_stderr_excerpt"] == "Killed"
    assert res_oom.artifact_hashes["lean_elab_wall_ms"] == "1500.0"
    assert res_oom.artifact_hashes["max_observed_rss_mb"] == "8190.0"
    assert res_oom.artifact_hashes["lrat_bytes"] == str(len(TINY_LRAT))

    lrat_file = tmp_path / "in.lrat"
    lrat_file.write_text(TINY_LRAT, encoding="utf-8")
    ok_rep = _fake_lean_report(stmt_sha=stmt_sha, proof_sha=SHA_1)
    ok_out = LratKernelVerifyOutcome(
        True, False, "ok", stmt_sha, SHA_1, 10.0, 20.0, 5.0, 3.0, 4.0, 15.0, ok_rep
    )

    def _boom(_s: Path, _d: Path) -> None:
        raise OSError("disk full")

    assert (
        _run_plugin(
            SatLratKernelConfig(lrat_proof_path=str(lrat_file)),
            verify_outcome=ok_out,
            replace_fn=_boom,
        ).outcome
        is SolverOutcomeStatus.ERROR
    )
    res_ok = _run_plugin(
        SatLratKernelConfig(),
        run_cmd_fn=_cad_dt_ok,
        verify_outcome=ok_out,
    )
    assert res_ok.outcome is SolverOutcomeStatus.VERIFIED
    assert (tmp_path / "work" / "unsat.drat").is_file()
    assert (tmp_path / "work" / "drat_trim.stdout.txt").is_file()
    assert (tmp_path / "work" / SECOND_KERNEL_LRAT_DIR / "nanoda_config.json").is_file()


def test_consumer_replay_broken_invariants_and_scope_contradictions(tmp_path: Path) -> None:
    """Exercise consumer replay refusals in verify_sat_drat_receipt / _verify_sat_lrat_receipt."""
    budget = MonotonicBudget.start(30.0)

    req, _res, rec_p = write_staged_lrat_bundle(tmp_path / "c1")
    rep1 = verify_sat_drat_receipt(rec_p, req, ClaimScope.FINITE_WITNESS, budget)
    assert not rep1.verified and "unsat_lrat" in rep1.detail and "finite_witness" in rep1.detail

    req2, _res2, rec_p2 = write_staged_lrat_bundle(
        tmp_path / "c2", receipt_kind="unsat_drat", expected_mode="unsat_lrat_kernel"
    )
    rep2 = verify_sat_drat_receipt(rec_p2, req2, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, budget)
    assert not rep2.verified and "requires unsat_lrat receipt" in rep2.detail

    req3, _res3, rec_p3 = write_staged_lrat_bundle(
        tmp_path / "c3", receipt_kind="unsat_lrat", expected_mode="unsat_drat"
    )
    rep3 = verify_sat_drat_receipt(rec_p3, req3, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, budget)
    assert not rep3.verified and "incompatible with expected_mode" in rep3.detail

    req4, _res4, rec_p4 = write_staged_lrat_bundle(tmp_path / "c4", expected_cnf_sha="0" * 64)
    rep4 = verify_sat_drat_receipt(rec_p4, req4, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, budget)
    assert not rep4.verified and "expected_cnf_sha256" in rep4.detail

    req5, _res5, rec_p5 = write_staged_lrat_bundle(tmp_path / "c5")
    pr5 = PreservedReceipt.model_validate_json(rec_p5.read_text(encoding="utf-8")).model_copy(
        update={"proof_sha256": None}
    )
    rec_p5.write_text(pr5.model_dump_json(), encoding="utf-8")
    rep5 = verify_sat_drat_receipt(rec_p5, req5, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, budget)
    assert not rep5.verified

    for tamper in (
        "lrat",
        "kr_sha",
        "kr_meta",
        "stmt_sha",
        "stmt_file",
        "proof_file",
        "rep_file",
        "rep_uncert",
        "kr_dual_drift",
        "sk_export",
        "sk_config",
        "sk_stdout",
        "sk_empty_digest",
        "drat_file",
        "dt_file",
        "dt_marker",
    ):
        w = tmp_path / f"t_{tamper}"
        req_t, _res_t, rec_t = write_staged_lrat_bundle(
            w,
            certified_report=(tamper != "rep_uncert"),
            drat_trim_stdout=("s NOT VERIFIED\n" if tamper == "dt_marker" else "s VERIFIED\n"),
        )
        if tamper == "lrat":
            (w / "unsat.lrat").write_text("tampered\n", encoding="utf-8")
        elif tamper == "kr_sha":
            (w / "lrat_kernel_receipt.json").write_text("{}\n", encoding="utf-8")
        elif tamper in {"kr_meta", "stmt_sha"}:
            kr_o = SatLratKernelReceipt.model_validate_json(
                (w / "lrat_kernel_receipt.json").read_text(encoding="utf-8")
            )
            upd = (
                {"problem_key": "other:1"}
                if tamper == "kr_meta"
                else {"lean_statement_sha256": "0" * 64}
            )
            kr_o = kr_o.model_copy(update=upd)
            (w / "lrat_kernel_receipt.json").write_text(kr_o.model_dump_json(), encoding="utf-8")
            pr_o = PreservedReceipt.model_validate_json(
                rec_t.read_text(encoding="utf-8")
            ).model_copy(
                update={"checker_stdout_sha256": compute_sha256(w / "lrat_kernel_receipt.json")}
            )
            rec_t.write_text(pr_o.model_dump_json(), encoding="utf-8")
        elif tamper == "stmt_file":
            (w / f"{STATEMENT_MODULE}.lean").write_text("tampered\n", encoding="utf-8")
        elif tamper == "proof_file":
            (w / f"{PROOF_MODULE}.lean").write_text("tampered\n", encoding="utf-8")
        elif tamper == "rep_file":
            (w / "lrat_lean_verification_report.json").write_text("{}\n", encoding="utf-8")
        elif tamper == "rep_uncert":
            raw_kr = json.loads((w / "lrat_kernel_receipt.json").read_text(encoding="utf-8"))
            raw_kr["verified"] = True
            raw_kr["dual_kernel_certified"] = True
            dk = raw_kr["dual_kernel_receipt"]
            dk["primary_lean_passed"] = True
            dk["stock_replay_passed"] = True
            dk["all_owned_expr_passed"] = True
            dk["second_kernel_status"] = "PASS"
            dk["dual_kernel_certified"] = True
            (w / "lrat_kernel_receipt.json").write_text(json.dumps(raw_kr), encoding="utf-8")
            pr_o = PreservedReceipt.model_validate_json(
                rec_t.read_text(encoding="utf-8")
            ).model_copy(
                update={"checker_stdout_sha256": compute_sha256(w / "lrat_kernel_receipt.json")}
            )
            rec_t.write_text(pr_o.model_dump_json(), encoding="utf-8")
        elif tamper == "kr_dual_drift":
            kr_o = SatLratKernelReceipt.model_validate_json(
                (w / "lrat_kernel_receipt.json").read_text(encoding="utf-8")
            )
            drifted_dual = kr_o.dual_kernel_receipt.model_copy(
                update={"second_kernel_detail": "drifted"}
            )
            kr_o = kr_o.model_copy(update={"dual_kernel_receipt": drifted_dual})
            (w / "lrat_kernel_receipt.json").write_text(kr_o.model_dump_json(), encoding="utf-8")
            pr_o = PreservedReceipt.model_validate_json(
                rec_t.read_text(encoding="utf-8")
            ).model_copy(
                update={"checker_stdout_sha256": compute_sha256(w / "lrat_kernel_receipt.json")}
            )
            rec_t.write_text(pr_o.model_dump_json(), encoding="utf-8")
        elif tamper == "sk_export":
            (w / SECOND_KERNEL_LRAT_DIR / "_TargetExport.ndjson").write_text(
                '{"meta":{"tampered":true}}\n', encoding="utf-8"
            )
        elif tamper == "sk_config":
            (w / SECOND_KERNEL_LRAT_DIR / "nanoda_config.json").write_text(
                '{"tampered":true}\n', encoding="utf-8"
            )
        elif tamper == "sk_stdout":
            (w / SECOND_KERNEL_LRAT_DIR / "nanoda.stdout.txt").write_text(
                "tampered\n", encoding="utf-8"
            )
        elif tamper == "sk_empty_digest":
            rep_o = SharedLeanVerificationReport.model_validate_json(
                (w / "lrat_lean_verification_report.json").read_text(encoding="utf-8")
            )
            assert rep_o.dual_kernel_receipt is not None
            empty_dual = rep_o.dual_kernel_receipt.model_copy(update={"export_ndjson_sha256": None})
            rep_o = rep_o.model_copy(update={"dual_kernel_receipt": empty_dual})
            (w / "lrat_lean_verification_report.json").write_text(
                rep_o.model_dump_json(), encoding="utf-8"
            )
            kr_o = SatLratKernelReceipt.model_validate_json(
                (w / "lrat_kernel_receipt.json").read_text(encoding="utf-8")
            ).model_copy(
                update={
                    "lean_report_sha256": compute_sha256(w / "lrat_lean_verification_report.json"),
                    "dual_kernel_receipt": empty_dual,
                }
            )
            (w / "lrat_kernel_receipt.json").write_text(kr_o.model_dump_json(), encoding="utf-8")
            pr_o = PreservedReceipt.model_validate_json(
                rec_t.read_text(encoding="utf-8")
            ).model_copy(
                update={"checker_stdout_sha256": compute_sha256(w / "lrat_kernel_receipt.json")}
            )
            rec_t.write_text(pr_o.model_dump_json(), encoding="utf-8")
        elif tamper == "drat_file":
            (w / "unsat.drat").unlink()
        elif tamper == "dt_file":
            (w / "drat_trim.stdout.txt").unlink()
        rep_t = verify_sat_drat_receipt(
            rec_t, req_t, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, budget
        )
        assert not rep_t.verified and not rep_t.timed_out, f"Expected refusal for {tamper}"

    req_ok, _res_ok, rec_ok = write_staged_lrat_bundle(tmp_path / "ok_nodrat", with_drat=False)
    for outcome, exp_status in (
        (LratKernelVerifyOutcome(False, True, "to", SHA_1, SHA_2), "timeout"),
        (
            LratKernelVerifyOutcome(False, False, "oom", SHA_1, SHA_2, resource_exceeded=True),
            "resource_limit",
        ),
        (
            LratKernelVerifyOutcome(False, False, "crash", SHA_1, SHA_2, tool_crashed=True),
            "error",
        ),
        (LratKernelVerifyOutcome(False, False, "rej", SHA_1, SHA_2), "rejected"),
        (LratKernelVerifyOutcome(True, False, "verified", SHA_1, SHA_2), "verified"),
    ):
        with patch(
            "math_engine.solvers.receipt_verify_formal.verify_lrat_kernel_bundle",
            return_value=outcome,
        ):
            got = verify_sat_drat_receipt(
                rec_ok, req_ok, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, budget
            )
            assert got.status == exp_status

    req_drat_ok, _res_drat_ok, rec_drat_ok = write_staged_lrat_bundle(
        tmp_path / "ok_drat", with_drat=True
    )
    with patch(
        "math_engine.solvers.receipt_verify_formal.verify_lrat_kernel_bundle",
        return_value=LratKernelVerifyOutcome(True, False, "verified", SHA_1, SHA_2),
    ):
        got_d = verify_sat_drat_receipt(
            rec_drat_ok, req_drat_ok, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, budget
        )
        assert got_d.verified and not got_d.timed_out
