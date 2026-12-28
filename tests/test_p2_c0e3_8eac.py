"""Independent bounded-box semantics and retained-certificate controls."""

from __future__ import annotations

import errno
import hashlib
import itertools
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

import math_engine.solvers.receipt_verify_workers as rv_workers
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.batch_encodings import encode_dissociated_positive_box_cnf
from math_engine.brain.state import DualKernelReceipt
from math_engine.catalog.models import SolverFamily
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverCapability,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    compute_payload_sha256,
)
from math_engine.solvers.native_runner import NativeSearchSpec, NativeWitnessPayload
from math_engine.solvers.receipt_verify import (
    dispatch_replay_mode,
    verify_receipt_for_request_budgeted,
)
from math_engine.solvers.receipt_verify_exact import (
    verify_native_receipt,
    verify_symbolic_receipt,
)
from math_engine.solvers.receipt_verify_formal import (
    verify_sat_drat_receipt,
    verify_sat_model_on_disk,
)
from math_engine.solvers.registration import (
    ReceiptReplay,
    ReceiptReplayOutcome,
    SolverRegistration,
    SolverRegistry,
)
from math_engine.solvers.registry import build_default_solver_registry
from math_engine.solvers.sat_drat import SatProblemSpec, format_dimacs_cnf
from math_engine.solvers.sat_lrat_models import SatLratKernelConfig, SatLratKernelReceipt
from math_engine.solvers.sat_lrat_parse import (
    SECOND_KERNEL_LRAT_DIR,
    STATEMENT_MODULE,
    render_cnf_statement_lean,
)
from math_engine.solvers.symbolic_elim import SymbolicElimProblem, UnivariatePolySpec


def _spec(u_max: int, n_min: int) -> SatProblemSpec:
    cnf = encode_dissociated_positive_box_cnf(u_max, n_min)
    return SatProblemSpec(
        num_vars=cnf.num_vars, base_clauses=cnf.base_clauses,
        symmetry_clauses=(), symmetry_justification=cnf.symmetry_justification,
        encoding_bridge_note=cnf.encoding_bridge_note, require_image_digest=True,
    )


@pytest.mark.parametrize("failure", ["missing", "mismatch"])
def test_rejected_cli_rerun_preserves_verified_bundle(tmp_path: Path, failure: str) -> None:
    """A refused image cannot overwrite an existing, genuinely replayed certificate."""
    payload = tmp_path / "request.json"
    payload.write_text(_spec(25, 8).model_dump_json())
    work = tmp_path / "bundle"
    out = tmp_path / "result.json"
    command = [
        sys.executable, "-m", "math_engine", "solve", "--solver", "sat_drat_symmetry",
        "--problem-key", "erdos:963", "--payload", str(payload),
        "--work-dir", str(work), "--out", str(out),
    ]
    base_digest = os.environ.get("ERDOS_IMAGE_DIGEST", "sha256:" + "a" * 64)
    first_env = {**os.environ, "ERDOS_IMAGE_DIGEST": base_digest}
    first = subprocess.run(
        command, capture_output=True, text=True, timeout=45, check=False, env=first_env
    )
    assert first.returncode == 0, first.stdout + first.stderr
    result = SolverResult.model_validate_json(out.read_text())
    assert result.outcome is SolverOutcomeStatus.VERIFIED and result.independently_verified
    before = {p.name: p.read_bytes() for p in work.iterdir() if p.is_file()}
    assert {"problem.cnf", "unsat.drat", "drat_trim.stdout.txt",
            "sat_verified_receipt.json", "solver_input_payload.json"} <= before.keys()

    next_spec = _spec(4, 3)
    env = dict(first_env)
    if failure == "missing":
        env.pop("ERDOS_IMAGE_DIGEST", None)
    else:
        wrong = "sha256:" + ("0" if base_digest != "sha256:" + "0" * 64
                              else "1") * 64
        next_spec = next_spec.model_copy(update={"expected_image_digest": wrong})
    payload.write_text(next_spec.model_dump_json())
    second = subprocess.run(
        command, env=env, capture_output=True, text=True, timeout=45, check=False,
    )
    refused = SolverResult.model_validate_json(out.read_text())
    assert second.returncode != 0 and refused.outcome is SolverOutcomeStatus.REJECTED
    assert "DIGEST" in refused.detail, refused.detail
    changed = [name for name, data in before.items() if (work / name).read_bytes() != data]
    assert not changed, f"Digest rejection changed verified artifacts: {changed}"


def test_each_small_box_assignment_matches_subset_sum_oracle(tmp_path: Path) -> None:
    """Project auxiliary-variable SAT models onto every subset, not just global SAT status."""
    for u_max in range(3, 7):
        spec = _spec(u_max, 3)
        for bits in itertools.product((False, True), repeat=u_max):
            selected = tuple(i + 1 for i, bit in enumerate(bits) if bit)
            expected = len(selected) >= 3 and all(
                len({sum(t) for r in range(4) for t in itertools.combinations(triple, r)}) < 8
                for triple in itertools.combinations(selected, 3)
            )
            fixed = tuple(((i + 1) if bit else -(i + 1),) for i, bit in enumerate(bits))
            path = tmp_path / "fixed.cnf"
            path.write_text(format_dimacs_cnf(spec.num_vars, spec.base_clauses + fixed))
            run = subprocess.run(
                ["cadical", str(path)], capture_output=True, timeout=5, check=False,
            )
            assert run.returncode in (10, 20), run.stderr
            assert (run.returncode == 10) == expected, (u_max, selected)


def test_receipt_verify_refusal_and_error_classification_boundaries(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Exercise receipt_verify, exact/formal/worker refusal paths, and OSError retention."""
    hex_a = "a" * 64
    head = "1" * 40
    ok_d, msg_d = dispatch_replay_mode("no_such_replay_mode", "a", "b")
    assert ok_d is False and "Unknown replay mode" in msg_d

    # receipt_verify_workers: memory_error and errno JSON responses
    monkeypatch.setattr(
        rv_workers,
        "_run_process_group_bounded_detailed",
        lambda *_a, **_kw: (0, b'{"memory_error": true, "msg": "oom"}', b"", False),
    )
    out_mem = rv_workers.run_bounded_replay(
        "sat_model", tmp_path / "a", tmp_path / "b", MonotonicBudget.start(5.0), 512
    )
    assert out_mem.status == "resource_limit"
    monkeypatch.setattr(
        rv_workers,
        "_run_process_group_bounded_detailed",
        lambda *_a, **_kw: (0, b'{"errno": 5, "msg": "io"}', b"", False),
    )
    out_io = rv_workers.run_bounded_replay(
        "sat_model", tmp_path / "a", tmp_path / "b", MonotonicBudget.start(5.0), 512
    )
    assert out_io.status == "error"

    # receipt_verify: family mismatch, MemoryError, OSError from replay.verify
    payload_str = "{}"
    pay_sha = compute_payload_sha256(payload_str)
    rec_f = tmp_path / "rec.json"
    rec_f.write_text("{}", encoding="utf-8")
    (tmp_path / "solver_input_payload.json").write_text(payload_str, encoding="utf-8")
    rec_sha = hashlib.sha256(rec_f.read_bytes()).hexdigest()
    req_base = SolverInput(
        run_id="r1",
        head_sha=head,
        problem_key="p1",
        statement_summary="s",
        work_dir=str(tmp_path),
        payload_json=payload_str,
        timeout_seconds=10.0,
    )
    res_base = SolverResult(
        run_id="r1",
        problem_key="p1",
        solver_id="sat_drat_symmetry",
        family=SolverFamily.FINITE_COUNTEREXAMPLE,
        capability=SolverCapability.CERTIFIER,
        outcome=SolverOutcomeStatus.VERIFIED,
        claim_scope=ClaimScope.FINITE_WITNESS,
        producer_claimed_hit=True,
        independently_verified=True,
        head_sha=head,
        payload_sha256=pay_sha,
        verified_receipt_path=str(rec_f),
        receipt_sha256=rec_sha,
        detail="ok",
    )
    out_fam = verify_receipt_for_request_budgeted(
        res_base,
        req=req_base,
        expected_solver_id="sat_drat_symmetry",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    )
    assert out_fam.status == "rejected"

    def _raise_mem(*_a: object) -> ReceiptReplayOutcome:
        raise MemoryError("oom")

    def _raise_os(*_a: object) -> ReceiptReplayOutcome:
        raise OSError(errno.EIO, "io")

    base_reg = build_default_solver_registry()
    sat_plugin = base_reg.get("sat_drat_symmetry")
    for fn, exp_status in ((_raise_mem, "resource_limit"), (_raise_os, "error")):
        reg_err = SolverRegistry()
        reg_err.register(SolverRegistration(plugin=sat_plugin, replay=ReceiptReplay(verify=fn)))
        res_sat = res_base.model_copy(update={"family": SolverFamily.SAT_DRAT_SYMMETRY})
        out_e = verify_receipt_for_request_budgeted(
            res_sat,
            req=req_base,
            expected_solver_id="sat_drat_symmetry",
            expected_family=SolverFamily.SAT_DRAT_SYMMETRY,
            registry=reg_err,
        )
        assert out_e.status == exp_status

    # receipt_verify_exact: symbolic + native missing witness / found=False
    sym_prob = SymbolicElimProblem(
        matrix_rows=((UnivariatePolySpec(coeffs=(1, 1)),),),
        required_distinct_roots=2,
        nonvanishing_coeff_note="n",
        exceptional_denominators_note="d",
        root_count_bridge_note="b",
    )
    sym_req = req_base.model_copy(update={"payload_json": sym_prob.model_dump_json()})
    sym_rec = PreservedReceipt(
        run_id="r1",
        head_sha=head,
        problem_id="p1",
        kind="exact_witness",
        verified=True,
        artifact_sha256=hex_a,
        detail="ok",
    )
    sym_rec_p = tmp_path / "sym_rec.json"
    sym_rec_p.write_text(sym_rec.model_dump_json(), encoding="utf-8")
    assert (
        verify_symbolic_receipt(
            sym_rec_p, sym_req, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, MonotonicBudget.start(5.0)
        ).status
        == "rejected"
    )

    nat_spec = NativeSearchSpec(mode="monotone_ap_perm", arg1=4, arg2="3", max_nodes=10)
    nat_req = req_base.model_copy(update={"payload_json": nat_spec.model_dump_json()})
    nat_wit_p = tmp_path / "native_witness.json"
    nat_wit = NativeWitnessPayload(mode="monotone_ap_perm", n=4, found=False, nodes=0)
    nat_wit_b = nat_wit.model_dump_json().encode("utf-8")
    nat_wit_p.write_bytes(nat_wit_b)
    nat_rec = sym_rec.model_copy(
        update={
            "artifact_sha256": hashlib.sha256(nat_wit_b).hexdigest(),
        }
    )
    nat_rec_p = tmp_path / "nat_rec.json"
    nat_rec_p.write_text(nat_rec.model_dump_json(), encoding="utf-8")
    assert (
        verify_native_receipt(
            nat_rec_p, nat_req, ClaimScope.FINITE_WITNESS, MonotonicBudget.start(5.0)
        ).status
        == "rejected"
    )

    # receipt_verify_formal: sat model, sat_lrat, sat_drat, lean_repair, equational refusals
    sat_spec = SatProblemSpec(
        num_vars=1,
        base_clauses=((1,), (-1,)),
        symmetry_justification="none",
        encoding_bridge_note="unit",
        expected_mode="unsat_lrat_kernel",
    )
    assert verify_sat_model_on_disk(tmp_path / "no_model.json", sat_spec)[0] is False
    bad_mod = tmp_path / "bad_mod.json"
    bad_mod.write_text("[]", encoding="utf-8")
    assert verify_sat_model_on_disk(bad_mod, sat_spec)[0] is False
    bad_mod.write_text(json.dumps({"assignment": {"1": "not-bool"}}), encoding="utf-8")
    assert verify_sat_model_on_disk(bad_mod, sat_spec)[0] is False

    cnf_text = format_dimacs_cnf(1, ((1,), (-1,)))
    cnf_sha = hashlib.sha256(cnf_text.encode("utf-8")).hexdigest()
    (tmp_path / "problem.cnf").write_text(cnf_text, encoding="utf-8")
    sat_req = req_base.model_copy(update={"payload_json": sat_spec.model_dump_json()})
    sat_rec_p = tmp_path / "sat_rec.json"

    def _w_sat(kind: str, *, proof_sha: str | None = None, chk_sha: str | None = None) -> None:
        r = PreservedReceipt(
            run_id="r1",
            head_sha=head,
            problem_id="p1",
            kind=kind,
            verified=True,
            artifact_sha256=cnf_sha,
            proof_sha256=proof_sha,
            checker_stdout_sha256=chk_sha,
            detail="ok",
        )
        sat_rec_p.write_text(r.model_dump_json(), encoding="utf-8")

    _w_sat("unsat_drat")
    assert (
        verify_sat_drat_receipt(
            sat_rec_p, sat_req, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, MonotonicBudget.start(5.0)
        ).status
        == "rejected"
    )
    sat_spec_drat = sat_spec.model_copy(update={"expected_mode": "unsat_drat"})
    sat_req_drat = req_base.model_copy(update={"payload_json": sat_spec_drat.model_dump_json()})
    _w_sat("unsat_lrat", proof_sha=hex_a, chk_sha=hex_a)
    assert (
        verify_sat_drat_receipt(
            sat_rec_p,
            sat_req_drat,
            ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
            MonotonicBudget.start(5.0),
        ).status
        == "rejected"
    )
    _w_sat("unsat_drat", proof_sha=None)
    assert (
        verify_sat_drat_receipt(
            sat_rec_p,
            sat_req_drat,
            ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
            MonotonicBudget.start(5.0),
        ).status
        == "rejected"
    )
    drat_p = tmp_path / "unsat.drat"
    drat_p.write_text("0\n", encoding="utf-8")
    drat_sha = hashlib.sha256(drat_p.read_bytes()).hexdigest()
    _w_sat("unsat_drat", proof_sha=drat_sha, chk_sha=None)
    assert (
        verify_sat_drat_receipt(
            sat_rec_p,
            sat_req_drat,
            ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
            MonotonicBudget.start(5.0),
        ).status
        == "rejected"
    )
    chk_p = tmp_path / "drat_trim.stdout.txt"
    chk_p.write_text("s NOT VERIFIED\n", encoding="utf-8")
    _w_sat("unsat_drat", proof_sha=drat_sha, chk_sha=hashlib.sha256(chk_p.read_bytes()).hexdigest())
    assert (
        verify_sat_drat_receipt(
            sat_rec_p,
            sat_req_drat,
            ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
            MonotonicBudget.start(5.0),
        ).status
        == "rejected"
    )

    # unsat_lrat refusal branches inside _verify_sat_lrat_receipt
    sat_spec_bad_cnf = sat_spec.model_copy(
        update={"lrat_kernel": SatLratKernelConfig(expected_cnf_sha256="b" * 64)}
    )
    _w_sat("unsat_lrat", proof_sha=None, chk_sha=None)
    assert (
        verify_sat_drat_receipt(
            sat_rec_p,
            req_base.model_copy(update={"payload_json": sat_spec_bad_cnf.model_dump_json()}),
            ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
            MonotonicBudget.start(5.0),
        ).status
        == "rejected"
    )
    assert (
        verify_sat_drat_receipt(
            sat_rec_p,
            sat_req,
            ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
            MonotonicBudget.start(5.0),
        ).status
        == "rejected"
    )
    lrat_p = tmp_path / "unsat.lrat"
    lrat_p.write_text("bad lrat\n", encoding="utf-8")
    lrat_sha = hashlib.sha256(lrat_p.read_bytes()).hexdigest()
    _w_sat("unsat_lrat", proof_sha=lrat_sha, chk_sha=hex_a)
    assert (
        verify_sat_drat_receipt(
            sat_rec_p,
            sat_req,
            ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
            MonotonicBudget.start(5.0),
        ).status
        == "rejected"
    )
    dual = DualKernelReceipt(
        statement_sha256=hex_a,
        lock_closure_sha256=hex_a,
        proof_artifact_sha256=hex_a,
        primary_lean_passed=True,
        stock_replay_passed=True,
        all_owned_expr_passed=True,
        second_kernel_status="PASS",
        second_kernel_detail="ok",
        dual_kernel_certified=True,
        retained_artifact_dir=SECOND_KERNEL_LRAT_DIR,
        config_json_sha256=hex_a,
        export_ndjson_sha256=hex_a,
        kernel_stdout_sha256=hex_a,
    )
    kr = SatLratKernelReceipt(
        run_id="r1",
        head_sha=head,
        problem_key="p1",
        cnf_sha256=cnf_sha,
        lrat_sha256=lrat_sha,
        lrat_bytes=9,
        lrat_lines=1,
        lrat_actions=1,
        proof_strategy="rup_proof_term",
        lean_statement_sha256=hex_a,
        lean_proof_sha256=hex_a,
        lean_report_sha256=hex_a,
        lean_elab_wall_ms=1.0,
        lean_elab_peak_rss_mb=1.0,
        leanchecker_wall_ms=1.0,
        lean4export_wall_ms=1.0,
        nanoda_wall_ms=1.0,
        nanoda_peak_rss_mb=1.0,
        axioms=("propext",),
        dual_kernel_certified=True,
        dual_kernel_receipt=dual,
        verified=True,
        detail="ok",
    )
    kr_p = tmp_path / "lrat_kernel_receipt.json"
    kr_b = kr.model_dump_json().encode("utf-8")
    kr_p.write_bytes(kr_b)
    _w_sat("unsat_lrat", proof_sha=lrat_sha, chk_sha=hashlib.sha256(kr_b).hexdigest())
    assert (
        verify_sat_drat_receipt(
            sat_rec_p,
            sat_req,
            ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
            MonotonicBudget.start(5.0),
        ).status
        == "rejected"
    )
    lrat_p.write_text("3 0 1 2 0\n", encoding="utf-8")
    lrat_sha2 = hashlib.sha256(lrat_p.read_bytes()).hexdigest()
    stmt_src = render_cnf_statement_lean(1, ((1,), (-1,)), cnf_sha256=cnf_sha)
    stmt_sha = hashlib.sha256(stmt_src.encode("utf-8")).hexdigest()
    (tmp_path / f"{STATEMENT_MODULE}.lean").write_text(stmt_src, encoding="utf-8")
    for kr_var in (
        kr.model_copy(update={"lrat_sha256": lrat_sha2, "proof_strategy": "custom_lean_source"}),
        kr.model_copy(update={"lrat_sha256": lrat_sha2, "lean_statement_sha256": "b" * 64}),
        kr.model_copy(update={"lrat_sha256": lrat_sha2, "lean_statement_sha256": stmt_sha}),
    ):
        b_var = kr_var.model_dump_json().encode("utf-8")
        kr_p.write_bytes(b_var)
        _w_sat("unsat_lrat", proof_sha=lrat_sha2, chk_sha=hashlib.sha256(b_var).hexdigest())
        assert (
            verify_sat_drat_receipt(
                sat_rec_p,
                sat_req,
                ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
                MonotonicBudget.start(5.0),
            ).status
            == "rejected"
        )
