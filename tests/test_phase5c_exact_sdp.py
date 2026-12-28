"""Phase 5C tests: grounded exact FLINT rational PSD + Flag-Algebra/SOS certifier."""

from __future__ import annotations

import os
from pathlib import Path

import flint
import pytest

from math_engine.adapters.verifiers import preserve_exact_witness_receipt
from math_engine.catalog.models import SolverFamily
from math_engine.cli import main as cli_main
from math_engine.solvers import (
    ClaimScope,
    ExactRational,
    ExactRationalSdpSolverPlugin,
    ExactSdpFlagCertificateArtifact,
    ExactSdpFlagProblem,
    MonotonicBudget,
    ReceiptReplayOutcome,
    SdpGramBlockSpec,
    SdpLinearConstraintSpec,
    SdpModelKind,
    SolverInput,
    SolverOutcomeStatus,
    build_default_solver_registry,
    compute_sdp_problem_sha256,
    evaluate_exact_sdp_problem,
    verify_exact_rational_psd,
    verify_exact_sdp_certificate,
    verify_receipt_for_request_budgeted,
    verify_sdp_receipt_on_disk,
)
from math_engine.solvers.exact_sdp_cert import _evaluate_problem_bounded
from math_engine.solvers.receipt_verify import dispatch_replay_mode
from math_engine.solvers.receipt_verify_phase5c import verify_sdp_receipt
from tests.mantel_fixture import load_mantel_flag_algebra_problem


def _q(num: int, den: int = 1) -> ExactRational:
    return ExactRational(num=num, den=den)


def _quad_form(
    matrix: tuple[tuple[ExactRational, ...], ...], witness: tuple[ExactRational, ...]
) -> flint.fmpq:
    n = len(witness)
    total = flint.fmpq(0)
    for i in range(n):
        for j in range(n):
            total += witness[i].to_fmpq() * matrix[i][j].to_fmpq() * witness[j].to_fmpq()
    return total


def _grounded_finite_sos_problem() -> ExactSdpFlagProblem:
    # Grounded 2-point finite SOS problem over x_0=(1, 0), x_1=(0, 1):
    # obj(x_h) = 0, bound = 1, Q = I_2 -> x_h^T Q x_h = 1, plus grounded constraint 1 - x0 - x1 == 0
    # and grounded inequality 2 - x0 - x1 >= 0 with multiplier 0.
    return ExactSdpFlagProblem(
        model_kind=SdpModelKind.FINITE_SOS_QUADRATIC_BOUND,
        problem_title="Grounded 2-point finite quadratic SOS bound",
        basis_labels=("e0", "e1"),
        basis_points=((_q(1), _q(0)), (_q(0), _q(1))),
        objective_values=(_q(0), _q(0)),
        target_upper_bound=_q(1),
        gram_blocks=(
            SdpGramBlockSpec(
                block_id="identity",
                gram_matrix=((_q(1), _q(0)), (_q(0), _q(1))),
                basis_projections=(
                    ((_q(1), _q(0)), (_q(0), _q(0))),
                    ((_q(0), _q(0)), (_q(0), _q(1))),
                ),
            ),
        ),
        linear_constraints=(
            SdpLinearConstraintSpec(
                constraint_id="simplex_eq",
                multiplier=_q(1),
                nonnegative_multiplier=False,
                coeffs=(_q(1), _q(1)),
                rhs=_q(1),
                evaluations=(_q(0), _q(0)),
            ),
            SdpLinearConstraintSpec(
                constraint_id="box_ineq",
                multiplier=_q(0),
                nonnegative_multiplier=True,
                coeffs=(_q(1), _q(1)),
                rhs=_q(2),
                evaluations=(_q(1), _q(1)),
            ),
        ),
        reduction_note="Exact finite point-set SOS verification on {e0, e1}.",
        requested_claim_scope=ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
    )


def test_exact_rational_psd_all_matrix_classes() -> None:
    pd_mat = ((_q(2), _q(0), _q(1)), (_q(0), _q(3), _q(0)), (_q(1), _q(0), _q(2)))
    v_pd = verify_exact_rational_psd(pd_mat)
    assert v_pd.is_psd is True and v_pd.rank == 3 and v_pd.negative_witness is None

    mantel_q = ((_q(1, 2), _q(-1, 2)), (_q(-1, 2), _q(1, 2)))
    assert verify_exact_rational_psd(mantel_q).rank == 1

    swapped = ((_q(0), _q(0), _q(0)), (_q(0), _q(1), _q(-1)), (_q(0), _q(-1), _q(1)))
    assert verify_exact_rational_psd(swapped).rank == 1

    neg_diag = ((_q(-1, 3), _q(0)), (_q(0), _q(2)))
    v_nd = verify_exact_rational_psd(neg_diag)
    assert not v_nd.is_psd and v_nd.negative_witness is not None
    assert _quad_form(neg_diag, v_nd.negative_witness) < flint.fmpq(0)

    indef = ((_q(1), _q(2)), (_q(2), _q(1)))
    v_in = verify_exact_rational_psd(indef)
    assert not v_in.is_psd and v_in.negative_witness is not None
    assert _quad_form(indef, v_in.negative_witness) < flint.fmpq(0)

    for off in (_q(1, 2), _q(-3, 4)):
        z_off = ((_q(0), off), (off, _q(0)))
        v_zo = verify_exact_rational_psd(z_off)
        assert not v_zo.is_psd and v_zo.negative_witness is not None
        assert _quad_form(z_off, v_zo.negative_witness) < flint.fmpq(0)

    assert not verify_exact_rational_psd(()).is_psd
    assert not verify_exact_rational_psd(((_q(1), _q(0)), (_q(0),))).is_psd
    assert not verify_exact_rational_psd(((_q(1), _q(2)), (_q(3), _q(1)))).is_psd


def test_mantel_and_finite_sos_grounded_certification_cli_and_rollback(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    prob = load_mantel_flag_algebra_problem()
    assert prob.requested_claim_scope is ClaimScope.REDUCTION
    ok, ranks, slacks, detail = evaluate_exact_sdp_problem(prob)
    assert ok, detail
    assert ranks == (1,) and slacks == (_q(0), _q(1, 3), _q(0))

    finite_prob = _grounded_finite_sos_problem()
    ok_f, ranks_f, slacks_f, _ = evaluate_exact_sdp_problem(finite_prob)
    assert ok_f and ranks_f == (2,) and slacks_f == (_q(0), _q(0))

    # Real outer CLI solve (consumer replay is mandatory)
    payload_file = tmp_path / "mantel_sdp.json"
    payload_file.write_text(prob.model_dump_json(indent=2), encoding="utf-8")
    out_dir = tmp_path / "solve_sdp"
    rc = cli_main(
        [
            "solve", "--solver", "exact_rational_sdp_cert", "--problem-key", "mantel-3v",
            "--payload", str(payload_file), "--work-dir", str(out_dir),
            "--out", str(tmp_path / "sdp_result.json"),
        ]
    )
    assert rc == 0 and "SOLVE_DONE" in capsys.readouterr().out

    cert_file = out_dir / "exact_sdp_certificate.json"
    assert dispatch_replay_mode("exact_sdp", str(cert_file), str(payload_file))[0]

    # Plugin direct + canonical verify_receipt_for_request_budgeted
    req = SolverInput(
        run_id="run-phase5c-sdp", problem_key="mantel-3v", statement_summary="Mantel 3v",
        work_dir=str(tmp_path / "direct"), head_sha="b" * 40, payload_json=prob.model_dump_json(),
        timeout_seconds=30.0, max_memory_mb=1024,
    )
    res = ExactRationalSdpSolverPlugin().solve(req)
    assert res.outcome is SolverOutcomeStatus.VERIFIED
    outcome_r = verify_receipt_for_request_budgeted(
        res,
        req=req,
        expected_solver_id="exact_rational_sdp_cert",
        expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
    )
    assert outcome_r.verified, outcome_r.detail

    # Atomic publish mid-publication rollback preserves pre-existing sentinel
    rb_dir = tmp_path / "rb_sdp"
    rb_dir.mkdir()
    sentinel = rb_dir / "solver_input_payload.json"
    sentinel.write_text("prior-sdp-sentinel\n", encoding="utf-8")
    calls = [0]

    def _boom_second(src: Path, dst: Path) -> None:
        calls[0] += 1
        if calls[0] == 2:
            raise OSError("simulated sdp disk full")
        os.replace(src, dst)

    with pytest.raises(OSError, match="simulated sdp disk full"):
        ExactRationalSdpSolverPlugin(replace_fn=_boom_second).solve(
            req.model_copy(update={"work_dir": str(rb_dir)})
        )
    assert sentinel.read_text(encoding="utf-8") == "prior-sdp-sentinel\n"
    assert "exact_rational_sdp_cert" in {
        s.solver_id for s in build_default_solver_registry().specs()
    }


def test_sdp_grounded_rejections_budget_edges_and_forged_receipts(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    prob = load_mantel_flag_algebra_problem()
    fprob = _grounded_finite_sos_problem()
    plugin = ExactRationalSdpSolverPlugin()

    # Budget exhaustion paths (pre-check, bounded eval, replay) + subprocess error
    expired = MonotonicBudget(started_monotonic=0.0, budget_seconds=0.001)
    req = SolverInput(
        run_id="r",
        problem_key="k",
        statement_summary="s",
        work_dir=str(tmp_path / "exp"),
        head_sha="b" * 40,
        payload_json=prob.model_dump_json(),
        timeout_seconds=10.0,
        max_memory_mb=512,
    )
    assert plugin.solve(req, budget=expired).outcome is SolverOutcomeStatus.TIMEOUT
    assert _evaluate_problem_bounded(tmp_path / "none.json", expired, 512)[1] is True
    bad_json = tmp_path / "bad_prob.json"
    bad_json.write_text("{bad", encoding="utf-8")
    assert not _evaluate_problem_bounded(bad_json, MonotonicBudget.start(5.0), 512)[0]
    p_file = tmp_path / "p_valid.json"
    p_file.write_text(prob.model_dump_json(), encoding="utf-8")
    assert _evaluate_problem_bounded(p_file, MonotonicBudget.start(0.0001), 512)[1] is True

    # Simulate timeout inside eval & replay via monkeypatch
    monkeypatch.setattr(
        "math_engine.solvers.exact_sdp_cert._evaluate_problem_bounded",
        lambda *_a, **_kw: (False, True, (), (), "eval timeout"),
    )
    assert plugin.solve(req).outcome is SolverOutcomeStatus.TIMEOUT
    monkeypatch.undo()
    monkeypatch.setattr(
        "math_engine.solvers.exact_sdp_cert.run_bounded_replay",
        lambda *_a, **_kw: ReceiptReplayOutcome.timeout("replay timeout"),
    )
    assert plugin.solve(req).outcome is SolverOutcomeStatus.TIMEOUT
    monkeypatch.undo()

    # Grounded semantic rejections across both model kinds
    invalid_probs = (
        prob.model_copy(update={"requested_claim_scope": ClaimScope.COMPLETE_THEOREM}),
        prob.model_copy(update={"requested_claim_scope": ClaimScope.CERTIFIED_FINITE_OBSTRUCTION}),
        prob.model_copy(update={"objective_values": (_q(0), _q(1, 3))}),
        prob.model_copy(update={"objective_values": (_q(0), _q(1, 2), _q(2, 3))}),
        prob.model_copy(update={"linear_constraints": (fprob.linear_constraints[0],)}),
        prob.model_copy(update={"gram_blocks": (prob.gram_blocks[0], prob.gram_blocks[0])}),
        prob.model_copy(
            update={
                "gram_blocks": (
                    SdpGramBlockSpec(
                        block_id="bad_proj",
                        gram_matrix=prob.gram_blocks[0].gram_matrix,
                        basis_projections=(
                            ((_q(1), _q(0)), (_q(0), _q(0))),
                            ((_q(0), _q(0)), (_q(0), _q(0))),
                            ((_q(0), _q(0)), (_q(0), _q(0))),
                        ),
                    ),
                )
            }
        ),
        prob.model_copy(
            update={
                "gram_blocks": (
                    SdpGramBlockSpec(
                        block_id="non_psd",
                        gram_matrix=((_q(1, 2), _q(-1)), (_q(-1), _q(1, 2))),
                        basis_projections=prob.gram_blocks[0].basis_projections,
                    ),
                )
            }
        ),
        prob.model_copy(
            update={
                "gram_blocks": (
                    SdpGramBlockSpec(
                        block_id="wrong_gram_dim",
                        gram_matrix=((_q(1),),),
                        basis_projections=prob.gram_blocks[0].basis_projections,
                    ),
                )
            }
        ),
        prob.model_copy(update={"target_upper_bound": _q(49, 100)}),
        fprob.model_copy(update={"basis_points": ((_q(1), _q(0)),)}),
        fprob.model_copy(update={"basis_points": ((_q(1), _q(0)), (_q(1),))}),
        fprob.model_copy(
            update={
                "gram_blocks": (
                    SdpGramBlockSpec(
                        block_id="wrong_outer",
                        gram_matrix=((_q(1), _q(0)), (_q(0), _q(1))),
                        basis_projections=(
                            ((_q(-1), _q(0)), (_q(0), _q(0))),
                            ((_q(0), _q(0)), (_q(0), _q(1))),
                        ),
                    ),
                )
            }
        ),
        fprob.model_copy(
            update={
                "linear_constraints": (
                    SdpLinearConstraintSpec(
                        constraint_id="bad_coeffs_len", multiplier=_q(1),
                        coeffs=(_q(1),), rhs=_q(1), evaluations=(_q(0), _q(0)),
                    ),
                )
            }
        ),
        fprob.model_copy(
            update={
                "linear_constraints": (
                    SdpLinearConstraintSpec(
                        constraint_id="bad_eval_len", multiplier=_q(1),
                        coeffs=(_q(1), _q(1)), rhs=_q(1), evaluations=(_q(0),),
                    ),
                )
            }
        ),
        fprob.model_copy(
            update={
                "linear_constraints": (
                    SdpLinearConstraintSpec(
                        constraint_id="neg_mult", multiplier=_q(-1), nonnegative_multiplier=True,
                        coeffs=(_q(1), _q(1)), rhs=_q(2), evaluations=(_q(1), _q(1)),
                    ),
                )
            }
        ),
        fprob.model_copy(
            update={
                "linear_constraints": (
                    SdpLinearConstraintSpec(
                        constraint_id="lying_eval", multiplier=_q(1), nonnegative_multiplier=True,
                        coeffs=(_q(1), _q(1)), rhs=_q(2), evaluations=(_q(-1), _q(-1)),
                    ),
                )
            }
        ),
        fprob.model_copy(
            update={
                "linear_constraints": (
                    SdpLinearConstraintSpec(
                        constraint_id="violated_ineq",
                        multiplier=_q(1),
                        nonnegative_multiplier=True,
                        coeffs=(_q(1), _q(1)),
                        rhs=_q(0),
                        evaluations=(_q(-1), _q(-1)),
                    ),
                )
            }
        ),
        fprob.model_copy(
            update={
                "linear_constraints": (
                    SdpLinearConstraintSpec(
                        constraint_id="nonzero_eq",
                        multiplier=_q(1),
                        nonnegative_multiplier=False,
                        coeffs=(_q(1), _q(1)),
                        rhs=_q(2),
                        evaluations=(_q(1), _q(1)),
                    ),
                )
            }
        ),
    )
    for idx, ip in enumerate(invalid_probs):
        assert not evaluate_exact_sdp_problem(ip)[0], f"Invalid SDP problem {idx} passed"

    rej_req = req.model_copy(update={"payload_json": invalid_probs[0].model_dump_json()})
    assert plugin.solve(rej_req).outcome is SolverOutcomeStatus.REJECTED

    # Forged certificate artifacts rejected at disk consumer & CLI
    good_art = ExactSdpFlagCertificateArtifact(
        problem_key="mantel", problem=prob, block_ranks=(1,), slacks=(_q(0), _q(1, 3), _q(0)),
        certificate_sha256=compute_sdp_problem_sha256(prob), claim_scope=ClaimScope.REDUCTION,
    )
    payload_file = tmp_path / "prob.json"
    payload_file.write_text(prob.model_dump_json(indent=2), encoding="utf-8")
    for idx, fc in enumerate(
        (
            good_art.model_copy(update={"claim_scope": ClaimScope.COMPLETE_THEOREM}),
            good_art.model_copy(update={"claim_scope": ClaimScope.CERTIFIED_FINITE_OBSTRUCTION}),
            good_art.model_copy(update={"certificate_sha256": "0" * 64}),
            good_art.model_copy(update={"block_ranks": (2,)}),
            good_art.model_copy(update={"slacks": (_q(0), _q(0), _q(0))}),
        )
    ):
        fp = tmp_path / f"forged_sdp_{idx}.json"
        fp.write_text(fc.model_dump_json(indent=2), encoding="utf-8")
        assert not verify_sdp_receipt_on_disk(str(fp), str(payload_file))[0]

    bad_prob_art = ExactSdpFlagCertificateArtifact(
        problem_key="mantel",
        problem=invalid_probs[9],
        block_ranks=(1,),
        slacks=(_q(0), _q(1, 3), _q(0)),
        certificate_sha256=compute_sdp_problem_sha256(invalid_probs[9]),
        claim_scope=ClaimScope.REDUCTION,
    )
    assert not verify_exact_sdp_certificate(bad_prob_art)[0]
    assert not verify_exact_sdp_certificate(good_art, invalid_probs[9])[0]
    assert not verify_sdp_receipt_on_disk(
        str(tmp_path / "forged_sdp_3.json"), str(payload_file)
    )[0]
    assert not verify_sdp_receipt_on_disk(str(tmp_path / "missing.json"), str(payload_file))[0]
    assert not verify_sdp_receipt_on_disk(
        str(tmp_path / "forged_sdp_0.json"), str(tmp_path / "missing.json")
    )[0]
    assert not verify_sdp_receipt_on_disk(str(bad_json), str(payload_file))[0]

    # Receipt worker branches
    w_dir = tmp_path / "worker"
    w_dir.mkdir()
    w_req = req.model_copy(update={"problem_key": "mantel", "work_dir": str(w_dir)})
    cert_f = w_dir / "exact_sdp_certificate.json"
    cert_f.write_text(good_art.model_dump_json(), encoding="utf-8")
    rec_f = w_dir / "receipt.json"
    preserve_exact_witness_receipt(
        run_id="r",
        problem_id="mantel",
        head_sha="b" * 40,
        artifact_path=cert_f,
        independent_verifier=lambda _p: (True, "ok"),
        out_receipt_path=rec_f,
    )
    b5 = MonotonicBudget.start(5.0)
    assert not verify_sdp_receipt(rec_f, w_req, ClaimScope.COMPLETE_THEOREM, b5).verified
    other_req = w_req.model_copy(update={"problem_key": "other"})
    assert not verify_sdp_receipt(rec_f, other_req, ClaimScope.REDUCTION, b5).verified
    assert not verify_sdp_receipt(
        rec_f, w_req, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION, b5
    ).verified
    cert_f.unlink()
    assert not verify_sdp_receipt(rec_f, w_req, ClaimScope.REDUCTION, b5).verified
    cert_f.write_text(
        good_art.model_copy(update={"problem_key": "other"}).model_dump_json(), encoding="utf-8"
    )
    preserve_exact_witness_receipt(
        run_id="r",
        problem_id="mantel",
        head_sha="b" * 40,
        artifact_path=cert_f,
        independent_verifier=lambda _p: (True, "ok"),
        out_receipt_path=rec_f,
    )
    assert not verify_sdp_receipt(rec_f, w_req, ClaimScope.REDUCTION, b5).verified
