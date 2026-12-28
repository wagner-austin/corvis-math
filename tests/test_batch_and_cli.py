"""Behavioral and adversarial boundary tests for result binding, host policy, and solve CLI."""

from __future__ import annotations

import subprocess
from pathlib import Path

import pytest

from math_engine.adapters.venue_registry import PriorArtClassification, VenueStatus
from math_engine.batch_encodings import (
    DOCKER_HOSTS_ENV,
    configured_docker_hosts,
    validate_docker_host,
)
from math_engine.catalog.models import (
    CatalogId,
    CatalogStatus,
    EligibilityDecision,
    EligibilityDisposition,
    PublicProblemProjection,
    RankedProblemEntry,
    SignalScore,
    SolverFamily,
)
from math_engine.cli import main as cli_main
from math_engine.encoders import build_default_encoder_registry
from math_engine.result_validation import validate_dispatched_result
from math_engine.solvers import (
    ExactLpCertificateProblem,
    ExactRational,
    ExactRationalLpSolverPlugin,
    SatDratSolverPlugin,
    SolverInput,
    SolverOutcomeStatus,
    encode_ramsey_r33_cnf,
)
from math_engine.telemetry import RunTraceSummary

HEAD_SHA = "a" * 40
HEX64 = "c" * 64


def _entry(
    rank: int,
    key: str,
    catalog_id: CatalogId = CatalogId.ERDOS_PROBLEMS,
    summary: str | None = None,
) -> RankedProblemEntry:
    proj = PublicProblemProjection(
        problem_key=key,
        catalog_id=catalog_id,
        source_id=key,
        title=f"Problem {key}",
        statement_summary=summary if summary is not None else f"Summary for {key}",
        source_url=f"https://example.test/{key}",
        catalog_status=CatalogStatus.SOURCE_OPEN,
        claimed_resolution=False,
        independently_checked_resolution=False,
        requires_semantic_readback=True,
        formalization_available=True,
        raw_body_sha256=HEX64,
    )
    elig = EligibilityDecision(
        problem_key=key,
        catalog_id=catalog_id,
        catalog_status=CatalogStatus.SOURCE_OPEN,
        claimed_resolution=False,
        independently_checked_resolution=False,
        disposition=EligibilityDisposition.ELIGIBLE_CANDIDATE,
        eligible_for_ranking=True,
        prior_art_classification=PriorArtClassification.UNCLASSIFIED,
        prior_art_coverage_status=VenueStatus.OK,
        reason="source_open",
    )
    sig = SignalScore(
        family=SolverFamily.SAT_DRAT_SYMMETRY,
        score=0.7,
        weight=0.25,
        weighted_score=0.175,
        rationale="test",
    )
    return RankedProblemEntry(
        rank=rank,
        problem=proj,
        eligibility=elig,
        total_score=0.7,
        recommended_primary_family=SolverFamily.SAT_DRAT_SYMMETRY,
        signals=(sig,),
    )


def _trace(host: str) -> RunTraceSummary:
    return RunTraceSummary(
        run_name="solve:native_cpp_combinatorial",
        host=host,
        image_digest="sha256:" + "d" * 64,
        total_wall_ms=12.5,
        total_cpu_ms=8.1,
        peak_rss_mb=32.0,
        llm_calls=0,
        total_input_tokens=0,
        total_cached_input_tokens=0,
        total_output_tokens=0,
        total_reasoning_tokens=0,
    )


def test_select_screening_job_retired_equational_and_unsupported() -> None:
    enc = build_default_encoder_registry()
    imp_entry = _entry(
        1,
        "equational_theories:Equation118_implies_Equation222",
        CatalogId.EQUATIONAL_THEORIES,
        "Does magma law Equation118 (x = y ◇ ((x ◇ y) ◇ y)) imply "
        "Equation222 (x = (y ◇ (x ◇ y)) ◇ y)? Finite magma counterexample or equational proof "
        "required.",
    )
    assert not enc.encode(imp_entry.problem).supported
    assert not enc.encode(_entry(2, "erdos:161").problem).supported


def test_adversarial_result_binding_and_receipt_verification(tmp_path: Path) -> None:
    """Adversarial regression: host/receipt/artifact tampers refuse at result validation."""
    lp_spec = ExactLpCertificateProblem(
        matrix_a=((ExactRational(num=1),),),
        rhs_b=(ExactRational(num=1),),
        obj_c=(ExactRational(num=1),),
        target_upper_bound=ExactRational(num=1),
        transfer_margin=ExactRational(num=0),
        transfer_theorem_note="unit LP",
        candidate_dual_y=(ExactRational(num=1),),
        use_highs_producer=False,
    )
    lp_work2 = tmp_path / "receipts/batch/lp2"
    lp_req2 = SolverInput(
        run_id="r2",
        head_sha=HEAD_SHA,
        problem_key="audit:lp2",
        statement_summary="lp2",
        work_dir=str(lp_work2),
        payload_json=lp_spec.model_dump_json(),
    )
    lp_res2 = ExactRationalLpSolverPlugin().solve(lp_req2)
    assert lp_res2.verified_receipt_path is not None
    # Mapped /workspace/... receipt path validates cleanly when intact
    rel_receipt = Path(lp_res2.verified_receipt_path).relative_to(tmp_path).as_posix()
    mapped_res = lp_res2.model_copy(
        update={
            "verified_receipt_path": f"/workspace/{rel_receipt}",
            "trace": _trace("worker-a"),
        }
    )
    ok_checked = validate_dispatched_result(
        mapped_res,
        req=lp_req2,
        expected_solver_id="exact_rational_lp_cert",
        expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        expected_host="worker-a",
        require_host_match=True,
        repo_root=tmp_path,
    )
    assert ok_checked.outcome is SolverOutcomeStatus.VERIFIED

    bad_host = validate_dispatched_result(
        mapped_res,
        req=lp_req2,
        expected_solver_id="exact_rational_lp_cert",
        expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        expected_host="worker-b",
        require_host_match=True,
        repo_root=tmp_path,
    )
    assert bad_host.outcome is SolverOutcomeStatus.REJECTED and "execution_host" in bad_host.detail

    # Missing receipt rejected
    miss_rec = validate_dispatched_result(
        lp_res2.model_copy(update={"verified_receipt_path": str(tmp_path / "nope.json")}),
        req=lp_req2,
        expected_solver_id="exact_rational_lp_cert",
        expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        expected_host="local",
        require_host_match=False,
        repo_root=tmp_path,
    )
    assert miss_rec.outcome is SolverOutcomeStatus.REJECTED and "missing" in miss_rec.detail

    # Tampered bound artifact rejected
    art_file = lp_work2 / "exact_lp_certificate.json"
    orig_art = art_file.read_text(encoding="utf-8")
    art_file.write_text(orig_art + " ", encoding="utf-8")
    bad_art = validate_dispatched_result(
        lp_res2,
        req=lp_req2,
        expected_solver_id="exact_rational_lp_cert",
        expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        expected_host="local",
        require_host_match=False,
    )
    assert bad_art.outcome is SolverOutcomeStatus.REJECTED and "SHA-256" in bad_art.detail

    # Missing bound artifact rejected
    art_file.unlink()
    miss_art = validate_dispatched_result(
        lp_res2,
        req=lp_req2,
        expected_solver_id="exact_rational_lp_cert",
        expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        expected_host="local",
        require_host_match=False,
    )
    assert miss_art.outcome is SolverOutcomeStatus.REJECTED and "LP certificate" in miss_art.detail

    # Tampered receipt bytes rejected
    Path(lp_res2.verified_receipt_path).write_text('{"tampered": true}\n', encoding="utf-8")
    bad_rec = validate_dispatched_result(
        lp_res2,
        req=lp_req2,
        expected_solver_id="exact_rational_lp_cert",
        expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
        expected_host="local",
        require_host_match=False,
    )
    assert bad_rec.outcome is SolverOutcomeStatus.REJECTED and "receipt SHA-256" in bad_rec.detail


def test_fleet_docker_host_policy(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delenv(DOCKER_HOSTS_ENV, raising=False)
    assert configured_docker_hosts() == frozenset()
    assert validate_docker_host("local") == "local"
    monkeypatch.setenv(DOCKER_HOSTS_ENV, "worker-a, worker-b, worker-c")
    assert configured_docker_hosts() == frozenset({"worker-a", "worker-b", "worker-c"})
    assert validate_docker_host("Worker-A") == "worker-a"
    for bad_host in ("unknown-host", "host-x", "host-y"):
        with pytest.raises(ValueError, match="allowed execution host"):
            validate_docker_host(bad_host)


def test_cli_solve_local_and_remote(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    payload_path = tmp_path / "k5.json"
    payload_path.write_text(encode_ramsey_r33_cnf(5).model_dump_json(), encoding="utf-8")
    solve_out = tmp_path / "solve_result.json"

    assert (
        cli_main(
            [
                "solve",
                "--solver",
                "sat_drat_symmetry",
                "--problem-key",
                "ramsey:k5",
                "--payload",
                str(payload_path),
                "--work-dir",
                str(tmp_path / "swork"),
                "--out",
                str(solve_out),
                "--head-sha",
                HEAD_SHA,
            ]
        )
        == 0
    )

    bad_payload = tmp_path / "bad_sat.json"
    bad_cnf = encode_ramsey_r33_cnf(6).model_copy(update={"expected_mode": "sat_witness"})
    bad_payload.write_text(bad_cnf.model_dump_json(), encoding="utf-8")
    base_args = [
        "solve",
        "--solver",
        "sat_drat_symmetry",
        "--problem-key",
        "ramsey:k6_bad",
        "--payload",
        str(bad_payload),
        "--work-dir",
        str(tmp_path / "swork2"),
        "--out",
        str(tmp_path / "rej.json"),
        "--head-sha",
        HEAD_SHA,
    ]
    assert cli_main(base_args) == 1
    assert cli_main([*base_args, "--exit-zero-on-result"]) == 0

    captured_cmds: list[list[str]] = []

    class _CliFakePopen:
        def __init__(self, rc: int = 0) -> None:
            self.returncode = rc
            self.pid = 99999

        def communicate(self, timeout: float | None = None) -> tuple[str, str]:
            return "", ""

    def _fake_subproc(cmd: list[str], **_k: object) -> _CliFakePopen:
        captured_cmds.append(cmd)
        return _CliFakePopen(0)

    monkeypatch.setenv(DOCKER_HOSTS_ENV, "worker-a")
    monkeypatch.setattr(subprocess, "Popen", _fake_subproc)
    assert (
        cli_main(
            [
                "solve",
                "--host",
                "worker-a",
                "--solver",
                "sat_drat_symmetry",
                "--problem-key",
                "ramsey:k5",
                "--payload",
                str(payload_path),
                "--work-dir",
                "receipts/batch",
                "--out",
                "receipts/batch/k5.json",
                "--max-memory-mb",
                "1536",
                "--exit-zero-on-result",
            ]
        )
        == 0
    )
    assert "--memory" in captured_cmds[0] and "1536m" in captured_cmds[0]
    assert SatDratSolverPlugin().spec.solver_id == "sat_drat_symmetry"
