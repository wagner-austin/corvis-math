"""Negative-branch, sentinel-preservation, receipt-guard, and CLI tests for the SMS plugin."""

from __future__ import annotations

import hashlib
import json
import shutil
import stat
from pathlib import Path

from erdos_verifier.lock import compute_sha256
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.catalog.models import (
    CatalogId,
    CatalogStatus,
    PublicProblemProjection,
    SolverFamily,
)
from math_engine.cli import main as cli_main
from math_engine.encoders import build_default_encoder_registry
from math_engine.solvers import (
    ClaimScope,
    GraphSmsSolverPlugin,
    MonotonicBudget,
    SmsArtifact,
    SmsGraphSpec,
    SmsOracleCheckResult,
    SolverInput,
    SolverOutcomeStatus,
    SolverRegistration,
    SolverRegistry,
    SolverResult,
    build_default_solver_registry,
    encode_sms_spec_to_cnf,
    format_dimacs_cnf,
    verify_receipt_for_request_budgeted,
    verify_sms_artifact,
    verify_sms_graph_witness,
)
from math_engine.solvers.graph_nauty_verify import decode_graph6_python
from math_engine.solvers.graph_sms_drat import (
    canonicalize_witness_g6 as _canonicalize_g6,
)
from math_engine.solvers.graph_sms_drat import (
    prove_pure_cnf_sms_unsat as _prove_pure_cnf_unsat,
)
from math_engine.solvers.receipt_verify_workers import GRAPH_SMS_RECEIPT_REPLAY
from math_engine.telemetry import TraceCollector

_JUST = "Graph class is S_n-invariant under all vertex relabelings in S_n."
_C5_G6 = "DUW"
_K33_G6 = "EFz_"


def _write_exec(path: Path, body: str) -> str:
    path.write_text(body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return str(path)


def _kissat_or_cadical(tmp_path: Path) -> str:
    real_k = shutil.which("kissat")
    if real_k is not None:
        return real_k
    cadical = shutil.which("cadical")
    assert cadical is not None
    return _write_exec(tmp_path / "kissat_shim.sh", f'#!/bin/sh\nexec {cadical} "$@"\n')


def _make_smsg_shim(
    tmp_path: Path,
    name: str,
    *,
    exit_code: int,
    stdout_text: str = "",
    sym_clauses_json: str | None = None,
) -> str:
    write_sym = ""
    if sym_clauses_json is not None:
        write_sym = (
            'if [ -n "$sym" ]; then cat <<\'SYMEOF\' > "$sym"\n'
            f"{sym_clauses_json}\nSYMEOF\nfi\n"
        )
    out_block = f"cat <<'OUTEOF'\n{stdout_text}OUTEOF\n" if stdout_text else ""
    return _write_exec(
        tmp_path / f"{name}.sh",
        "#!/bin/sh\n"
        'sym=""\n'
        'while [ "$#" -gt 0 ]; do\n'
        '  if [ "$1" = "--sym-break-clauses" ]; then sym="$2"; shift 2; continue; fi\n'
        "  shift\n"
        "done\n"
        f"{write_sym}"
        f"{out_block}"
        f"exit {exit_code}\n",
    )


def _req(work_dir: Path, spec: SmsGraphSpec, key: str = "sms:test") -> SolverInput:
    return SolverInput(
        run_id="run-sms-1",
        head_sha="b" * 40,
        problem_key=key,
        statement_summary=f"SMS test {key}",
        work_dir=str(work_dir),
        timeout_seconds=20.0,
        max_memory_mb=1024,
        payload_json=spec.model_dump_json(),
    )


def test_sms_negative_branches_sentinel_preservation_and_cli(tmp_path: Path) -> None:
    kissat_bin = _kissat_or_cadical(tmp_path)
    drat_bin = shutil.which("drat-trim")
    labelg_bin = shutil.which("nauty-labelg")
    geng_bin = shutil.which("nauty-geng")
    planarg_bin = shutil.which("nauty-planarg")
    assert all(x is not None for x in (drat_bin, labelg_bin, geng_bin, planarg_bin))
    assert labelg_bin is not None

    base_spec = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=6,
        clique_size=3,
        indep_size=3,
        class_symmetry_justification=_JUST,
    )
    assert not verify_sms_graph_witness("!!!", (), base_spec)[0]
    assert not verify_sms_graph_witness(_C5_G6, (), base_spec)[0]
    _n5, _a5, c5_edges = decode_graph6_python(_C5_G6)
    sp5 = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=5,
        min_degree=3,
        clique_size=3,
        indep_size=3,
        class_symmetry_justification=_JUST,
    )
    assert not verify_sms_graph_witness(_C5_G6, (), sp5)[0]
    assert not verify_sms_graph_witness(_C5_G6, c5_edges, sp5)[0]
    sp5_maxd = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=5,
        max_degree=1,
        clique_size=3,
        indep_size=3,
        class_symmetry_justification=_JUST,
    )
    assert not verify_sms_graph_witness(_C5_G6, c5_edges, sp5_maxd)[0]

    # Gate (c): Sentinel preservation across failed runs and mid-publish OSError
    s_dir = tmp_path / "sms_sentinel"
    s_dir.mkdir()
    sentinels = {
        "graph_sms_verified_receipt.json": b'{"sentinel":"sms-rec"}\n',
        "graph_sms_artifact.json": b'{"sentinel":"sms-art"}\n',
        "solver_input_payload.json": b'{"sentinel":"sms-pay"}\n',
    }
    for fn, raw in sentinels.items():
        (s_dir / fn).write_bytes(raw)

    assert (
        GraphSmsSolverPlugin()
        .solve(
            SolverInput(
                run_id="r",
                head_sha="b" * 40,
                problem_key="k",
                statement_summary="s",
                work_dir=str(s_dir),
                payload_json="{bad",
            )
        )
        .outcome
        is SolverOutcomeStatus.ERROR
    )
    assert (
        GraphSmsSolverPlugin(which_fn=lambda _n: None).solve(_req(s_dir, base_spec)).outcome
        is SolverOutcomeStatus.UNSUPPORTED
    )
    smsg_u = _make_smsg_shim(
        tmp_path,
        "smsg_u2",
        exit_code=20,
        sym_clauses_json=json.dumps({"sym_clauses": []}),
    )
    expired = MonotonicBudget(started_monotonic=0.0, budget_seconds=0.01)
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {"smsg": smsg_u, "nauty-labelg": labelg_bin}.get(n)
        )
        .solve(_req(s_dir, base_spec), budget=expired)
        .outcome
        is SolverOutcomeStatus.TIMEOUT
    )

    smsg_slow = _write_exec(tmp_path / "smsg_slow.sh", "#!/bin/sh\nsleep 2\n")
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {"smsg": smsg_slow, "nauty-labelg": labelg_bin}.get(n)
        )
        .solve(_req(s_dir, base_spec), budget=MonotonicBudget.start(0.08))
        .outcome
        is SolverOutcomeStatus.TIMEOUT
    )

    smsg_0 = _make_smsg_shim(tmp_path, "smsg_0", exit_code=0)
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {"smsg": smsg_0, "nauty-labelg": labelg_bin}.get(n)
        )
        .solve(_req(s_dir, base_spec))
        .outcome
        is SolverOutcomeStatus.DISPATCHED_INCONCLUSIVE
    )
    smsg_2 = _make_smsg_shim(tmp_path, "smsg_2", exit_code=2)
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {"smsg": smsg_2, "nauty-labelg": labelg_bin}.get(n)
        )
        .solve(_req(s_dir, base_spec))
        .outcome
        is SolverOutcomeStatus.ERROR
    )

    smsg_nog6 = _make_smsg_shim(tmp_path, "smsg_nog6", exit_code=10, stdout_text="no graph\n")
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {"smsg": smsg_nog6, "nauty-labelg": labelg_bin}.get(n)
        )
        .solve(_req(s_dir, base_spec))
        .outcome
        is SolverOutcomeStatus.REJECTED
    )
    smsg_c5 = _make_smsg_shim(tmp_path, "smsg_c5", exit_code=10, stdout_text=f"{_C5_G6}\n")
    bad_lg = _write_exec(tmp_path / "bad_lg.sh", "#!/bin/sh\nexit 1\n")
    sp5_ok = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=5,
        clique_size=3,
        indep_size=3,
        class_symmetry_justification=_JUST,
    )
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {"smsg": smsg_c5, "nauty-labelg": bad_lg}.get(n)
        )
        .solve(_req(s_dir, sp5_ok))
        .outcome
        is SolverOutcomeStatus.ERROR
    )
    empty_lg = _write_exec(tmp_path / "empty_lg.sh", "#!/bin/sh\nexit 0\n")
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {"smsg": smsg_c5, "nauty-labelg": empty_lg}.get(n)
        )
        .solve(_req(s_dir, sp5_ok))
        .outcome
        is SolverOutcomeStatus.ERROR
    )

    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {"smsg": smsg_u, "nauty-labelg": labelg_bin}.get(n)
        )
        .solve(_req(s_dir, base_spec))
        .outcome
        is SolverOutcomeStatus.UNSUPPORTED
    )
    smsg_nosym = _make_smsg_shim(tmp_path, "smsg_nosym", exit_code=20, sym_clauses_json=None)
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {
                "smsg": smsg_nosym,
                "nauty-labelg": labelg_bin,
                "kissat": kissat_bin,
                "drat-trim": drat_bin,
            }.get(n)
        )
        .solve(_req(s_dir, base_spec))
        .outcome
        is SolverOutcomeStatus.REJECTED
    )
    smsg_badsym = _make_smsg_shim(
        tmp_path,
        "smsg_badsym",
        exit_code=20,
        sym_clauses_json=json.dumps({"sym_clauses": [[[[1, 0, 1]], [0, 1, 2, 3, 4, 5]]]}),
    )
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {
                "smsg": smsg_badsym,
                "nauty-labelg": labelg_bin,
                "kissat": kissat_bin,
                "drat-trim": drat_bin,
            }.get(n)
        )
        .solve(_req(s_dir, base_spec))
        .outcome
        is SolverOutcomeStatus.REJECTED
    )
    k_sat = _write_exec(tmp_path / "k_sat.sh", "#!/bin/sh\nexit 10\n")
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {
                "smsg": smsg_u,
                "nauty-labelg": labelg_bin,
                "kissat": k_sat,
                "drat-trim": drat_bin,
            }.get(n)
        )
        .solve(_req(s_dir, base_spec))
        .outcome
        is SolverOutcomeStatus.REJECTED
    )
    k_slow = _write_exec(tmp_path / "k_slow2.sh", "#!/bin/sh\nsleep 2\n")
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {
                "smsg": smsg_u,
                "nauty-labelg": labelg_bin,
                "kissat": k_slow,
                "drat-trim": drat_bin,
            }.get(n)
        )
        .solve(_req(s_dir, base_spec), budget=MonotonicBudget.start(0.15))
        .outcome
        is SolverOutcomeStatus.TIMEOUT
    )

    non_cnf_spec = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=6,
        connected=True,
        clique_size=3,
        indep_size=3,
        oracle_cross_check=False,
        class_symmetry_justification=_JUST,
    )
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {"smsg": smsg_u, "nauty-labelg": labelg_bin}.get(n)
        )
        .solve(_req(s_dir, non_cnf_spec))
        .outcome
        is SolverOutcomeStatus.DISPATCHED_INCONCLUSIVE
    )

    sp_ora_miss = SmsGraphSpec(
        mode="ramsey_avoid",
        vertices=5,
        clique_size=3,
        indep_size=3,
        oracle_cross_check=True,
        class_symmetry_justification=_JUST,
    )
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {"smsg": smsg_c5, "nauty-labelg": labelg_bin}.get(n)
        )
        .solve(_req(s_dir, sp_ora_miss))
        .outcome
        is SolverOutcomeStatus.ERROR
    )
    smsg_k33 = _make_smsg_shim(tmp_path, "smsg_k33", exit_code=10, stdout_text=f"{_K33_G6}\n")
    planar_sp = SmsGraphSpec(
        mode="extremal_forbid",
        vertices=6,
        forbidden_subgraph="C3",
        target_min_edges=9,
        planar=True,
        class_symmetry_justification=_JUST,
    )
    assert (
        GraphSmsSolverPlugin(
            which_fn=lambda n: {
                "smsg": smsg_k33,
                "nauty-labelg": labelg_bin,
                "nauty-planarg": planarg_bin,
            }.get(n)
        )
        .solve(_req(s_dir, planar_sp))
        .outcome
        is SolverOutcomeStatus.REJECTED
    )

    assert _canonicalize_g6(_C5_G6, labelg_bin, budget=expired, max_memory_mb=256)[0] is None
    sym_empty = tmp_path / "sym_empty.json"
    sym_empty.write_text(json.dumps({"sym_clauses": []}), encoding="utf-8")
    nv_b, cl_b = encode_sms_spec_to_cnf(base_spec)
    assert (
        _prove_pure_cnf_unsat(
            sms_spec=base_spec,
            num_vars=nv_b,
            base_clauses=cl_b,
            stage_dir=tmp_path,
            sym_json_path=sym_empty,
            which_fn=lambda n: {"kissat": kissat_bin, "drat-trim": drat_bin}.get(n),
            budget=expired,
            max_memory_mb=256,
            tracer=TraceCollector("t"),
        )[0]
        is SolverOutcomeStatus.TIMEOUT
    )

    sat_noora_dir = tmp_path / "sms_sat_noora"
    sat_noora_res = GraphSmsSolverPlugin(
        which_fn=lambda n: {"smsg": smsg_c5, "nauty-labelg": labelg_bin}.get(n)
    ).solve(_req(sat_noora_dir, sp5_ok, "sms:sat:noora"))
    assert sat_noora_res.outcome is SolverOutcomeStatus.VERIFIED

    def _boom(_s: Path, _d: Path) -> None:
        raise OSError("simulated publish error")

    r_err = GraphSmsSolverPlugin(
        which_fn=lambda n: {
            "smsg": smsg_u,
            "nauty-labelg": labelg_bin,
            "kissat": kissat_bin,
            "drat-trim": drat_bin,
        }.get(n),
        publish_replace_fn=_boom,
    ).solve(_req(s_dir, base_spec))
    assert r_err.outcome is SolverOutcomeStatus.ERROR
    for fn, expected in sentinels.items():
        assert (s_dir / fn).read_bytes() == expected

    ok_dir = tmp_path / "sms_ok_unit"
    ok_req = _req(ok_dir, base_spec, "sms:unit:n6")
    ok_res = GraphSmsSolverPlugin(
        which_fn=lambda n: {
            "smsg": smsg_u,
            "nauty-labelg": labelg_bin,
            "kissat": kissat_bin,
            "drat-trim": drat_bin,
        }.get(n)
    ).solve(ok_req)
    assert ok_res.outcome is SolverOutcomeStatus.VERIFIED
    art = SmsArtifact.model_validate_json((ok_dir / "graph_sms_artifact.json").read_text("utf-8"))

    assert not verify_sms_artifact(art, sp5_ok, ok_dir)[0]
    assert not verify_sms_artifact(
        art.model_copy(update={"base_cnf_sha256": "0" * 64}), base_spec, ok_dir
    )[0]
    e_dir = tmp_path / "empty_sms"
    e_dir.mkdir()
    assert not verify_sms_artifact(art, base_spec, e_dir)[0]
    (e_dir / "base.cnf").write_text("tampered\n", encoding="utf-8")
    assert not verify_sms_artifact(art, base_spec, e_dir)[0]
    assert not verify_sms_artifact(
        art.model_copy(update={"outcome_kind": "sat_witness", "witness_graph6": None}),
        base_spec,
        ok_dir,
    )[0]

    nc_dir = tmp_path / "nc_dir"
    nc_dir.mkdir()
    nv_nc, cl_nc = encode_sms_spec_to_cnf(non_cnf_spec)
    (nc_dir / "base.cnf").write_text(format_dimacs_cnf(nv_nc, cl_nc), encoding="utf-8")
    nc_art = art.model_copy(
        update={"spec": non_cnf_spec, "base_cnf_sha256": compute_sha256(nc_dir / "base.cnf")}
    )
    assert not verify_sms_artifact(nc_art, non_cnf_spec, nc_dir)[0]

    assert not verify_sms_artifact(
        art.model_copy(update={"drat_proof_sha256": None}), base_spec, ok_dir
    )[0]
    assert not verify_sms_artifact(
        art.model_copy(update={"sym_clause_count": 9}), base_spec, ok_dir
    )[0]
    assert not verify_sms_artifact(
        art.model_copy(update={"augmented_cnf_sha256": "0" * 64}), base_spec, ok_dir
    )[0]
    assert not verify_sms_artifact(art, base_spec, ok_dir, which_fn=lambda _n: None)[0]
    assert not verify_sms_artifact(
        art.model_copy(update={"outcome_kind": "unsat_sms_oracle"}), base_spec, ok_dir
    )[0]

    for victim in ("sym_clauses.json", "augmented.cnf", "unsat.drat"):
        td = tmp_path / f"miss_{victim}"
        shutil.copytree(ok_dir, td)
        (td / victim).unlink()
        assert not verify_sms_artifact(art, base_spec, td)[0]
    td_bad = tmp_path / "bad_drat_sms"
    shutil.copytree(ok_dir, td_bad)
    (td_bad / "unsat.drat").write_text("99 0\n", encoding="utf-8")
    assert not verify_sms_artifact(
        art.model_copy(update={"drat_proof_sha256": compute_sha256(td_bad / "unsat.drat")}),
        base_spec,
        td_bad,
    )[0]

    ora_sp = base_spec.model_copy(update={"oracle_cross_check": True})
    ora_art = art.model_copy(update={"spec": ora_sp, "oracle_check": None})
    assert not verify_sms_artifact(ora_art, ora_sp, ok_dir)[0]
    ora_bad_cnt = art.model_copy(
        update={
            "spec": ora_sp,
            "oracle_check": SmsOracleCheckResult(
                oracle_tool="nauty-geng",
                checked_isomorph_classes=999,
                oracle_found_witness=False,
            ),
        }
    )
    assert not verify_sms_artifact(ora_bad_cnt, ora_sp, ok_dir)[0]
    assert not verify_sms_artifact(
        ora_bad_cnt.model_copy(update={"outcome_kind": "unsat_sms_oracle"}), ora_sp, ok_dir
    )[0]

    sat_ora_dir = tmp_path / "sat_ora_miss"
    sat_ora_dir.mkdir()
    sp5_ora = sp5_ok.model_copy(update={"oracle_cross_check": True})
    nv5, cl5 = encode_sms_spec_to_cnf(sp5_ora)
    (sat_ora_dir / "base.cnf").write_text(format_dimacs_cnf(nv5, cl5), encoding="utf-8")
    sat_art_no_ora = SmsArtifact(
        problem_key="k",
        spec=sp5_ora,
        outcome_kind="sat_witness",
        base_cnf_sha256=compute_sha256(sat_ora_dir / "base.cnf"),
        witness_graph6=_C5_G6,
        canonical_graph6=_C5_G6,
        witness_edges=c5_edges,
        oracle_check=None,
        smsg_binary_sha256="e" * 64,
    )
    assert not verify_sms_artifact(sat_art_no_ora, sp5_ora, sat_ora_dir)[0]
    sat_art_bad_ora = sat_art_no_ora.model_copy(
        update={
            "oracle_check": SmsOracleCheckResult(
                oracle_tool="nauty-geng",
                checked_isomorph_classes=1,
                oracle_found_witness=True,
            )
        }
    )
    assert not verify_sms_artifact(sat_art_bad_ora, sp5_ora, sat_ora_dir)[0]
    assert not verify_sms_artifact(
        sat_art_bad_ora, sp5_ora, sat_ora_dir, which_fn=lambda _n: None
    )[0]
    empty_geng = _write_exec(tmp_path / "empty_geng.sh", "#!/bin/sh\nexit 0\n")
    assert not verify_sms_artifact(
        sat_art_bad_ora, sp5_ora, sat_ora_dir, which_fn=lambda _n: empty_geng
    )[0]

    assert not verify_receipt_for_request_budgeted(
        ok_res.model_copy(update={"claim_scope": ClaimScope.COMPLETE_THEOREM}),
        req=ok_req,
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    ).verified
    assert not verify_receipt_for_request_budgeted(
        ok_res.model_copy(update={"claim_scope": ClaimScope.FINITE_WITNESS}),
        req=ok_req,
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    ).verified
    bad_r = tmp_path / "sms_bad_r"
    shutil.copytree(ok_dir, bad_r)
    rec = PreservedReceipt.model_validate_json(
        (bad_r / "graph_sms_verified_receipt.json").read_text("utf-8")
    )
    (bad_r / "graph_sms_verified_receipt.json").write_text(
        rec.model_copy(update={"verified": False}).model_dump_json() + "\n", encoding="utf-8"
    )
    assert not verify_receipt_for_request_budgeted(
        ok_res.model_copy(
            update={
                "verified_receipt_path": str(bad_r / "graph_sms_verified_receipt.json"),
                "receipt_sha256": compute_sha256(bad_r / "graph_sms_verified_receipt.json"),
            }
        ),
        req=_req(bad_r, base_spec, "sms:unit:n6"),
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    ).verified
    bad_s = tmp_path / "sms_bad_s"
    shutil.copytree(ok_dir, bad_s)
    (bad_s / "graph_sms_artifact.json").write_text("{}", encoding="utf-8")
    assert not verify_receipt_for_request_budgeted(
        ok_res.model_copy(
            update={
                "verified_receipt_path": str(bad_s / "graph_sms_verified_receipt.json"),
                "receipt_sha256": compute_sha256(bad_s / "graph_sms_verified_receipt.json"),
            }
        ),
        req=_req(bad_s, base_spec, "sms:unit:n6"),
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    ).verified
    bad_p = tmp_path / "sms_bad_p"
    shutil.copytree(ok_dir, bad_p)
    (bad_p / "graph_sms_artifact.json").write_text(
        art.model_copy(update={"problem_key": "other"}).model_dump_json() + "\n",
        encoding="utf-8",
    )
    (bad_p / "graph_sms_verified_receipt.json").write_text(
        rec.model_copy(
            update={"artifact_sha256": compute_sha256(bad_p / "graph_sms_artifact.json")}
        ).model_dump_json()
        + "\n",
        encoding="utf-8",
    )
    assert not verify_receipt_for_request_budgeted(
        ok_res.model_copy(
            update={
                "verified_receipt_path": str(bad_p / "graph_sms_verified_receipt.json"),
                "receipt_sha256": compute_sha256(bad_p / "graph_sms_verified_receipt.json"),
            }
        ),
        req=_req(bad_p, base_spec, "sms:unit:n6"),
        expected_solver_id="graph_sms_isomorph_free",
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
    ).verified

    # Gate (d): Encoder + Outer CLI `math-engine solve` (always replayed)
    assert build_default_solver_registry().get("graph_sms_isomorph_free") is not None
    enc = build_default_encoder_registry().get(CatalogId.ERDOS_PROBLEMS)
    assert enc is not None
    prob = PublicProblemProjection(
        catalog_id=CatalogId.ERDOS_PROBLEMS,
        source_id="sms_r33_6",
        problem_key="erdos:sms:r33_6",
        title="R(3,3) n=6 SMS",
        statement_summary=f"GRAPH_SMS_JSON:{base_spec.model_dump_json()}",
        source_url="https://example.org/sms",
        catalog_status=CatalogStatus.SOURCE_OPEN,
        claimed_resolution=False,
        independently_checked_resolution=False,
        requires_semantic_readback=False,
        formalization_available=False,
        raw_body_sha256=hashlib.sha256(b"sms").hexdigest(),
    )
    ejob = enc.encode(prob)
    assert ejob.supported and ejob.solver_id == "graph_sms_isomorph_free"
    assert not enc.encode(
        prob.model_copy(update={"statement_summary": 'GRAPH_SMS_JSON:{"vertices": 1}'})
    ).supported

    payload_file = tmp_path / "sms_cli_spec.json"
    payload_file.write_text(base_spec.model_dump_json(), encoding="utf-8")
    out_file = tmp_path / "sms_cli_out.json"
    cli_reg = SolverRegistry(
        (
            SolverRegistration(
                GraphSmsSolverPlugin(
                    which_fn=lambda n: {
                        "smsg": smsg_u,
                        "nauty-labelg": labelg_bin,
                        "kissat": kissat_bin,
                        "drat-trim": drat_bin,
                    }.get(n)
                ),
                GRAPH_SMS_RECEIPT_REPLAY,
            ),
        )
    )
    rc = cli_main(
        [
            "solve",
            "--solver",
            "graph_sms_isomorph_free",
            "--problem-key",
            "erdos:sms:r33_6",
            "--payload",
            str(payload_file),
            "--work-dir",
            str(tmp_path / "sms_cli_work"),
            "--out",
            str(out_file),
        ],
        solver_registry=cli_reg,
    )
    assert rc == 0
    cli_res = SolverResult.model_validate_json(out_file.read_text(encoding="utf-8"))
    assert cli_res.outcome is SolverOutcomeStatus.VERIFIED
    assert cli_res.independently_verified
