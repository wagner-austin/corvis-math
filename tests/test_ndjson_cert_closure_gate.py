"""Tests for statement-closure excluded-premise boundary gate, target split, and audit parity."""

from __future__ import annotations

import hashlib
import json
import shutil
from pathlib import Path

import pytest

from erdos_verifier import ndjson_cert
from erdos_verifier.lean_constant_audit import (
    CampaignForbiddenConstants,
    collect_campaign_forbidden_constants,
    split_campaign_forbidden_constants,
)
from erdos_verifier.lock import compute_sha256, create_statement_lock
from erdos_verifier.ndjson_cert import (
    CORE_PRIMITIVE_DECLARATIONS,
    PINNED_CORE_REF_SHA256,
    ExportCertificateError,
    verify_exported_certificate_bytes,
)
from erdos_verifier.ndjson_closure import (
    compute_dependency_closure,
    compute_proof_dependency_closure,
)
from erdos_verifier.ndjson_parse import parse_lean4export_ndjson_bytes
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.brain.state import (
    CampaignState,
    DualKernelReceipt,
    GoalDAG,
    GoalNode,
    ObligationEdge,
    SemanticReadbackReceipt,
    lock_closure_sha256,
)
from math_engine.campaign_metadata import CampaignTelemetryMetadata, write_campaign_metadata
from math_engine.campaign_models import (
    CampaignRunSummary,
    CampaignTargetSpec,
    compute_spec_sha256,
    spec_forbidden_constants,
    spec_split_forbidden_constants,
)
from math_engine.campaign_outcome import (
    CampaignOutcomeRefusalError,
    evaluate_campaign_outcome,
    observed_agenda_decision,
)
from math_engine.exec_core.contracts import BudgetLedger, Mode, StopCode
from scripts import host_nanoda_verify

_META_REC: dict[str, object] = {
    "meta": {
        "exporter": {"name": "lean4export", "version": "3.1.0"},
        "format": {"version": "3.1.0"},
    }
}


def _ndjson_bytes(records: list[object]) -> bytes:
    return ("\n".join(json.dumps(r) for r in records) + "\n").encode("utf-8")


def _minimal_core_records() -> list[object]:
    recs: list[object] = [
        _META_REC,
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 0},
    ]
    name_ids: dict[tuple[str, ...], int] = {(): 0}
    next_in = 10

    def _intern(dotted: str) -> int:
        nonlocal next_in
        cur: tuple[str, ...] = ()
        for part in dotted.split("."):
            nxt = (*cur, part)
            if nxt not in name_ids:
                recs.append({"in": next_in, "str": {"pre": name_ids[cur], "str": part}})
                name_ids[nxt] = next_in
                next_in += 1
            cur = nxt
        return name_ids[cur]

    quot_kinds = {"Quot": "type", "Quot.mk": "ctor", "Quot.lift": "lift", "Quot.ind": "ind"}
    for name in CORE_PRIMITIVE_DECLARATIONS:
        nid = _intern(name)
        if name in {"propext", "Classical.choice", "Quot.sound"}:
            recs.append({"axiom": {"name": nid, "levelParams": [], "type": 0}})
        elif name in quot_kinds:
            recs.append(
                {"quot": {"name": nid, "levelParams": [1], "type": 0, "kind": quot_kinds[name]}}
            )
        else:
            recs.append(
                {"def": {"name": nid, "levelParams": [], "type": 0, "value": 0, "safety": "safe"}}
            )
    return recs


def _statement_with_nested_excluded_records(
    *, include_sorry_in_stmt: bool = False, include_second_excl: bool = False
) -> list[object]:
    """Build synthetic statement closure: canonicalProp -> StmtHelper -> List.Nodup.notMem."""
    recs: list[object] = [
        _META_REC,
        {"in": 1, "str": {"pre": 0, "str": "canonicalProp"}},
        {"in": 2, "str": {"pre": 0, "str": "StmtHelper"}},
        {"in": 3, "str": {"pre": 0, "str": "List"}},
        {"in": 4, "str": {"pre": 3, "str": "Nodup"}},
        {"in": 5, "str": {"pre": 4, "str": "notMem"}},
        {"in": 6, "str": {"pre": 0, "str": "sorryAx"}},
        {"ie": 0, "sort": 0},
        {"ie": 1, "const": {"name": 5, "us": []}},
        {"ie": 2, "const": {"name": 2, "us": []}},
        {"ie": 3, "const": {"name": 6, "us": []}},
        {
            "thm": {
                "name": 5,
                "levelParams": [],
                "type": 0,
                "value": 3 if include_sorry_in_stmt else 0,
            }
        },
        {"def": {"name": 1, "levelParams": [], "type": 0, "value": 2, "safety": "safe"}},
    ]
    if include_second_excl:
        recs.extend(
            [
                {"in": 7, "str": {"pre": 0, "str": "Nat"}},
                {"in": 8, "str": {"pre": 7, "str": "sqrt_lt_self"}},
                {"ie": 4, "const": {"name": 8, "us": []}},
                {"ie": 5, "app": {"fn": 1, "arg": 4}},
                {"thm": {"name": 8, "levelParams": [], "type": 0, "value": 0}},
                {"thm": {"name": 2, "levelParams": [], "type": 0, "value": 5}},
            ]
        )
    else:
        recs.append({"thm": {"name": 2, "levelParams": [], "type": 0, "value": 1}})
    if include_sorry_in_stmt:
        recs.append(
            {"def": {"name": 6, "levelParams": [], "type": 0, "value": 0, "safety": "safe"}}
        )
    return recs


def _export_from_stmt(
    stmt_recs: list[object],
    *,
    proof_extra_recs: list[object],
    target_value_ie: int,
) -> bytes:
    recs = list(stmt_recs)
    recs.extend(
        [
            {"in": 20, "str": {"pre": 0, "str": "_erdos_verifier_target"}},
            {"ie": 20, "const": {"name": 1, "us": []}},
            *proof_extra_recs,
            {
                "thm": {
                    "name": 20,
                    "levelParams": [],
                    "type": 20,
                    "value": target_value_ie,
                    "all": [20],
                }
            },
        ]
    )
    return _ndjson_bytes(recs)


def test_split_campaign_forbidden_constants_separates_targets_and_excluded() -> None:
    """Single owner splits target names (full closure) from excluded premises (proof border)."""
    split = split_campaign_forbidden_constants(
        problem_id="mathlib:Nat.add_comm",
        excluded_premises=("Nat.add_comm", "List.Nodup.notMem", "Nat.sqrt_lt_self"),
    )
    assert split == CampaignForbiddenConstants(
        target_constants=("Nat.add_comm",),
        excluded_premises=("List.Nodup.notMem", "Nat.sqrt_lt_self"),
    )
    assert split.all_constants == ("Nat.add_comm", "List.Nodup.notMem", "Nat.sqrt_lt_self")
    assert (
        collect_campaign_forbidden_constants(
            problem_id="mathlib:Nat.add_comm",
            excluded_premises=("Nat.add_comm", "List.Nodup.notMem", "Nat.sqrt_lt_self"),
        )
        == split.all_constants
    )

    non_mathlib = split_campaign_forbidden_constants(
        problem_id="erdos:583",
        excluded_premises=("List.Nodup.notMem",),
        require_non_empty=True,
    )
    assert non_mathlib.target_constants == ()
    assert non_mathlib.excluded_premises == ("List.Nodup.notMem",)

    with pytest.raises(ValueError, match="non-empty forbidden_constants"):
        split_campaign_forbidden_constants(
            problem_id="erdos:583", excluded_premises=(), require_non_empty=True
        )

    spec = CampaignTargetSpec(
        slug="demo_split",
        problem_id="mathlib:Nat.add_comm",
        variant="calibration",
        canonical_module="Statement",
        canonical_prop="P",
        statement_summary="P",
        canonical_writer_host="worker-a",
        prior_art_query="q",
        statement_relative_paths=("Statement.lean",),
        primary_source_url="https://example.test/s",
        primary_source_locator="L",
        proof_file_rel="Proof.lean",
        proof_module="Proof",
        proof_declaration="p",
        retrieval_excluded_premises=("Nat.add_comm", "List.Nodup.notMem"),
    )
    got_split = spec_split_forbidden_constants(spec, require_non_empty=True)
    assert got_split == CampaignForbiddenConstants(
        target_constants=("Nat.add_comm",),
        excluded_premises=("List.Nodup.notMem",),
    )
    assert spec_forbidden_constants(spec, require_non_empty=True) == (
        "Nat.add_comm",
        "List.Nodup.notMem",
    )


def test_ndjson_closure_gate_synthetic_branches_and_broken_invariant(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Exercise border rule, target full-closure gate, forged proofs, and broken invariant."""
    core_bytes = _ndjson_bytes(_minimal_core_records())
    stmt_recs = _statement_with_nested_excluded_records()
    stmt_bytes = _ndjson_bytes(stmt_recs)

    # 1) Legitimate proof (diamond DAG + undeclared external stub + invokes H=StmtHelper in ref)
    ok_exp = _export_from_stmt(
        stmt_recs,
        proof_extra_recs=[
            {"in": 30, "str": {"pre": 0, "str": "my_proof"}},
            {"in": 31, "str": {"pre": 0, "str": "HelperA"}},
            {"in": 32, "str": {"pre": 0, "str": "HelperB"}},
            {"in": 33, "str": {"pre": 0, "str": "SharedLeaf"}},
            {"in": 34, "str": {"pre": 0, "str": "ExtStub"}},
            {"ie": 30, "const": {"name": 30, "us": []}},
            {"ie": 31, "const": {"name": 31, "us": []}},
            {"ie": 32, "const": {"name": 32, "us": []}},
            {"ie": 33, "const": {"name": 33, "us": []}},
            {"ie": 34, "const": {"name": 34, "us": []}},
            {"ie": 35, "app": {"fn": 31, "arg": 32}},
            {"ie": 36, "app": {"fn": 35, "arg": 2}},  # invokes StmtHelper (H in ref_consts)
            {"ie": 37, "app": {"fn": 33, "arg": 34}},
            {"ie": 38, "const": {"name": 32, "us": []}},  # distinct ie for HelperA -> HelperB
            {"ie": 39, "app": {"fn": 37, "arg": 38}},
            {"ie": 40, "const": {"name": 31, "us": []}},  # distinct ie for HelperB -> HelperA
            {"ie": 41, "app": {"fn": 33, "arg": 40}},
            {"thm": {"name": 33, "levelParams": [], "type": 0, "value": 0}},
            {"thm": {"name": 31, "levelParams": [], "type": 0, "value": 39}},
            {"thm": {"name": 32, "levelParams": [], "type": 0, "value": 41}},
            {"thm": {"name": 30, "levelParams": [], "type": 20, "value": 36}},
        ],
        target_value_ie=30,
    )
    audit = verify_exported_certificate_bytes(
        export_bytes=ok_exp,
        statement_ref_bytes=stmt_bytes,
        core_ref_bytes=core_bytes,
        canonical_prop="canonicalProp",
        forbidden_constants=("Nat.add_comm",),
        excluded_premises=("List.Nodup.notMem", "Other.unused"),
        expected_core_ref_sha256=None,
    )
    assert audit.statement_closure_excluded_premises == ("List.Nodup.notMem",)

    # Excluded-premises-only (empty target_constants) also satisfies require_non_empty_forbidden
    audit_excl_only = verify_exported_certificate_bytes(
        export_bytes=ok_exp,
        statement_ref_bytes=stmt_bytes,
        core_ref_bytes=core_bytes,
        canonical_prop="canonicalProp",
        forbidden_constants=(),
        excluded_premises=("List.Nodup.notMem",),
        expected_core_ref_sha256=None,
    )
    assert audit_excl_only.statement_closure_excluded_premises == ("List.Nodup.notMem",)

    # 2) Target name sitting inside statement closure MUST be refused even if also in excluded
    with pytest.raises(ExportCertificateError, match=r"List\.Nodup\.notMem"):
        verify_exported_certificate_bytes(
            export_bytes=ok_exp,
            statement_ref_bytes=stmt_bytes,
            core_ref_bytes=core_bytes,
            canonical_prop="canonicalProp",
            forbidden_constants=("List.Nodup.notMem",),
            excluded_premises=("List.Nodup.notMem",),
            expected_core_ref_sha256=None,
        )

    # 3) Forged proofs directly citing in-closure List.Nodup.notMem MUST be refused:
    # (a) cited inside my_proof
    forged_in_proof = _export_from_stmt(
        stmt_recs,
        proof_extra_recs=[
            {"in": 30, "str": {"pre": 0, "str": "my_proof"}},
            {"ie": 30, "const": {"name": 30, "us": []}},
            {"thm": {"name": 30, "levelParams": [], "type": 20, "value": 1}},
        ],
        target_value_ie=30,
    )
    # (b) cited directly in _erdos_verifier_target.value_expr (no intermediate my_proof)
    forged_direct_target = _export_from_stmt(stmt_recs, proof_extra_recs=[], target_value_ie=1)
    # (c) cited via non-statement helper lemma
    forged_via_helper = _export_from_stmt(
        stmt_recs,
        proof_extra_recs=[
            {"in": 30, "str": {"pre": 0, "str": "my_proof"}},
            {"in": 31, "str": {"pre": 0, "str": "SneakyHelper"}},
            {"ie": 30, "const": {"name": 30, "us": []}},
            {"ie": 31, "const": {"name": 31, "us": []}},
            {"thm": {"name": 31, "levelParams": [], "type": 0, "value": 1}},
            {"thm": {"name": 30, "levelParams": [], "type": 20, "value": 31}},
        ],
        target_value_ie=30,
    )
    # (d) guillemet single-component spoof «List.Nodup.notMem»
    forged_spoof = _export_from_stmt(
        stmt_recs,
        proof_extra_recs=[
            {"in": 30, "str": {"pre": 0, "str": "my_proof"}},
            {"in": 31, "str": {"pre": 0, "str": "List.Nodup.notMem"}},
            {"ie": 30, "const": {"name": 30, "us": []}},
            {"ie": 31, "const": {"name": 31, "us": []}},
            {"thm": {"name": 31, "levelParams": [], "type": 0, "value": 0}},
            {"thm": {"name": 30, "levelParams": [], "type": 20, "value": 31}},
        ],
        target_value_ie=30,
    )
    # (e) cited via proj expr node
    forged_proj = _export_from_stmt(
        stmt_recs,
        proof_extra_recs=[
            {"in": 30, "str": {"pre": 0, "str": "my_proof"}},
            {"ie": 30, "const": {"name": 30, "us": []}},
            {"ie": 31, "proj": {"typeName": 5, "idx": 0, "struct": 0}},
            {"thm": {"name": 30, "levelParams": [], "type": 20, "value": 31}},
        ],
        target_value_ie=30,
    )
    for bad_exp in (
        forged_in_proof,
        forged_direct_target,
        forged_via_helper,
        forged_spoof,
        forged_proj,
    ):
        with pytest.raises(ExportCertificateError, match=r"excluded premises.*List\.Nodup\.notMem"):
            verify_exported_certificate_bytes(
                export_bytes=bad_exp,
                statement_ref_bytes=stmt_bytes,
                core_ref_bytes=core_bytes,
                canonical_prop="canonicalProp",
                forbidden_constants=("Nat.add_comm",),
                excluded_premises=("List.Nodup.notMem",),
                expected_core_ref_sha256=None,
            )

    # 4) sorryAx inside statement closure is NEVER subtracted
    sorry_stmt = _statement_with_nested_excluded_records(include_sorry_in_stmt=True)
    sorry_exp = _export_from_stmt(sorry_stmt, proof_extra_recs=[], target_value_ie=0)
    with pytest.raises(ExportCertificateError, match=r"forbidden bypass constants.*sorryAx"):
        verify_exported_certificate_bytes(
            export_bytes=sorry_exp,
            statement_ref_bytes=_ndjson_bytes(sorry_stmt),
            core_ref_bytes=core_bytes,
            canonical_prop="canonicalProp",
            forbidden_constants=("Nat.add_comm",),
            excluded_premises=("List.Nodup.notMem",),
            expected_core_ref_sha256=None,
        )

    # 5) compute_proof_dependency_closure fail-closed when target missing or has no proof value
    parsed_stmt = parse_lean4export_ndjson_bytes(stmt_bytes)
    with pytest.raises(ExportCertificateError, match="missing proof value"):
        compute_proof_dependency_closure(parsed_stmt, ("no_such_target",), frozenset())
    axiom_env = parse_lean4export_ndjson_bytes(
        _ndjson_bytes(
            [
                _META_REC,
                {"in": 1, "str": {"pre": 0, "str": "ax"}},
                {"ie": 0, "sort": 0},
                {"axiom": {"name": 1, "levelParams": [], "type": 0}},
            ]
        )
    )
    with pytest.raises(ExportCertificateError, match="missing proof value"):
        compute_proof_dependency_closure(axiom_env, ("ax",), frozenset())

    # 6) Broken-invariant check: naive set subtraction (all_consts - ref_consts) WRONGLY ADMITS
    # the forged direct citation because List.Nodup.notMem lies inside ref_consts!
    monkeypatch.setattr(
        ndjson_cert,
        "compute_proof_dependency_closure",
        lambda env, target_segs, stmt_closure: (
            compute_dependency_closure(env, target_segs)[0] - stmt_closure
        ),
    )
    wrongly_admitted = verify_exported_certificate_bytes(
        export_bytes=forged_in_proof,
        statement_ref_bytes=stmt_bytes,
        core_ref_bytes=core_bytes,
        canonical_prop="canonicalProp",
        forbidden_constants=("Nat.add_comm",),
        excluded_premises=("List.Nodup.notMem",),
        expected_core_ref_sha256=None,
    )
    assert wrongly_admitted.statement_closure_excluded_premises == ("List.Nodup.notMem",)


def test_host_verdict_receipt_and_outcome_enforce_border_excluded_premises(tmp_path: Path) -> None:
    """Host bundle verifier, receipt writer, and outcome evaluator carry & validate border hits."""
    lb = tmp_path / "lean_base"
    lb.mkdir()
    (lb / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
    (lb / "lake-manifest.json").write_text('{"version": 7}\n', encoding="utf-8")

    live = tmp_path / "campaigns" / "border_demo"
    live.mkdir(parents=True)
    (live / "Statement.lean").write_text("def canonicalProp : Prop := True\n", encoding="utf-8")
    stmt_sha = compute_sha256(live / "Statement.lean")
    lock = create_statement_lock(
        root_dir=live,
        problem_id="mathlib:Nat.add_comm",
        variant="calibration",
        canonical_module="Statement",
        canonical_prop="canonicalProp",
        lean_toolchain="leanprover/lean4:v4.33.1",
        lake_manifest_sha256=compute_sha256(lb / "lake-manifest.json"),
        relative_paths=("Statement.lean",),
        primary_source_url="https://example.test/s",
        primary_source_locator="L",
    )
    closure_sha = lock_closure_sha256(lock)
    proof_text = "import Statement\ntheorem p : canonicalProp := trivial\n"
    (live / "Proof.lean").write_text(proof_text, encoding="utf-8")
    proof_sha = compute_sha256(live / "Proof.lean")

    spec = CampaignTargetSpec(
        slug="border_demo",
        problem_id="mathlib:Nat.add_comm",
        variant="calibration",
        canonical_module="Statement",
        canonical_prop="canonicalProp",
        statement_summary="P",
        canonical_writer_host="worker-a",
        prior_art_query="q",
        statement_relative_paths=("Statement.lean",),
        primary_source_url="https://example.test/s",
        primary_source_locator="L",
        proof_file_rel="Proof.lean",
        proof_module="Proof",
        proof_declaration="p",
        proposer_id="model_sketch_proposer",
        retrieval_excluded_premises=("Nat.add_comm", "List.Nodup.notMem", "Nat.sqrt_lt_self"),
    )
    (live / "spec.json").write_text(spec.model_dump_json(indent=2) + "\n", encoding="utf-8")

    core_bytes = _ndjson_bytes(_minimal_core_records())
    stmt_recs = _statement_with_nested_excluded_records(include_second_excl=True)
    stmt_bytes = _ndjson_bytes(stmt_recs)
    ok_exp_bytes = _export_from_stmt(
        stmt_recs,
        proof_extra_recs=[
            {"in": 30, "str": {"pre": 0, "str": "my_proof"}},
            {"ie": 30, "const": {"name": 30, "us": []}},
            {"thm": {"name": 30, "levelParams": [], "type": 20, "value": 2}},
        ],
        target_value_ie=30,
    )
    ref_path = tmp_path / "stmt.ref.ndjson"
    core_path = tmp_path / "core.ref.ndjson"
    ref_path.write_bytes(stmt_bytes)
    core_path.write_bytes(core_bytes)

    scratch = tmp_path / "scratch"
    (scratch / "sealed_artifacts").mkdir(parents=True)
    blob_rel = f"sealed_artifacts/{proof_sha}.blob"
    (scratch / blob_rel).write_text(proof_text, encoding="utf-8")
    cert_dir = scratch / "second_kernel_artifacts"
    cert_dir.mkdir()
    exp_f = cert_dir / "_TargetExport.ndjson"
    exp_f.write_bytes(ok_exp_bytes)
    cfg_f = cert_dir / "nanoda_config.json"
    out_f = cert_dir / "nanoda.stdout.txt"
    cfg_f.write_text("{}\n", encoding="utf-8")
    out_f.write_text("no typechecker errors\n", encoding="utf-8")
    exp_sha = compute_sha256(exp_f)

    cert = DualKernelReceipt(
        statement_sha256=stmt_sha,
        lock_closure_sha256=closure_sha,
        proof_artifact_sha256=proof_sha,
        primary_lean_passed=True,
        stock_replay_passed=True,
        all_owned_expr_passed=True,
        second_kernel_status="PASS",
        second_kernel_detail="ok",
        dual_kernel_certified=True,
        retained_artifact_dir="second_kernel_artifacts",
        export_ndjson_sha256=exp_sha,
        config_json_sha256=compute_sha256(cfg_f),
        kernel_stdout_sha256=compute_sha256(out_f),
    )
    rb = SemanticReadbackReceipt(
        statement_sha256=stmt_sha,
        readback_sha256=stmt_sha,
        lock_closure_sha256=closure_sha,
        reviewer_id="codex",
        verdict="GO",
        summary="matches",
    )
    dag = (
        GoalDAG(
            root_id="root",
            nodes=(GoalNode(node_id="root", kind="root", status="active", statement="P"),),
            edges=(),
        )
        .with_node(
            GoalNode(node_id="formal_proof", kind="formalization", status="proved", statement="P")
        )
        .with_edge(
            ObligationEdge(
                source_id="formal_proof", dependent_user_id="root", obligation_kind="entails"
            )
        )
    )
    state = CampaignState(
        slug="border_demo",
        canonical_writer_host="worker-a",
        calibration_mode=True,
        novelty_claim_allowed=False,
        statement_lock=lock,
        readback_receipt=rb,
        prior_art_screened=True,
        mathlib_recon_passed=True,
        finite_probe_completed=True,
        goal_dag=dag,
        lean_status="full",
        sealed_artifact_rel_path="Proof.lean",
        sealed_artifact_sha256=proof_sha,
        sealed_blob_rel_path=blob_rel,
        dual_kernel_receipt=cert,
        final_audit_passed=True,
        final_audit_artifact_sha256=proof_sha,
        budget_ledger=BudgetLedger(
            max_actions=10, max_wall_seconds=60.0, max_storage_bytes=1 << 20, max_tokens=1 << 20
        ),
    )
    summary = CampaignRunSummary(
        slug="border_demo",
        final_mode=Mode.COMPLETE.value,
        final_activity="ADVERSARIAL_AUDIT",
        final_stop_code=StopCode.GOAL_VERIFIED.value,
        statement_sha256=stmt_sha,
        lock_closure_sha256=closure_sha,
        prior_art_hits=0,
        prior_art_gaps=0,
        mathlib_all_present=True,
        sealed_artifact_sha256=proof_sha,
        revision=0,
    )
    (scratch / "state.json").write_text(state.model_dump_json(indent=2) + "\n", encoding="utf-8")

    verdict = host_nanoda_verify.verify_certified_scratch_bundle(
        scratch_dir=scratch,
        live_campaign_dir=live,
        repo_root=Path(__file__).resolve().parent.parent,
        nanoda_checker=lambda *_a, **_kw: "no typechecker errors",
        statement_exporter=lambda **_kw: ref_path,
        core_exporter=lambda **_kw: core_path,
        expected_core_ref_sha256=None,
    )
    assert verdict.verified is True
    assert verdict.statement_closure_excluded_premises == (
        "List.Nodup.notMem",
        "Nat.sqrt_lt_self",
    )
    assert (
        "stmt_border_excluded=['List.Nodup.notMem', 'Nat.sqrt_lt_self']" in verdict.detail
    )

    # Persist receipt to live campaign and verify evaluate_campaign_outcome checks border list
    shutil.copytree(scratch / "sealed_artifacts", live / "sealed_artifacts")
    shutil.copytree(cert_dir, live / "second_kernel_artifacts")
    (live / "state.json").write_text(state.model_dump_json(indent=2) + "\n", encoding="utf-8")
    (live / "run_summary.json").write_text(
        summary.model_dump_json(indent=2) + "\n", encoding="utf-8"
    )
    write_campaign_metadata(
        live, CampaignTelemetryMetadata(slug="border_demo", spec_sha256=compute_spec_sha256(spec))
    )
    rep = SharedLeanVerificationReport(
        problem_id="mathlib:Nat.add_comm",
        proof_module="Proof",
        proof_declaration="p",
        canonical_prop="canonicalProp",
        lock_verified=True,
        static_findings=(),
        all_owned_expr_passed=True,
        stock_replay_passed=True,
        forbidden_constants_checked=("Nat.add_comm", "List.Nodup.notMem", "Nat.sqrt_lt_self"),
        passed=True,
        stdout="",
        stderr="",
    )
    (live / "lean_verification_receipt.json").write_text(rep.model_dump_json(), encoding="utf-8")
    receipt_p = host_nanoda_verify.write_host_verification_receipt(live, verdict)
    raw_rec = json.loads(receipt_p.read_text(encoding="utf-8"))
    assert raw_rec["statement_closure_excluded_premises"] == [
        "List.Nodup.notMem",
        "Nat.sqrt_lt_self",
    ]

    # Patch pinned core_ref_sha256 in the receipt to match PINNED_CORE_REF_SHA256 for outcome check
    raw_rec["core_ref_sha256"] = PINNED_CORE_REF_SHA256
    receipt_p.write_text(json.dumps(raw_rec), encoding="utf-8")
    rederive = observed_agenda_decision(live, spec, lb)
    assert evaluate_campaign_outcome(live, spec=spec, rederive=rederive).verified is True

    # Tampering receipt: emptied, shortened, deleted, target-added, or undeclared -> REFUSED!
    for bad_border in (
        [],
        ["List.Nodup.notMem"],
        ["Nat.sqrt_lt_self"],
        ["List.Nodup.notMem", "Nat.add_comm", "Nat.sqrt_lt_self"],
        ["List.Nodup.notMem", "Nat.sqrt_lt_self", "Unknown.Const"],
    ):
        receipt_p.write_text(
            json.dumps({**raw_rec, "statement_closure_excluded_premises": bad_border}),
            encoding="utf-8",
        )
        with pytest.raises(CampaignOutcomeRefusalError, match="host kernel verification receipt"):
            evaluate_campaign_outcome(live, spec=spec, rederive=rederive)
    deleted_field_rec = {
        k: v for k, v in raw_rec.items() if k != "statement_closure_excluded_premises"
    }
    receipt_p.write_text(json.dumps(deleted_field_rec), encoding="utf-8")
    with pytest.raises(CampaignOutcomeRefusalError, match="host kernel verification receipt"):
        evaluate_campaign_outcome(live, spec=spec, rederive=rederive)

    # Corrupt retained _TargetExport.ndjson (even with matching hashes) -> REFUSED!
    saved_decision = rederive(state)
    live_exp = live / "second_kernel_artifacts" / "_TargetExport.ndjson"
    corrupt_bytes = b"{not-valid-ndjson\n"
    live_exp.write_bytes(corrupt_bytes)
    corrupt_sha = hashlib.sha256(corrupt_bytes).hexdigest()
    corrupt_cert = cert.model_copy(update={"export_ndjson_sha256": corrupt_sha})
    corrupt_state = state.model_copy(update={"dual_kernel_receipt": corrupt_cert})
    (live / "state.json").write_text(
        corrupt_state.model_dump_json(indent=2) + "\n", encoding="utf-8"
    )
    receipt_p.write_text(
        json.dumps({**raw_rec, "export_ndjson_sha256": corrupt_sha}),
        encoding="utf-8",
    )
    with pytest.raises(CampaignOutcomeRefusalError, match="host kernel verification receipt"):
        evaluate_campaign_outcome(live, spec=spec, rederive=lambda _s: saved_decision)
