"""Synthetic campaign, NDJSON certificate, and scratch-runner fixtures for host re-derivation."""

from __future__ import annotations

import hashlib
import json
import subprocess
from pathlib import Path

import pytest

from erdos_verifier import ndjson_cert
from erdos_verifier.lock import compute_sha256, create_statement_lock
from math_engine import campaign_outcome_evidence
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
)
from math_engine.exec_core.contracts import BudgetLedger, Mode, StopCode
from scripts import (
    host_nanoda_verify,
    host_stmt_ref,
)

_REAL_SUBPROCESS_RUN = subprocess.run

HEAD_SHA = "a" * 40
IMAGE_DIGEST = "sha256:" + ("b" * 64)
CID_HEX = "c" * 64
PROOF_REL = "proposals/msketch_r001/ComposedProof.lean"
PENDING_REQUEST_REL = "proposals/pending_model_request.json"
NANODA_CFG = (
    json.dumps(
        {"permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "use_stdin": False}
    )
    + "\n"
)
NANODA_OUT = "Checked 2 declarations with no typechecker errors\n"








def synthetic_ndjson(*, cite_excluded: bool = False) -> tuple[bytes, bytes, bytes]:
    """Return minimal valid `(export_bytes, stmt_ref_bytes, core_ref_bytes)` for `def P`."""
    meta = '{"meta":{"format":{"version":"3.1.0"}}}'
    core_recs: list[object] = [
        {"meta": {"format": {"version": "3.1.0"}}},
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"ie": 0, "sort": 0},
    ]
    nids: dict[tuple[str, ...], int] = {(): 0}
    nxt = 10
    qkind = {"Quot": "type", "Quot.mk": "ctor", "Quot.lift": "lift", "Quot.ind": "ind"}
    for decl in ndjson_cert.CORE_PRIMITIVE_DECLARATIONS:
        cur: tuple[str, ...] = ()
        for part in decl.split("."):
            seg = (*cur, part)
            if seg not in nids:
                core_recs.append({"in": nxt, "str": {"pre": nids[cur], "str": part}})
                nids[seg] = nxt
                nxt += 1
            cur = seg
        nid = nids[cur]
        if decl in ndjson_cert.ALLOWED_EXPORT_AXIOM_SET:
            core_recs.append({"axiom": {"name": nid, "levelParams": [], "type": 0}})
        elif decl in qkind:
            core_recs.append(
                {"quot": {"name": nid, "levelParams": [1], "type": 0, "kind": qkind[decl]}}
            )
        else:
            core_recs.append(
                {"def": {"name": nid, "levelParams": [], "type": 0, "value": 0, "safety": "safe"}}
            )
    ref_lines = (
        meta,
        '{"in":1,"str":{"pre":0,"str":"P"}}',
        '{"ie":0,"sort":0}',
        '{"def":{"name":1,"levelParams":[],"type":0,"value":0,"safety":"safe"}}',
    )
    exp_lines = (
        (
            meta,
            '{"in":1,"str":{"pre":0,"str":"P"}}',
            '{"in":2,"str":{"pre":0,"str":"_erdos_verifier_target"}}',
            '{"in":3,"str":{"pre":0,"str":"Nat"}}',
            '{"in":4,"str":{"pre":3,"str":"mul_comm"}}',
            '{"ie":0,"sort":0}',
            '{"ie":1,"const":{"name":1,"us":[]}}',
            '{"ie":2,"const":{"name":4,"us":[]}}',
            '{"def":{"name":1,"levelParams":[],"type":0,"value":0,"safety":"safe"}}',
            '{"def":{"name":4,"levelParams":[],"type":0,"value":0,"safety":"safe"}}',
            '{"thm":{"name":2,"levelParams":[],"type":1,"value":2}}',
        )
        if cite_excluded
        else (
            meta,
            '{"in":1,"str":{"pre":0,"str":"P"}}',
            '{"in":2,"str":{"pre":0,"str":"_erdos_verifier_target"}}',
            '{"ie":0,"sort":0}',
            '{"ie":1,"const":{"name":1,"us":[]}}',
            '{"def":{"name":1,"levelParams":[],"type":0,"value":0,"safety":"safe"}}',
            '{"thm":{"name":2,"levelParams":[],"type":1,"value":1}}',
        )
    )
    core_bytes = ("\n".join(json.dumps(r) for r in core_recs) + "\n").encode("utf-8")
    return (
        ("\n".join(exp_lines) + "\n").encode("utf-8"),
        ("\n".join(ref_lines) + "\n").encode("utf-8"),
        core_bytes,
    )


def lean_base_dir(tmp_path: Path) -> Path:
    """Return `/opt/erdos-lean` when present, else create a synthetic Lean base directory."""
    real_lb = Path("/opt/erdos-lean")
    if real_lb.is_dir() and (real_lb / "lean-toolchain").is_file():
        return real_lb
    lb = tmp_path / "lean_base"
    lb.mkdir(parents=True, exist_ok=True)
    (lb / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
    (lb / "lake-manifest.json").write_text('{"version": 7}\n', encoding="utf-8")
    return lb


def init_live_campaign(
    tmp_path: Path,
    *,
    slug: str = "rederive_demo",
    prior_audited_proof_sha: str | None = None,
) -> tuple[Path, Path, CampaignTargetSpec, Path]:
    """Create a minimal host-owned live campaign dir before a container pass."""
    lb = lean_base_dir(tmp_path)
    repo = tmp_path / "repo"
    live = repo / "campaigns" / slug
    live.mkdir(parents=True, exist_ok=True)
    (live / "Statement.lean").write_text("def P : Prop := True\n", encoding="utf-8")
    stmt_sha = compute_sha256(live / "Statement.lean")

    spec = CampaignTargetSpec(
        slug=slug,
        problem_id="mathlib:Nat.add_comm",
        variant="calibration",
        canonical_module="Statement",
        canonical_prop="P",
        statement_summary="P",
        calibration_mode=True,
        canonical_writer_host="worker-a",
        prior_art_query="q",
        statement_relative_paths=("Statement.lean",),
        primary_source_url="https://example.test/p",
        primary_source_locator="L",
        proposer_id="model_sketch_proposer",
        retrieval_excluded_premises=("Nat.mul_comm",),
    )
    (live / "spec.json").write_text(spec.model_dump_json(indent=2) + "\n", encoding="utf-8")
    lock = create_statement_lock(
        root_dir=live,
        problem_id=spec.problem_id,
        variant=spec.variant,
        canonical_module=spec.canonical_module,
        canonical_prop=spec.canonical_prop,
        lean_toolchain=(lb / "lean-toolchain").read_text(encoding="utf-8").strip(),
        lake_manifest_sha256=compute_sha256(lb / "lake-manifest.json"),
        relative_paths=spec.statement_relative_paths,
        primary_source_url=spec.primary_source_url,
        primary_source_locator=spec.primary_source_locator,
    )
    (live / "lock.json").write_text(lock.model_dump_json(indent=2) + "\n", encoding="utf-8")
    closure_sha = lock_closure_sha256(lock)
    rb = SemanticReadbackReceipt(
        statement_sha256=stmt_sha,
        readback_sha256=stmt_sha,
        lock_closure_sha256=closure_sha,
        reviewer_id="codex",
        verdict="GO",
        summary="matches P",
    )
    (live / "readback_receipt.json").write_text(rb.model_dump_json(indent=2) + "\n", "utf-8")
    write_campaign_metadata(
        live, CampaignTelemetryMetadata(slug=slug, spec_sha256=compute_spec_sha256(spec))
    )
    dag = GoalDAG(
        root_id="root",
        nodes=(GoalNode(node_id="root", kind="root", status="active", statement="P"),),
        edges=(),
    )
    pre_state = CampaignState(
        slug=slug,
        canonical_writer_host="worker-a",
        calibration_mode=True,
        novelty_claim_allowed=False,
        statement_lock=lock,
        readback_receipt=rb,
        prior_art_screened=True,
        mathlib_recon_passed=True,
        finite_probe_completed=True,
        goal_dag=dag,
        sealed_artifact_sha256=prior_audited_proof_sha,
        final_audit_passed=prior_audited_proof_sha is not None,
        final_audit_artifact_sha256=prior_audited_proof_sha,
        budget_ledger=BudgetLedger(
            max_actions=10,
            max_wall_seconds=60.0,
            max_storage_bytes=1 << 20,
            max_tokens=1 << 20,
        ),
        revision=1,
    )
    (live / "state.json").write_text(pre_state.model_dump_json(indent=2) + "\n", "utf-8")
    (live / "journal.jsonl").write_text("", encoding="utf-8")
    return repo, live, spec, lb


def populate_certified_scratch(
    scratch_dir: Path,
    *,
    spec: CampaignTargetSpec,
    export_bytes: bytes,
    final_mode: Mode = Mode.PAUSED,
    final_activity: str | None = "ADVERSARIAL_AUDIT",
    final_stop_code: StopCode = StopCode.PAUSED_AWAITING_PROPOSAL,
    final_audit_passed: bool = False,
    final_audit_artifact_sha256: str | None = None,
    quarantine_reason: str | None = None,
    drop_readback: bool = False,
    drop_lean_receipt: bool = False,
    drop_sealed_artifact_rel_path: bool = False,
    forge_container_scorecard: bool = False,
    wrong_summary_artifact: bool = False,
) -> str:
    """Populate `scratch_dir` with a certified campaign pass and return `proof_sha`."""
    pre_state = CampaignState.model_validate_json((scratch_dir / "state.json").read_text("utf-8"))
    stmt_sha = pre_state.primary_statement_sha256()
    closure_sha = pre_state.current_lock_closure_sha256()
    assert stmt_sha is not None and closure_sha is not None

    proof_text = "import Statement\ntheorem target_proof : P := trivial\n"
    proof_path = scratch_dir / PROOF_REL
    proof_path.parent.mkdir(parents=True, exist_ok=True)
    proof_path.write_text(proof_text, encoding="utf-8")
    proof_sha = compute_sha256(proof_path)

    blob_rel = f"sealed_artifacts/{proof_sha}.blob"
    (scratch_dir / blob_rel).parent.mkdir(parents=True, exist_ok=True)
    (scratch_dir / blob_rel).write_text(proof_text, encoding="utf-8")

    cert_dir = scratch_dir / "second_kernel_artifacts"
    cert_dir.mkdir(exist_ok=True)
    exp_f = cert_dir / "_TargetExport.ndjson"
    cfg_f = cert_dir / "nanoda_config.json"
    out_f = cert_dir / "nanoda.stdout.txt"
    exp_f.write_bytes(export_bytes)
    cfg_f.write_text(NANODA_CFG, encoding="utf-8")
    out_f.write_text(NANODA_OUT, encoding="utf-8")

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
        export_ndjson_sha256=compute_sha256(exp_f),
        config_json_sha256=compute_sha256(cfg_f),
        kernel_stdout_sha256=compute_sha256(out_f),
    )
    dag = pre_state.goal_dag
    if not any(n.node_id == "formal_proof" for n in dag.nodes):
        node = GoalNode(
            node_id="formal_proof", kind="formalization", status="proved", statement="P"
        )
        edge = ObligationEdge(
            source_id="formal_proof", dependent_user_id="root", obligation_kind="entails"
        )
        dag = dag.with_node(node).with_edge(edge)
    audit_sha = (
        proof_sha
        if final_audit_passed and final_audit_artifact_sha256 is None
        else final_audit_artifact_sha256
    )
    post_state = pre_state.model_copy(
        update={
            "readback_receipt": None if drop_readback else pre_state.readback_receipt,
            "goal_dag": dag,
            "lean_status": "full",
            "sealed_artifact_rel_path": None if drop_sealed_artifact_rel_path else PROOF_REL,
            "sealed_artifact_sha256": proof_sha,
            "sealed_blob_rel_path": blob_rel,
            "dual_kernel_receipt": cert,
            "final_audit_passed": final_audit_passed,
            "final_audit_artifact_sha256": audit_sha,
            "quarantine_reason": quarantine_reason,
            "active_activity": final_activity,
            "revision": pre_state.revision + 1,
        }
    )
    (scratch_dir / "state.json").write_text(post_state.model_dump_json(indent=2) + "\n", "utf-8")
    (scratch_dir / "journal.jsonl").write_text("\n", encoding="utf-8")

    summary = CampaignRunSummary(
        slug=spec.slug,
        final_mode=final_mode.value,
        final_activity=final_activity,
        final_stop_code=final_stop_code.value,
        statement_sha256=stmt_sha,
        lock_closure_sha256=closure_sha,
        prior_art_hits=0,
        prior_art_gaps=0,
        mathlib_all_present=True,
        lean_report_passed=True,
        sealed_artifact_sha256=("0" * 64) if wrong_summary_artifact else proof_sha,
        revision=post_state.revision,
    )
    (scratch_dir / "run_summary.json").write_text(summary.model_dump_json(indent=2) + "\n", "utf-8")
    if not drop_lean_receipt:
        rep = SharedLeanVerificationReport(
            problem_id=spec.problem_id,
            proof_module="ComposedSketchProof",
            proof_declaration="target_proof",
            canonical_prop=spec.canonical_prop,
            lock_verified=True,
            static_findings=(),
            all_owned_expr_passed=True,
            stock_replay_passed=True,
            forbidden_constants_checked=("Nat.add_comm", "Nat.mul_comm"),
            passed=True,
            stdout="",
            stderr="",
        )
        (scratch_dir / "lean_verification_receipt.json").write_text(
            rep.model_dump_json(indent=2) + "\n", encoding="utf-8"
        )
    if forge_container_scorecard:
        (scratch_dir / "scorecard.json").write_text(
            json.dumps({"outcome_class": "complete_theorem", "verified": True}) + "\n", "utf-8"
        )
    return proof_sha


def wire_synthetic_host_kernel(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, *, stmt_ref_bytes: bytes, core_ref_bytes: bytes
) -> tuple[str, str]:
    """Wire host kernel verification stubs to synthetic statement/core NDJSON fixtures."""
    ref_path = tmp_path / "stmt_ref.ndjson"
    core_path = tmp_path / "core_ref.ndjson"
    ref_path.write_bytes(stmt_ref_bytes)
    core_path.write_bytes(core_ref_bytes)
    core_sha = hashlib.sha256(core_ref_bytes).hexdigest()
    ref_sha = hashlib.sha256(stmt_ref_bytes).hexdigest()

    for mod in (
        host_stmt_ref,
        host_nanoda_verify,
        ndjson_cert,
        campaign_outcome_evidence,
    ):
        monkeypatch.setattr(mod, "PINNED_CORE_REF_SHA256", core_sha)
    monkeypatch.setattr(host_nanoda_verify, "run_host_nanoda_check", lambda _b, **_kw: NANODA_OUT)
    monkeypatch.setattr(
        host_nanoda_verify, "export_sealed_statement_reference", lambda **_kw: ref_path
    )
    monkeypatch.setattr(
        host_nanoda_verify, "export_core_primitives_reference", lambda **_kw: core_path
    )
    return ref_sha, core_sha
