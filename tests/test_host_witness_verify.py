"""Boundary and adversarial tests for host-side exact-witness verification."""

from __future__ import annotations

import hashlib
import shutil
import subprocess
from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256, create_statement_lock
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.brain.state import (
    CampaignState,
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
    host_witness_verify,
)
from scripts.host_nanoda_verify import HostVerificationError
from scripts.host_witness_verify import (
    HostWitnessVerdict,
    assert_witness_commit_allowed,
    extract_exact_witness_spec,
    run_host_witness_check,
    verify_witness_scratch_bundle,
    write_host_witness_verification_receipt,
)
from tests.host_rederive_fixtures import (
    HEAD_SHA,
    IMAGE_DIGEST,
    lean_base_dir,
)


def _init_witness_campaign(
    tmp_path: Path, *, slug: str = "wit_iso"
) -> tuple[Path, Path, CampaignTargetSpec, str]:
    repo = tmp_path / "repo"
    live = repo / "campaigns" / slug
    live.mkdir(parents=True)
    (repo / "docker" / "lean-base").mkdir(parents=True)
    tc_path = Path(__file__).resolve().parents[1] / "docker" / "lean-base" / "lean-toolchain"
    (repo / "docker" / "lean-base" / "lean-toolchain").write_text(
        tc_path.read_text(encoding="utf-8"), encoding="utf-8"
    )
    (live / "Statement.lean").write_text("def P : Prop := True\n", encoding="utf-8")
    wit_bytes = b'{"counterexample": [2, 3, 5]}\n'
    (live / "witness.json").write_bytes(wit_bytes)
    wit_sha = hashlib.sha256(wit_bytes).hexdigest()

    spec = CampaignTargetSpec(
        slug=slug,
        problem_id=f"erdos-{slug}",
        variant="main",
        statement_summary="Exact-witness boundary test",
        infinite_domain=False,
        calibration_mode=True,
        canonical_writer_host="worker-a",
        canonical_module="Statement",
        canonical_prop="P",
        statement_relative_paths=("Statement.lean",),
        primary_source_url="https://example.test/wit",
        primary_source_locator="L1",
        prior_art_query="wit",
        exact_witness_file_rel="witness.json",
        exact_witness_verifier_cmd=("python3", "scripts/check_wit.py"),
    )
    (live / "spec.json").write_text(spec.model_dump_json(indent=2) + "\n", encoding="utf-8")
    lb = lean_base_dir(tmp_path)
    manifest_sha = compute_sha256(lb / "lake-manifest.json")
    tc = (lb / "lean-toolchain").read_text(encoding="utf-8").strip()
    lock = create_statement_lock(
        root_dir=live,
        problem_id=spec.problem_id,
        variant=spec.variant,
        canonical_module=spec.canonical_module,
        canonical_prop=spec.canonical_prop,
        lean_toolchain=tc,
        lake_manifest_sha256=manifest_sha,
        relative_paths=spec.statement_relative_paths,
        primary_source_url=spec.primary_source_url,
        primary_source_locator=spec.primary_source_locator,
    )
    (live / "lock.json").write_text(lock.model_dump_json(indent=2) + "\n", encoding="utf-8")
    stmt_sha = lock.statement_files[0].sha256
    closure_sha = lock_closure_sha256(lock)
    init_state = CampaignState(
        slug=slug,
        canonical_writer_host="worker-a",
        calibration_mode=True,
        novelty_claim_allowed=False,
        statement_lock=lock,
        readback_receipt=SemanticReadbackReceipt(
            statement_sha256=stmt_sha,
            readback_sha256=stmt_sha,
            lock_closure_sha256=closure_sha,
            reviewer_id="codex",
            verdict="GO",
            summary="ok",
        ),
        prior_art_screened=True,
        mathlib_recon_passed=True,
        finite_probe_completed=False,
        goal_dag=GoalDAG(
            root_id="root",
            nodes=(
                GoalNode(
                    node_id="root",
                    kind="root",
                    status="active",
                    statement="P",
                    infinite_domain=False,
                ),
            ),
            edges=(),
        ),
        budget_ledger=BudgetLedger(
            max_actions=10, max_wall_seconds=60.0, max_storage_bytes=10**6, max_tokens=10**6
        ),
    )
    (live / "state.json").write_text(init_state.model_dump_json(indent=2) + "\n", encoding="utf-8")
    write_campaign_metadata(
        live, CampaignTelemetryMetadata(slug=slug, spec_sha256=compute_spec_sha256(spec))
    )
    return repo, live, spec, wit_sha


def _populate_witness_scratch(
    scratch: Path,
    spec: CampaignTargetSpec,
    wit_sha: str,
    *,
    audited: bool = True,
    add_mixed_export: bool = False,
) -> None:
    cur = CampaignState.model_validate_json((scratch / "state.json").read_text(encoding="utf-8"))
    wit_bytes = (scratch / "witness.json").read_bytes()
    (scratch / "sealed_artifacts").mkdir(exist_ok=True)
    blob_rel = f"sealed_artifacts/{wit_sha}.blob"
    (scratch / blob_rel).write_bytes(wit_bytes)
    dag = cur.goal_dag.with_node(
        GoalNode(
            node_id="exact_witness",
            kind="counterexample_probe",
            status="proved",
            statement="P",
            evidence_paths=("witness.json",),
        )
    ).with_edge(
        ObligationEdge(
            source_id="exact_witness", dependent_user_id="root", obligation_kind="refutes"
        )
    )
    st = cur.model_copy(
        update={
            "revision": cur.revision + 1,
            "finite_probe_completed": True,
            "goal_dag": dag,
            "sealed_artifact_sha256": wit_sha,
            "sealed_artifact_rel_path": "witness.json",
            "sealed_blob_rel_path": blob_rel,
            "dual_kernel_receipt": None,
            "final_audit_passed": audited,
            "final_audit_artifact_sha256": wit_sha if audited else None,
            "active_activity": "ADVERSARIAL_AUDIT",
        }
    )
    (scratch / "state.json").write_text(st.model_dump_json(indent=2) + "\n", encoding="utf-8")
    pres = PreservedReceipt(
        kind="exact_witness",
        problem_id=spec.problem_id,
        run_id="r1",
        head_sha=HEAD_SHA,
        verified=True,
        artifact_sha256=wit_sha,
        detail="container witness ok",
    )
    (scratch / "exact_witness_receipt.json").write_text(
        pres.model_dump_json(indent=2) + "\n", encoding="utf-8"
    )
    stmt_sha = cur.primary_statement_sha256()
    closure_sha = cur.current_lock_closure_sha256()
    assert stmt_sha is not None and closure_sha is not None
    summary = CampaignRunSummary(
        slug=spec.slug,
        final_mode=Mode.COMPLETE.value if audited else Mode.PAUSED.value,
        final_activity="ADVERSARIAL_AUDIT",
        final_stop_code=(
            StopCode.GOAL_VERIFIED.value if audited else StopCode.PAUSED_AWAITING_PROPOSAL.value
        ),
        statement_sha256=stmt_sha,
        lock_closure_sha256=closure_sha,
        prior_art_hits=0,
        prior_art_gaps=0,
        mathlib_all_present=True,
        witness_verified=True,
        sealed_artifact_sha256=wit_sha,
        revision=st.revision,
    )
    (scratch / "run_summary.json").write_text(
        summary.model_dump_json(indent=2) + "\n", encoding="utf-8"
    )
    if add_mixed_export:
        (scratch / "second_kernel_artifacts").mkdir(exist_ok=True)
        (scratch / "second_kernel_artifacts" / "_TargetExport.ndjson").write_text(
            "{}\n", encoding="utf-8"
        )




def test_witness_verify_unit_guards_forged_host_receipt_and_docker_commands(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Cover spec validation, tampered blobs, forged host receipt, mixed verdicts, & docker cmds."""
    repo, live, spec, wit_sha = _init_witness_campaign(tmp_path / "unit", slug="wit_unit")
    assert extract_exact_witness_spec(None) is None
    with pytest.raises(HostVerificationError, match="Unsafe witness relative path"):
        extract_exact_witness_spec(
            {
                "problem_id": "p",
                "exact_witness_file_rel": "../escape.json",
                "exact_witness_verifier_cmd": ["python3"],
            }
        )
    with pytest.raises(HostVerificationError, match="bad token"):
        extract_exact_witness_spec(
            {
                "problem_id": "p",
                "exact_witness_file_rel": "w.json",
                "exact_witness_verifier_cmd": ["python3", ""],
            }
        )

    # Uncertified scratch returns claimed_witness=False.
    sc0 = tmp_path / "sc0"
    shutil.copytree(live, sc0)
    v0 = verify_witness_scratch_bundle(
        scratch_dir=sc0,
        live_campaign_dir=live,
        repo_root=repo,
        host="local",
        image_ref=IMAGE_DIGEST,
    )
    assert v0.verified is False and v0.claimed_witness is False

    # Tampered blob or mismatched sealed_artifact_sha256 -> refused.
    sc_bad = tmp_path / "sc_bad"
    shutil.copytree(live, sc_bad)
    _populate_witness_scratch(sc_bad, spec, wit_sha)
    (sc_bad / "sealed_artifacts" / f"{wit_sha}.blob").write_bytes(b"corrupt\n")
    with pytest.raises(HostVerificationError, match="Sealed witness blob SHA-256 mismatch"):
        verify_witness_scratch_bundle(
            scratch_dir=sc_bad,
            live_campaign_dir=live,
            repo_root=repo,
            host="local",
            image_ref=IMAGE_DIGEST,
            witness_verifier=lambda *_a, **_k: (True, "ok"),
        )
    with pytest.raises(HostVerificationError, match="without passing host-side exact-witness"):
        assert_witness_commit_allowed(sc_bad, live, None)
    with pytest.raises(HostVerificationError, match="unverified verdict"):
        write_host_witness_verification_receipt(
            live, HostWitnessVerdict(verified=False, claimed_witness=False)
        )

    # Local & remote run_host_witness_check build offline read-only isolated docker commands.
    seen_cmds: list[list[str]] = []

    def _fake_subproc(cmd: list[str], **_kw: object) -> subprocess.CompletedProcess[object]:
        seen_cmds.append(cmd)
        if cmd[0] == "ssh":
            return subprocess.CompletedProcess(cmd, 0, b"remote ok\n", b"")
        return subprocess.CompletedProcess(cmd, 0, "local ok\n", "")

    monkeypatch.setattr(subprocess, "run", _fake_subproc)
    monkeypatch.setattr(host_witness_verify, "push_tar", lambda *_a, **_k: None)
    ok_l, det_l = run_host_witness_check(
        ("python3", "check.py"),
        live / "witness.json",
        live_campaign_dir=live,
        repo_root=repo,
        host="local",
        image_ref=IMAGE_DIGEST,
    )
    assert ok_l is True and det_l == "local ok"
    assert "--network=none" in seen_cmds[0] and "--read-only" in seen_cmds[0]
    assert f"{live.resolve()}:/witness:ro" in seen_cmds[0]

    ok_r, det_r = run_host_witness_check(
        ("python3", "check.py"),
        live / "witness.json",
        live_campaign_dir=live,
        repo_root=repo,
        host="worker-a",
        image_ref=IMAGE_DIGEST,
    )
    assert ok_r is True and det_r == "remote ok"
    assert seen_cmds[1][0] == "ssh" and "--network=none --read-only" in seen_cmds[1][-1]

    # Timeout handling returns (False, ...).
    def _timeout_subproc(cmd: list[str], **_kw: object) -> subprocess.CompletedProcess[object]:
        raise subprocess.TimeoutExpired(cmd=cmd, timeout=1)

    monkeypatch.setattr(subprocess, "run", _timeout_subproc)
    ok_t, det_t = run_host_witness_check(
        ("python3", "check.py"),
        live / "witness.json",
        live_campaign_dir=live,
        repo_root=repo,
        host="local",
        image_ref=IMAGE_DIGEST,
    )
    assert ok_t is False and "timed out" in det_t
