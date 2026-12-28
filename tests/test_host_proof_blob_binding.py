"""Boundary and broken-invariant tests for host receipt proof_blob_sha256 binding."""

from __future__ import annotations

import hashlib
import json
import shutil
from pathlib import Path

import pytest
from pydantic import ValidationError

from math_engine import campaign_outcome_evidence, scorecard, scorecard_models
from math_engine.campaign_outcome import (
    CampaignOutcomeRefusalError,
    evaluate_campaign_outcome,
    evaluate_host_certified_outcome,
    load_campaign_spec,
    observed_agenda_decision,
)
from math_engine.exec_core.contracts import Mode, StopCode
from math_engine.host_verification_models import HostKernelVerificationReceipt
from math_engine.scorecard import (
    build_campaign_scorecard,
    load_solve_scorecard,
)
from math_engine.scorecard_models import compute_scorecard_sha256
from scripts.host_nanoda_verify import (
    HostVerificationVerdict,
    verify_certified_scratch_bundle,
    write_host_verification_receipt,
)
from scripts.host_stmt_ref import HostVerificationError
from tests.campaign_fixtures import bind_calibration
from tests.host_rederive_fixtures import (
    init_live_campaign,
    populate_certified_scratch,
    synthetic_ndjson,
    wire_synthetic_host_kernel,
)

_OPT_LEAN = Path("/opt/erdos-lean")
_REPO_ROOT = Path(__file__).resolve().parent.parent


def test_host_receipt_schema_v2_description_refuses_v1_and_preserves_old_scorecards(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Schema v1 host receipts are refused; field description is explicit; old cards stay valid."""
    desc = HostKernelVerificationReceipt.model_fields["proof_blob_sha256"].description
    assert desc is not None
    assert "state.json" in desc and "does not mean the host compiled the export" in desc

    hist_bound = bind_calibration(tmp_path / "old_card")
    hist_spec = load_campaign_spec(hist_bound.campaign_dir)
    fresh_card = build_campaign_scorecard(
        hist_bound.campaign_dir,
        spec=hist_spec,
        rederive=observed_agenda_decision(
            hist_bound.campaign_dir, hist_spec, hist_bound.lean_base_dir
        ),
    )
    raw_old = json.loads(fresh_card.model_dump_json())
    raw_old.pop("host_kernel_verification", None)
    old_model = scorecard_models.SolveScorecard.model_validate_json(json.dumps(raw_old))
    raw_old["scorecard_sha256"] = compute_scorecard_sha256(old_model)
    old_card_path = tmp_path / "old_scorecard.json"
    old_card_path.write_text(json.dumps(raw_old), encoding="utf-8")
    old_card = load_solve_scorecard(old_card_path)
    assert old_card.host_kernel_verification is None

    exp_b, ref_b, core_b = synthetic_ndjson(cite_excluded=False)
    wire_synthetic_host_kernel(monkeypatch, tmp_path, stmt_ref_bytes=ref_b, core_ref_bytes=core_b)
    _, live, spec, lb = init_live_campaign(tmp_path / "v1_refuse", slug="v1_refuse")
    proof_sha = populate_certified_scratch(
        live,
        spec=spec,
        export_bytes=exp_b,
        final_mode=Mode.COMPLETE,
        final_activity="ADVERSARIAL_AUDIT",
        final_stop_code=StopCode.GOAL_VERIFIED,
        final_audit_passed=True,
    )
    verdict = verify_certified_scratch_bundle(
        scratch_dir=live,
        live_campaign_dir=live,
        repo_root=_REPO_ROOT,
        nanoda_checker=lambda *_a, **_kw: "no typechecker errors",
        statement_exporter=lambda **_kw: tmp_path / "stmt_ref.ndjson",
        core_exporter=lambda **_kw: tmp_path / "core_ref.ndjson",
        expected_core_ref_sha256=hashlib.sha256(core_b).hexdigest(),
    )
    receipt_path = write_host_verification_receipt(live, verdict)
    raw = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert raw["schema_version"] == 2 and raw["proof_blob_sha256"] == proof_sha

    v1_payload = {k: v for k, v in raw.items() if k != "proof_blob_sha256"}
    v1_payload["schema_version"] = 1
    with pytest.raises(ValidationError):
        HostKernelVerificationReceipt.model_validate(v1_payload)

    receipt_path.write_text(json.dumps(v1_payload), encoding="utf-8")
    rederive = observed_agenda_decision(live, spec, lb)
    with pytest.raises(CampaignOutcomeRefusalError, match="host kernel verification receipt"):
        evaluate_campaign_outcome(live, spec=spec, rederive=rederive)


def test_producer_fails_closed_on_missing_malformed_wrong_blob_on_lean_only(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Lean claims fail closed on missing/malformed/wrong/non-UTF-8 blobs; witness route stays."""
    exp_b, ref_b, core_b = synthetic_ndjson(cite_excluded=False)
    wire_synthetic_host_kernel(monkeypatch, tmp_path, stmt_ref_bytes=ref_b, core_ref_bytes=core_b)
    _, live, spec, _ = init_live_campaign(tmp_path / "prod_fail", slug="prod_fail")
    scratch = tmp_path / "scratch_prod"
    shutil.copytree(live, scratch)
    proof_sha = populate_certified_scratch(
        scratch,
        spec=spec,
        export_bytes=exp_b,
        final_mode=Mode.PAUSED,
        final_activity="ADVERSARIAL_AUDIT",
        final_stop_code=StopCode.PAUSED_AWAITING_PROPOSAL,
        final_audit_passed=False,
    )
    stmt_ref = tmp_path / "stmt_ref.ndjson"
    core_ref = tmp_path / "core_ref.ndjson"
    core_sha = hashlib.sha256(core_b).hexdigest()

    def _run_verify() -> HostVerificationVerdict:
        return verify_certified_scratch_bundle(
            scratch_dir=scratch,
            live_campaign_dir=live,
            repo_root=_REPO_ROOT,
            nanoda_checker=lambda *_a, **_kw: "no typechecker errors",
            statement_exporter=lambda **_kw: stmt_ref,
            core_exporter=lambda **_kw: core_ref,
            expected_core_ref_sha256=core_sha,
        )

    orig_state = (scratch / "state.json").read_text(encoding="utf-8")
    blob_path = scratch / "sealed_artifacts" / f"{proof_sha}.blob"
    orig_blob = blob_path.read_bytes()

    # 1) Missing sealed_artifact_sha256 on Lean claim -> refused
    st = json.loads(orig_state)
    st["sealed_artifact_sha256"] = None
    (scratch / "state.json").write_text(json.dumps(st), encoding="utf-8")
    with pytest.raises(HostVerificationError, match="missing valid 64-hex sealed_artifact_sha256"):
        _run_verify()

    # 2) Malformed sealed_artifact_sha256 -> refused
    st["sealed_artifact_sha256"] = "not-a-hex-digest"
    (scratch / "state.json").write_text(json.dumps(st), encoding="utf-8")
    with pytest.raises(HostVerificationError, match="missing valid 64-hex sealed_artifact_sha256"):
        _run_verify()

    # 2b) Wrong, missing, or traversal sealed_blob_rel_path on Lean claim -> refused
    for bad_rel in ("sealed_artifacts/other.blob", None, "sealed_artifacts/../escape.blob"):
        st_rel = json.loads(orig_state)
        if bad_rel is None:
            st_rel.pop("sealed_blob_rel_path", None)
        else:
            st_rel["sealed_blob_rel_path"] = bad_rel
        (scratch / "state.json").write_text(json.dumps(st_rel), encoding="utf-8")
        with pytest.raises(HostVerificationError, match="sealed_blob_rel_path must equal"):
            _run_verify()

    # 3) Mismatched blob content -> refused
    (scratch / "state.json").write_text(orig_state, encoding="utf-8")
    blob_path.write_text("-- tampered proof text\n", encoding="utf-8")
    with pytest.raises(HostVerificationError, match="Sealed proof blob SHA-256 mismatch"):
        _run_verify()

    # 4) Symlinked blob -> refused
    other_blob = tmp_path / "other.blob"
    other_blob.write_bytes(orig_blob)
    blob_path.unlink()
    blob_path.symlink_to(other_blob)
    with pytest.raises(HostVerificationError, match="Expected regular file"):
        _run_verify()
    blob_path.unlink()

    # 5) Non-UTF-8 blob whose digest matches state.json -> refused fail-closed
    bad_utf8 = b"\xff\xfe\x00\x80"
    bad_utf8_sha = hashlib.sha256(bad_utf8).hexdigest()
    (scratch / "sealed_artifacts" / f"{bad_utf8_sha}.blob").write_bytes(bad_utf8)
    st_bad = json.loads(orig_state)
    st_bad["sealed_artifact_sha256"] = bad_utf8_sha
    st_bad["sealed_blob_rel_path"] = f"sealed_artifacts/{bad_utf8_sha}.blob"
    (scratch / "state.json").write_text(json.dumps(st_bad), encoding="utf-8")
    with pytest.raises(HostVerificationError, match="not valid UTF-8"):
        _run_verify()
    (scratch / "sealed_artifacts" / f"{bad_utf8_sha}.blob").unlink()

    # Restore valid state + blob
    (scratch / "state.json").write_text(orig_state, encoding="utf-8")
    blob_path.write_bytes(orig_blob)

    # 6) write_host_verification_receipt refuses missing/malformed proof_blob_sha256
    with pytest.raises(HostVerificationError, match="without valid 64-hex proof_blob_sha256"):
        write_host_verification_receipt(
            live,
            HostVerificationVerdict(
                verified=True, claimed_certified=True, detail="ok", proof_blob_sha256=None
            ),
        )

    # 7) Pure exact-witness scratch still delegates cleanly without requiring a Lean proof blob
    wit_scratch = tmp_path / "wit_scratch"
    wit_scratch.mkdir()
    (wit_scratch / "state.json").write_text(
        json.dumps(
            {
                "mode": Mode.COMPLETE.value,
                "sealed_artifact_sha256": "b" * 64,
                "dual_kernel_receipt": None,
            }
        ),
        encoding="utf-8",
    )
    delegated = verify_certified_scratch_bundle(
        scratch_dir=wit_scratch,
        live_campaign_dir=live,
        repo_root=_REPO_ROOT,
        allow_witness_delegation=True,
    )
    assert delegated.verified is False and delegated.detail == "exact_witness_route_delegated"




def test_broken_invariant_reader_proof_blob_comparison(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Altered proof_blob_sha256 or mutated blob is refused; removing comparison lets it pass."""
    exp_b, ref_b, core_b = synthetic_ndjson(cite_excluded=False)
    wire_synthetic_host_kernel(monkeypatch, tmp_path, stmt_ref_bytes=ref_b, core_ref_bytes=core_b)
    _, live, spec, lb = init_live_campaign(tmp_path / "bi_reader", slug="bi_reader")
    proof_sha = populate_certified_scratch(
        live,
        spec=spec,
        export_bytes=exp_b,
        final_mode=Mode.COMPLETE,
        final_activity="ADVERSARIAL_AUDIT",
        final_stop_code=StopCode.GOAL_VERIFIED,
        final_audit_passed=True,
    )
    verdict = verify_certified_scratch_bundle(
        scratch_dir=live,
        live_campaign_dir=live,
        repo_root=_REPO_ROOT,
        nanoda_checker=lambda *_a, **_kw: "no typechecker errors",
        statement_exporter=lambda **_kw: tmp_path / "stmt_ref.ndjson",
        core_exporter=lambda **_kw: tmp_path / "core_ref.ndjson",
        expected_core_ref_sha256=hashlib.sha256(core_b).hexdigest(),
    )
    rec_path = write_host_verification_receipt(live, verdict)
    rederive = observed_agenda_decision(live, spec, lb)
    ok_outcome = evaluate_campaign_outcome(live, spec=spec, rederive=rederive)
    assert ok_outcome.verified is True
    saved_decision = rederive(ok_outcome.state)

    # Negative 1: mutated regular blob on disk refused both by agenda AND directly by host reader
    blob_path = live / "sealed_artifacts" / f"{proof_sha}.blob"
    orig_blob = blob_path.read_bytes()
    blob_path.write_text("-- tampered on disk\n", encoding="utf-8")
    with pytest.raises(CampaignOutcomeRefusalError, match="Sealed artifact drift"):
        evaluate_campaign_outcome(live, spec=spec, rederive=rederive)
    with pytest.raises(CampaignOutcomeRefusalError, match="host kernel verification receipt"):
        evaluate_campaign_outcome(live, spec=spec, rederive=lambda _s: saved_decision)
    blob_path.write_bytes(orig_blob)

    # Negative 1b: wrong, missing, or traversal sealed_blob_rel_path in state.json -> refused
    state_path = live / "state.json"
    orig_state = state_path.read_text(encoding="utf-8")
    for bad_rel in ("sealed_artifacts/other.blob", None, "../outside.blob"):
        st_bad = json.loads(orig_state)
        st_bad["sealed_blob_rel_path"] = bad_rel
        state_path.write_text(json.dumps(st_bad), encoding="utf-8")
        with pytest.raises(CampaignOutcomeRefusalError, match="host kernel verification receipt"):
            evaluate_campaign_outcome(live, spec=spec, rederive=lambda _s: saved_decision)
    state_path.write_text(orig_state, encoding="utf-8")

    # Negative 2: altered proof_blob_sha256 inside host_kernel_verification.json
    raw = json.loads(rec_path.read_text(encoding="utf-8"))
    altered_sha = ("0" if proof_sha[0] != "0" else "1") + proof_sha[1:]
    raw["proof_blob_sha256"] = altered_sha
    rec_path.write_text(json.dumps(raw), encoding="utf-8")
    with pytest.raises(CampaignOutcomeRefusalError, match="host kernel verification receipt"):
        evaluate_campaign_outcome(live, spec=spec, rederive=rederive)
    with pytest.raises(CampaignOutcomeRefusalError, match="host kernel verification receipt"):
        evaluate_host_certified_outcome(
            live, spec=spec, rederive=rederive, authorized_final_audit_shas=(proof_sha,)
        )

    # Broken-invariant: removing ONLY the reader's proof_blob check lets the altered receipt pass
    monkeypatch.setattr(
        campaign_outcome_evidence, "proof_blob_matches_host_receipt", lambda *_a, **_kw: True
    )
    assert evaluate_campaign_outcome(live, spec=spec, rederive=rederive).verified is True


def test_broken_invariant_scorecard_proof_blob_comparison(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Scorecard with altered host_kernel_verification.proof_blob_sha256 is refused on load."""
    exp_b, ref_b, core_b = synthetic_ndjson(cite_excluded=False)
    wire_synthetic_host_kernel(monkeypatch, tmp_path, stmt_ref_bytes=ref_b, core_ref_bytes=core_b)
    _, live, spec, lb = init_live_campaign(tmp_path / "bi_card", slug="bi_card")
    proof_sha = populate_certified_scratch(
        live,
        spec=spec,
        export_bytes=exp_b,
        final_mode=Mode.COMPLETE,
        final_activity="ADVERSARIAL_AUDIT",
        final_stop_code=StopCode.GOAL_VERIFIED,
        final_audit_passed=True,
    )
    verdict = verify_certified_scratch_bundle(
        scratch_dir=live,
        live_campaign_dir=live,
        repo_root=_REPO_ROOT,
        nanoda_checker=lambda *_a, **_kw: "no typechecker errors",
        statement_exporter=lambda **_kw: tmp_path / "stmt_ref.ndjson",
        core_exporter=lambda **_kw: tmp_path / "core_ref.ndjson",
        expected_core_ref_sha256=hashlib.sha256(core_b).hexdigest(),
    )
    write_host_verification_receipt(live, verdict)
    rederive = observed_agenda_decision(live, spec, lb)
    card = build_campaign_scorecard(live, spec=spec, rederive=rederive)
    assert card.host_kernel_verification is not None

    # Write tampered host_kernel_verification with a freshly recomputed scorecard seal
    card_path = live / "scorecard.json"

    def _write_tampered_card(field: str, value: object) -> None:
        raw_card = json.loads(card.model_dump_json())
        raw_card["host_kernel_verification"][field] = value
        zeroed = json.dumps(
            {**raw_card, "scorecard_sha256": "0" * 64}, separators=(",", ":")
        )
        # Recompute canonical Pydantic compact JSON digest via unvalidated dict round-trip.
        raw_card["scorecard_sha256"] = hashlib.sha256(zeroed.encode("utf-8")).hexdigest()
        card_path.write_text(json.dumps(raw_card, indent=2) + "\n", encoding="utf-8")

    altered_sha = ("0" if proof_sha[0] != "0" else "1") + proof_sha[1:]
    for field, val in (
        ("proof_blob_sha256", altered_sha),
        ("verified", False),
        ("statement_sha256", "f" * 64),
        ("export_ndjson_sha256", "e" * 64),
    ):
        _write_tampered_card(field, val)
        with pytest.raises(ValidationError, match="host_kernel_verification"):
            load_solve_scorecard(card_path)

    # Broken-invariant: removing ONLY the scorecard proof_blob check lets the tampered card load
    monkeypatch.setattr(
        scorecard_models, "_host_kernel_proof_blob_matches", lambda *_a, **_kw: True
    )
    tampered_rec = card.host_kernel_verification.model_copy(
        update={"proof_blob_sha256": altered_sha}
    )
    tampered_card = card.model_copy(update={"host_kernel_verification": tampered_rec})
    re_sealed = tampered_card.model_copy(
        update={"scorecard_sha256": compute_scorecard_sha256(tampered_card)}
    )
    card_path.write_text(re_sealed.model_dump_json(indent=2) + "\n", encoding="utf-8")
    loaded = load_solve_scorecard(card_path)
    assert loaded.host_kernel_verification is not None
    assert loaded.host_kernel_verification.proof_blob_sha256 == altered_sha


def test_broken_invariant_scorecard_builder_proof_blob_comparison(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Card builder checks blob & state path on disk; removing its check lets a bad blob pass."""
    exp_b, ref_b, core_b = synthetic_ndjson(cite_excluded=False)
    wire_synthetic_host_kernel(monkeypatch, tmp_path, stmt_ref_bytes=ref_b, core_ref_bytes=core_b)
    _, live, spec, lb = init_live_campaign(tmp_path / "bi_builder", slug="bi_builder")
    proof_sha = populate_certified_scratch(
        live,
        spec=spec,
        export_bytes=exp_b,
        final_mode=Mode.PAUSED,
        final_activity="ADVERSARIAL_AUDIT",
        final_stop_code=StopCode.PAUSED_AWAITING_PROPOSAL,
        final_audit_passed=False,
    )
    verdict = verify_certified_scratch_bundle(
        scratch_dir=live,
        live_campaign_dir=live,
        repo_root=_REPO_ROOT,
        nanoda_checker=lambda *_a, **_kw: "no typechecker errors",
        statement_exporter=lambda **_kw: tmp_path / "stmt_ref.ndjson",
        core_exporter=lambda **_kw: tmp_path / "core_ref.ndjson",
        expected_core_ref_sha256=hashlib.sha256(core_b).hexdigest(),
    )
    rec_path = write_host_verification_receipt(live, verdict)
    rederive = observed_agenda_decision(live, spec, lb)
    ok_card = build_campaign_scorecard(live, spec=spec, rederive=rederive)
    assert ok_card.host_kernel_verification is not None
    assert ok_card.host_kernel_verification.proof_blob_sha256 == proof_sha

    # Negative 1: wrong, missing, or traversal sealed_blob_rel_path refused by card builder
    state_path = live / "state.json"
    orig_state = state_path.read_text(encoding="utf-8")
    for bad_rel in ("sealed_artifacts/other.blob", None, "../outside.blob"):
        st_bad = json.loads(orig_state)
        st_bad["sealed_blob_rel_path"] = bad_rel
        state_path.write_text(json.dumps(st_bad), encoding="utf-8")
        with pytest.raises(CampaignOutcomeRefusalError, match="proof_blob_sha256 does not match"):
            build_campaign_scorecard(live, spec=spec, rederive=rederive)
    state_path.write_text(orig_state, encoding="utf-8")

    # Negative 2: altered proof_blob_sha256 in host_kernel_verification.json refused by name
    orig_rec = rec_path.read_text(encoding="utf-8")
    raw_rec = json.loads(orig_rec)
    raw_rec["proof_blob_sha256"] = ("0" if proof_sha[0] != "0" else "1") + proof_sha[1:]
    rec_path.write_text(json.dumps(raw_rec), encoding="utf-8")
    with pytest.raises(CampaignOutcomeRefusalError, match="proof_blob_sha256 does not match"):
        build_campaign_scorecard(live, spec=spec, rederive=rederive)
    rec_path.write_text(orig_rec, encoding="utf-8")

    # Negative 3: mutated blob on disk refused by card builder even though JSON hashes match
    blob_path = live / "sealed_artifacts" / f"{proof_sha}.blob"
    blob_path.write_text("-- mutated after host verify\n", encoding="utf-8")
    with pytest.raises(CampaignOutcomeRefusalError, match="proof_blob_sha256 does not match"):
        build_campaign_scorecard(live, spec=spec, rederive=rederive)

    # Broken-invariant: removing ONLY the builder's disk check lets the mutated blob build a card
    monkeypatch.setattr(scorecard, "proof_blob_matches_host_receipt", lambda *_a, **_kw: True)
    bad_card = build_campaign_scorecard(live, spec=spec, rederive=rederive)
    assert bad_card.host_kernel_verification is not None
    assert bad_card.host_kernel_verification.proof_blob_sha256 == proof_sha
