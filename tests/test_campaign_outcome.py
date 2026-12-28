"""Campaign outcomes at the public scorecard owner boundary: real stops, bound completions."""

from __future__ import annotations

import json
from collections.abc import Callable
from pathlib import Path

import pytest
from pydantic import ValidationError

from math_engine.brain import AgendaDecision
from math_engine.brain.state import CampaignState, PriorArtResolutionReceipt
from math_engine.campaign_lock_observe import missing_retained_certificate_files
from math_engine.campaign_metadata import CampaignMetadataFormatError, record_external_inputs
from math_engine.campaign_models import CampaignTargetSpec
from math_engine.campaign_outcome import (
    CampaignOutcomeRefusalError,
    campaign_external_inputs,
    evaluate_campaign_outcome,
    load_campaign_spec,
    observed_agenda_decision,
)
from math_engine.exec_core.contracts import Mode, StepStop, StopCode
from math_engine.outcome_ledger import aggregate_outcome_ledger
from math_engine.outcome_ledger_models import FAMILY_COUNT_FIELD, FamilyOutcomeStats
from math_engine.scorecard import (
    build_campaign_ledger_entry,
    build_campaign_scorecard,
    load_solve_scorecard,
    write_solve_scorecard,
)
from math_engine.scorecard_models import (
    ExternalInputRecord,
    LedgerIntegrityError,
    OutcomeClass,
    SolveScorecard,
    campaign_outcome_class,
)
from tests.campaign_fixtures import (
    RETAINED_CAMPAIGNS,
    BoundCampaign,
    bind_calibration,
    copy_retained,
    load_state,
    load_summary,
    write_state,
    write_summary,
)

# Independent statement of the outcome contract (outcome-audit-contract.md), one row per stop.
_EXPECTED_CLASS: dict[StopCode, OutcomeClass] = {
    StopCode.GOAL_VERIFIED: OutcomeClass.COMPLETE_THEOREM,
    StopCode.PRIOR_ART_VERIFIED: OutcomeClass.NOVELTY_VETO,
    StopCode.OPERATOR_CANCELLED: OutcomeClass.OPERATOR_CANCELLED,
    StopCode.HASH_MISMATCH: OutcomeClass.INTEGRITY_REJECTED,
    StopCode.AXIOM_VIOLATION: OutcomeClass.INTEGRITY_REJECTED,
    StopCode.RECEIPT_MISMATCH: OutcomeClass.INTEGRITY_REJECTED,
    StopCode.PAUSED_BUDGET: OutcomeClass.BUDGET_SUSPENDED,
    StopCode.PAUSED_AWAITING_PROPOSAL: OutcomeClass.AWAITING_EXTERNAL_INPUT,
    StopCode.PAUSED_INFRA_UNAVAILABLE: OutcomeClass.INFRASTRUCTURE_FAILURE,
    StopCode.BRANCH_EXHAUSTED: OutcomeClass.BOUNDED_SEARCH_FAILURE,
    StopCode.OUTCOME_TIMEOUT: OutcomeClass.CENSORED_TIMEOUT,
    StopCode.MACRO_STATE_CYCLE: OutcomeClass.CONTROL_STOP,
    StopCode.REPEATED_CYCLE: OutcomeClass.CONTROL_STOP,
    StopCode.ACTION_LIMIT: OutcomeClass.CONTROL_STOP,
    StopCode.RECOVERY_LIMIT: OutcomeClass.CONTROL_STOP,
    StopCode.ENTRY_REFUSED: OutcomeClass.CONTROL_STOP,
    StopCode.PREREQUISITE_CHANGED: OutcomeClass.CONTROL_STOP,
    StopCode.INTERRUPTED: OutcomeClass.CONTROL_STOP,
}
_EXPECTED_MODE: dict[StopCode, Mode] = {
    **{s: Mode.COMPLETE for s in (StopCode.GOAL_VERIFIED, StopCode.PRIOR_ART_VERIFIED)},
    StopCode.OPERATOR_CANCELLED: Mode.COMPLETE,
    **{
        s: Mode.QUARANTINED
        for s in (StopCode.HASH_MISMATCH, StopCode.AXIOM_VIOLATION, StopCode.RECEIPT_MISMATCH)
    },
}


def _mode_of(stop: StopCode) -> Mode:
    return _EXPECTED_MODE.get(stop, Mode.PAUSED)


def _possible_modes(stop: StopCode) -> set[Mode]:
    """coordinator.apply_stop's mode, its sticky quarantine, and accept_proposal's refusal of
    entry while QUARANTINED or COMPLETE (which returns ENTRY_REFUSED without applying it)."""
    extra = {Mode.COMPLETE} if stop is StopCode.ENTRY_REFUSED else set()
    return {_mode_of(stop), Mode.QUARANTINED} | extra


def _decided(stop: StopCode | None, mode: Mode = Mode.COMPLETE) -> AgendaDecision:
    return AgendaDecision(
        mode=mode,
        activity=None,
        substate=None,
        active_node_id="root",
        stop=StepStop(code=stop, detail=f"fixture {stop.value}") if stop is not None else None,
        release=None,
    )


def _deciding(stop: StopCode) -> Callable[[CampaignState], AgendaDecision]:
    def _rederive(_state: CampaignState) -> AgendaDecision:
        return _decided(stop)

    return _rederive


def _never(state: CampaignState) -> AgendaDecision:
    raise AssertionError(f"a non-completion stop must not be re-derived ({state.slug})")


_DEFAULT_LEAN_BASE = Path("/opt/erdos-lean")


def _build_card(
    cdir: Path, out: Path, *, lean_base_dir: Path = _DEFAULT_LEAN_BASE
) -> SolveScorecard:
    spec = load_campaign_spec(cdir)
    card = build_campaign_scorecard(
        cdir,
        spec=spec,
        rederive=observed_agenda_decision(cdir, spec, lean_base_dir),
    )
    write_solve_scorecard(card, out)
    return card


def _assert_refused(
    cdir: Path, out: Path, code: str, *, lean_base_dir: Path = _DEFAULT_LEAN_BASE
) -> str:
    with pytest.raises(CampaignOutcomeRefusalError) as refusal:
        _build_card(cdir, out, lean_base_dir=lean_base_dir)
    assert not out.exists()
    assert refusal.value.code == code
    return refusal.value.detail


def test_stop_table_covers_the_whole_frozen_vocabulary() -> None:
    assert set(_EXPECTED_CLASS) == set(StopCode)
    for stop in StopCode:
        assert campaign_outcome_class(_mode_of(stop), stop) is _EXPECTED_CLASS[stop]
        quarantined = campaign_outcome_class(Mode.QUARANTINED, stop)
        assert quarantined is OutcomeClass.INTEGRITY_REJECTED
    # Every outcome class, campaign or solver, has its own family count field.
    assert set(FAMILY_COUNT_FIELD) == set(OutcomeClass)
    assert len(set(FAMILY_COUNT_FIELD.values())) == len(OutcomeClass)
    assert set(FAMILY_COUNT_FIELD.values()) <= set(FamilyOutcomeStats.model_fields)


def test_bound_calibration_completes_through_the_public_scorecard_owner(
    tmp_path: Path,
) -> None:
    bound = bind_calibration(tmp_path)
    out = tmp_path / "card.json"
    _build_card(bound.campaign_dir, out, lean_base_dir=bound.lean_base_dir)
    card = load_solve_scorecard(out)
    state = load_state(bound.campaign_dir)
    assert (card.final_mode, card.final_stop_code) == (Mode.COMPLETE, StopCode.GOAL_VERIFIED)
    assert card.outcome_class is OutcomeClass.COMPLETE_THEOREM and card.verified is True
    assert state.readback_receipt is not None and state.sealed_artifact_sha256 is not None
    assert [(r.kind, r.supplied_by, r.evidence_sha256) for r in card.external_inputs] == [
        ("semantic_readback", state.readback_receipt.reviewer_id,
         state.readback_receipt.readback_sha256),
        ("proof_artifact", None, state.sealed_artifact_sha256),
        ("final_audit", None, state.final_audit_artifact_sha256),
    ]
    assert {r.cost_status for r in card.external_inputs} == {"external_untracked"}


@pytest.mark.parametrize(
    ("edit", "error", "message"),
    [
        ({"prior_art_hits": 999}, LedgerIntegrityError, "SHA-256 mismatch"),
        ({"final_mode": "PAUSED"}, ValidationError, "final_mode PAUSED is impossible"),
        ({"outcome_class": "novelty_veto"}, ValidationError, "does not report COMPLETE"),
        ({"verified": False}, ValidationError, "verified must hold exactly"),
        ({"final_stop_code": "NOVELTY_VETO"}, ValidationError, "final_stop_code"),
    ],
)
def test_a_saved_scorecard_replays_only_unaltered(
    tmp_path: Path,
    edit: dict[str, object],
    error: type[Exception],
    message: str,
) -> None:
    bound = bind_calibration(tmp_path)
    out = tmp_path / "card.json"
    _build_card(bound.campaign_dir, out, lean_base_dir=bound.lean_base_dir)
    assert load_solve_scorecard(out).verified is True
    raw = json.loads(out.read_text(encoding="utf-8"))
    raw.update(edit)
    out.write_text(json.dumps(raw), encoding="utf-8")
    with pytest.raises(error, match=message):
        load_solve_scorecard(out)


def test_family_counts_must_account_for_every_attempt() -> None:
    counts = {field: 0 for field in FAMILY_COUNT_FIELD.values()}
    with pytest.raises(ValidationError, match="counts 1 outcomes for 2 attempts"):
        FamilyOutcomeStats.model_validate(
            {
                "family": "campaign",
                "attempted": 2,
                **counts,
                "control_stops": 1,
                "known_retry_total": 0,
                "route_divergence_count": 0,
                "total_measured_wall_ms": 0.0,
            }
        )


def _unlink_export(b: BoundCampaign) -> None:
    (b.campaign_dir / "second_kernel_artifacts" / "_TargetExport.ndjson").unlink()


def _append(rel: str) -> Callable[[BoundCampaign], None]:
    def _tamper(b: BoundCampaign) -> None:
        with (b.campaign_dir / rel).open("ab") as fh:
            fh.write(b"\n-- tampered\n")

    return _tamper


def _tamper_blob(b: BoundCampaign) -> None:
    blob = load_state(b.campaign_dir).sealed_blob_rel_path
    assert blob is not None
    _append(blob)(b)


def _receipt(update: dict[str, object]) -> Callable[[BoundCampaign], None]:
    def _rebind(b: BoundCampaign) -> None:
        state = load_state(b.campaign_dir)
        assert state.dual_kernel_receipt is not None
        receipt = state.dual_kernel_receipt.model_copy(update=update)
        write_state(b.campaign_dir, state.model_copy(update={"dual_kernel_receipt": receipt}))

    return _rebind


def _state(update: dict[str, object]) -> Callable[[BoundCampaign], None]:
    def _rebind(b: BoundCampaign) -> None:
        state = load_state(b.campaign_dir)
        write_state(b.campaign_dir, state.model_copy(update=update))

    return _rebind


def _summary(update: dict[str, object]) -> Callable[[BoundCampaign], None]:
    def _rebind(b: BoundCampaign) -> None:
        write_summary(b.campaign_dir, load_summary(b.campaign_dir).model_copy(update=update))

    return _rebind


def _forge_flag_only(b: BoundCampaign) -> None:
    raw = json.loads((b.campaign_dir / "state.json").read_text(encoding="utf-8"))
    raw["dual_kernel_receipt"] = {"dual_kernel_certified": True}
    (b.campaign_dir / "state.json").write_text(json.dumps(raw), encoding="utf-8")


@pytest.mark.parametrize(
    ("tamper", "code", "detail"),
    [
        (_unlink_export, "COMPLETION_NOT_REDERIVED", "Retained certificate file missing"),
        (_tamper_blob, "COMPLETION_NOT_REDERIVED", "QUARANTINED/HASH_MISMATCH"),
        (_append("Statement.lean"), "COMPLETION_NOT_REDERIVED", "QUARANTINED/HASH_MISMATCH"),
        (_append("Proof.lean"), "COMPLETION_NOT_REDERIVED", "QUARANTINED/HASH_MISMATCH"),
        (_state({"dual_kernel_receipt": None}), "COMPLETION_EVIDENCE_MISSING", "certified"),
        # The pinned spec declares no witness route, so no deletion makes the certificate optional.
        (_state({"dual_kernel_receipt": None, "sealed_artifact_rel_path": None}),
         "COMPLETION_EVIDENCE_MISSING", "certified dual-kernel receipt"),
        (_state({"dual_kernel_receipt": None, "sealed_artifact_rel_path": "witness.json"}),
         "COMPLETION_NOT_REDERIVED", "but the campaign agenda decides"),
        (_state({"statement_lock": None}), "SPEC_UNBOUND", "no statement lock"),
        (_state({"sealed_blob_rel_path": None}), "COMPLETION_EVIDENCE_MISSING", "sealed blob"),
        (_receipt({"lock_closure_sha256": None}), "COMPLETION_EVIDENCE_MISSING", "closure"),
        (_receipt({"retained_artifact_dir": None}), "COMPLETION_EVIDENCE_MISSING", "directory"),
        (_receipt({"export_ndjson_sha256": None}), "COMPLETION_EVIDENCE_MISSING", "export"),
        (_receipt({"config_json_sha256": None}), "COMPLETION_EVIDENCE_MISSING", "config"),
        (_receipt({"kernel_stdout_sha256": None}), "COMPLETION_EVIDENCE_MISSING", "output"),
        (_summary({"sealed_artifact_sha256": "e" * 64}), "COMPLETION_EVIDENCE_MISSING",
         "summary artifact"),
        (_forge_flag_only, "CAMPAIGN_INPUT_UNSUPPORTED", "state.json does not validate"),
        (_summary({"final_stop_code": "PAUSED_BUDGET"}), "STOP_MODE_IMPOSSIBLE", "COMPLETE"),
        (_summary({"final_stop_code": None}), "STOP_MISSING", "no stop code"),
        (_summary({"final_stop_code": "NOVELTY_VETO"}), "STOP_UNKNOWN", "NOVELTY_VETO"),
        (_summary({"final_mode": "STOPPED"}), "STOP_UNKNOWN", "STOPPED"),
    ],
)
def test_forged_or_unbound_completion_is_refused(
    tmp_path: Path,
    tamper: Callable[[BoundCampaign], None],
    code: str,
    detail: str,
) -> None:
    bound = bind_calibration(tmp_path)
    tamper(bound)
    out = tmp_path / "card.json"
    assert detail in _assert_refused(
        bound.campaign_dir, out, code, lean_base_dir=bound.lean_base_dir
    )


def _spec(update: dict[str, object]) -> Callable[[BoundCampaign], None]:
    def _edit(b: BoundCampaign) -> None:
        spec = load_campaign_spec(b.campaign_dir)
        (b.campaign_dir / "spec.json").write_text(
            spec.model_copy(update=update).model_dump_json(indent=2), encoding="utf-8"
        )

    return _edit


def _metadata(text: str | None) -> Callable[[BoundCampaign], None]:
    def _edit(b: BoundCampaign) -> None:
        meta = b.campaign_dir / "campaign_metadata.json"
        if text is None:
            meta.unlink()
        else:
            meta.write_text(text, encoding="utf-8")

    return _edit


@pytest.mark.parametrize(
    ("tamper", "code", "detail"),
    [
        (_spec({"problem_id": "Erdos-0"}), "SPEC_IDENTITY_DRIFT", "problem_id='Erdos-0'"),
        (_spec({"primary_source_url": "https://example.test/x"}), "SPEC_IDENTITY_DRIFT",
         "primary_source_url='https://example.test/x'"),
        (_spec({"slug": "renamed"}), "SPEC_IDENTITY_DRIFT", "'renamed'"),
        (_spec({"proof_file_rel": "DifferentProof.lean"}), "SPEC_DIGEST_DRIFT", "digest drift"),
        (_spec({"statement_summary": "relabelled"}), "SPEC_DIGEST_DRIFT", "digest drift"),
        (_metadata(None), "SPEC_UNBOUND", "pins no spec_sha256"),
        (_metadata('{"slug": "calibration_euclid"}'), "SPEC_UNBOUND", "pins no spec_sha256"),
        (_metadata('{"slug": "other", "spec_sha256": null}'), "SPEC_IDENTITY_DRIFT", "'other'"),
        (_metadata("{not json"), "CAMPAIGN_INPUT_UNSUPPORTED", "Malformed campaign_metadata"),
    ],
)
def test_a_spec_that_is_not_the_pinned_one_cannot_relabel_a_completion(
    tmp_path: Path,
    tamper: Callable[[BoundCampaign], None],
    code: str,
    detail: str,
) -> None:
    bound = bind_calibration(tmp_path)
    tamper(bound)
    before = {p.name: p.read_bytes() for p in bound.campaign_dir.iterdir() if p.is_file()}
    out = tmp_path / "card.json"
    assert detail in _assert_refused(
        bound.campaign_dir, out, code, lean_base_dir=bound.lean_base_dir
    )
    after = {p.name: p.read_bytes() for p in bound.campaign_dir.iterdir() if p.is_file()}
    assert after == before


def test_recorded_attributions_name_only_the_digests_they_were_given_for(
    tmp_path: Path,
) -> None:
    bound = bind_calibration(tmp_path)
    state = load_state(bound.campaign_dir)
    assert state.sealed_artifact_sha256 is not None
    assert state.final_audit_artifact_sha256 is not None
    record_external_inputs(
        bound.campaign_dir,
        (
            ExternalInputRecord(
                kind="proof_artifact",
                supplied_by="prover-session",
                evidence_sha256=state.sealed_artifact_sha256,
            ),
            ExternalInputRecord(
                kind="final_audit", supplied_by="stale-auditor", evidence_sha256="d" * 64
            ),
        ),
    )
    out = tmp_path / "card.json"
    _build_card(bound.campaign_dir, out, lean_base_dir=bound.lean_base_dir)
    suppliers = {r.kind: r.supplied_by for r in load_solve_scorecard(out).external_inputs}
    # The audit attribution names a digest this campaign never audited, so it names no one.
    assert suppliers["proof_artifact"] == "prover-session"
    assert suppliers["final_audit"] is None


def test_attributions_are_never_written_to_an_unpinned_campaign(tmp_path: Path) -> None:
    cdir = copy_retained("calibration_euclid", tmp_path)
    record = ExternalInputRecord(kind="final_audit", supplied_by="s", evidence_sha256="d" * 64)
    with pytest.raises(CampaignMetadataFormatError, match="holds no pinned spec"):
        record_external_inputs(cdir, (record,))
    assert not (cdir / "campaign_metadata.json").exists()


def _paused_calibration_copy(tmp_path: Path) -> Path:
    bound = bind_calibration(tmp_path)
    state = load_state(bound.campaign_dir).model_copy(
        update={
            "readback_receipt": None,
            "dual_kernel_receipt": None,
            "sealed_artifact_sha256": None,
            "sealed_blob_rel_path": None,
            "final_audit_passed": False,
            "final_audit_artifact_sha256": None,
        }
    )
    write_state(bound.campaign_dir, state)
    return bound.campaign_dir


def test_summary_only_completion_on_a_paused_campaign_is_refused(
    tmp_path: Path,
) -> None:
    bound = bind_calibration(tmp_path)
    st = load_state(bound.campaign_dir)
    write_state(
        bound.campaign_dir,
        st.model_copy(
            update={
                "readback_receipt": None,
                "dual_kernel_receipt": None,
                "sealed_artifact_sha256": None,
                "sealed_blob_rel_path": None,
                "final_audit_passed": False,
                "final_audit_artifact_sha256": None,
                "budget_ledger": st.budget_ledger.model_copy(
                    update={"used_actions": st.budget_ledger.max_actions}
                ),
            }
        ),
    )
    write_summary(
        bound.campaign_dir,
        load_summary(bound.campaign_dir).model_copy(
            update={"final_mode": "COMPLETE", "final_stop_code": "GOAL_VERIFIED"}
        ),
    )
    out = tmp_path / "card.json"
    err = _assert_refused(
        bound.campaign_dir,
        out,
        "COMPLETION_NOT_REDERIVED",
        lean_base_dir=bound.lean_base_dir,
    )
    assert "summary claims GOAL_VERIFIED but the campaign agenda decides PAUSED/" in err


@pytest.mark.parametrize(
    "summary_path",
    sorted(RETAINED_CAMPAIGNS.glob("*/run_summary.json")),
    ids=lambda p: p.parent.name,
)
def test_every_retained_campaign_reports_its_own_stop_or_refuses_an_unpinned_spec(
    tmp_path: Path, summary_path: Path
) -> None:
    cdir = summary_path.parent
    stop = StopCode(load_summary(cdir).final_stop_code or "")
    out = tmp_path / "card.json"
    meta_path = cdir / "campaign_metadata.json"
    if not meta_path.is_file():
        # Campaigns run before spec pinning cannot show which spec they ran: a limitation of the
        # historical record, reported as such and never credited from the live spec.json.
        assert "pins no spec_sha256" in _assert_refused(cdir, out, "SPEC_UNBOUND")
        return
    if stop is StopCode.GOAL_VERIFIED and missing_retained_certificate_files(
        cdir, load_state(cdir).dual_kernel_receipt
    ):
        # Git never holds a bulk export, so a committed completion is not re-derivable until its
        # pinned export is rehydrated, which only the pinned verifier image reproduces exactly.
        with pytest.raises(CampaignOutcomeRefusalError) as refusal:
            _build_card(cdir, out)
        assert not out.exists() and refusal.value.code == "COMPLETION_NOT_REDERIVED"
        assert "Retained certificate file missing: _TargetExport.ndjson" in refusal.value.detail
        assert "export rehydrate" in refusal.value.action
        return
    _build_card(cdir, out)
    card = load_solve_scorecard(out)
    assert card.final_stop_code is stop
    assert card.outcome_class is _EXPECTED_CLASS[stop]
    assert card.verified is (stop is StopCode.GOAL_VERIFIED)


def test_each_recorded_stop_reports_its_class_and_every_ledger_count(tmp_path: Path) -> None:
    bound = bind_calibration(tmp_path)
    spec = load_campaign_spec(bound.campaign_dir)
    original = load_summary(bound.campaign_dir)
    entries = []
    for stop in StopCode:
        write_summary(
            bound.campaign_dir,
            original.model_copy(update={"final_mode": _mode_of(stop).value,
                                        "final_stop_code": stop.value}),
        )
        card = build_campaign_scorecard(bound.campaign_dir, spec=spec, rederive=_deciding(stop))
        assert (card.final_mode, card.final_stop_code) == (_mode_of(stop), stop)
        assert card.outcome_class is _EXPECTED_CLASS[stop]
        assert card.verified is (stop is StopCode.GOAL_VERIFIED)
        entries.append(
            build_campaign_ledger_entry(
                card.model_copy(update={"slug": f"stop-{stop.value}"}),
                source_catalog="campaign_run",
                problem_key=f"campaign:{stop.value}",
                source_receipt_path="run_summary.json",
                recorded_utc="2026-12-17T00:00:00Z",
            )
        )
    ledger = aggregate_outcome_ledger(tuple(entries), ledger_id="stops", generated_utc="t")
    expected_counts: dict[str, int] = {}
    for cls in _EXPECTED_CLASS.values():
        expected_counts[cls.value] = expected_counts.get(cls.value, 0) + 1
    assert ledger.outcome_counts == dict(sorted(expected_counts.items()))
    (family,) = ledger.family_stats
    assert family.attempted == len(StopCode) and family.control_stops == 7
    assert (family.integrity_rejections, family.awaiting_external_input) == (3, 1)
    assert (family.budget_suspensions, family.operator_cancellations) == (1, 1)


def test_every_impossible_mode_for_a_stop_is_refused(tmp_path: Path) -> None:
    bound = bind_calibration(tmp_path)
    spec = load_campaign_spec(bound.campaign_dir)
    original = load_summary(bound.campaign_dir)
    for stop in StopCode:
        for mode in set(Mode) - _possible_modes(stop):
            write_summary(
                bound.campaign_dir,
                original.model_copy(
                    update={"final_mode": mode.value, "final_stop_code": stop.value}
                ),
            )
            with pytest.raises(CampaignOutcomeRefusalError) as refusal:
                evaluate_campaign_outcome(bound.campaign_dir, spec=spec, rederive=_never)
            assert refusal.value.code == "STOP_MODE_IMPOSSIBLE"


def test_a_sticky_quarantine_beside_any_stop_reports_an_integrity_rejection(
    tmp_path: Path,
) -> None:
    bound = bind_calibration(tmp_path)
    spec = load_campaign_spec(bound.campaign_dir)
    original = load_summary(bound.campaign_dir)
    for stop in StopCode:
        write_summary(
            bound.campaign_dir,
            original.model_copy(
                update={"final_mode": "QUARANTINED", "final_stop_code": stop.value}
            ),
        )
        # Even beside GOAL_VERIFIED nothing is re-derived: a quarantined record claims nothing.
        outcome = evaluate_campaign_outcome(bound.campaign_dir, spec=spec, rederive=_never)
        assert outcome.outcome_class is OutcomeClass.INTEGRITY_REJECTED
        assert outcome.verified is False
    write_summary(
        bound.campaign_dir,
        original.model_copy(update={"final_mode": "COMPLETE", "final_stop_code": "ENTRY_REFUSED"}),
    )
    refused = evaluate_campaign_outcome(bound.campaign_dir, spec=spec, rederive=_never)
    assert (refused.outcome_class, refused.verified) == (OutcomeClass.CONTROL_STOP, False)


@pytest.mark.parametrize(
    ("decision", "found"),
    [
        (_decided(None, Mode.ACTIVE), "ACTIVE/none: no stop"),
        (_decided(StopCode.PRIOR_ART_VERIFIED), "COMPLETE/PRIOR_ART_VERIFIED: fixture"),
    ],
)
def test_a_completion_the_agenda_does_not_reach_is_refused(
    tmp_path: Path, decision: AgendaDecision, found: str
) -> None:
    bound = bind_calibration(tmp_path)
    spec = load_campaign_spec(bound.campaign_dir)
    with pytest.raises(CampaignOutcomeRefusalError) as refusal:
        evaluate_campaign_outcome(bound.campaign_dir, spec=spec, rederive=lambda _s: decision)
    assert refusal.value.code == "COMPLETION_NOT_REDERIVED"
    assert f"agenda decides {found}" in refusal.value.detail


def test_external_inputs_name_each_outside_contribution(tmp_path: Path) -> None:
    bound = bind_calibration(tmp_path)
    spec = load_campaign_spec(bound.campaign_dir)
    state = load_state(bound.campaign_dir)
    prior = PriorArtResolutionReceipt(
        venue_id="fixture-venue",
        source_url="https://example.test/paper",
        raw_body_sha256="f" * 64,
        target_statement_sha256="e" * 64,
        exact_statement_match=True,
        implication_checked=True,
        verified_by="reviewer-session-1",
        summary="fixture prior resolution",
    )
    with_prior = state.model_copy(update={"prior_art_verified": prior, "readback_receipt": None})
    kinds = [(r.kind, r.supplied_by) for r in campaign_external_inputs(with_prior, spec)]
    assert kinds == [
        ("prior_art_resolution", "reviewer-session-1"),
        ("proof_artifact", None),
        ("final_audit", None),
    ]
    witness_spec = spec.model_copy(update={"proof_file_rel": None, "exact_witness_file_rel": "W"})
    solver_made = state.model_copy(update={"sealed_artifact_rel_path": "solver/out.json"})
    assert [r.kind for r in campaign_external_inputs(solver_made, witness_spec)] == [
        "semantic_readback",
        "final_audit",
    ]
    witness = state.model_copy(update={"sealed_artifact_rel_path": "W"})
    assert "proof_artifact" in [r.kind for r in campaign_external_inputs(witness, witness_spec)]


@pytest.mark.parametrize(
    ("damage", "fragment"),
    [
        (lambda c: (c / "spec.json").unlink(), "spec.json"),
        (lambda c: (c / "spec.json").write_text("{}", encoding="utf-8"), "spec.json does not"),
        (lambda c: (c / "run_summary.json").unlink(), "run_summary.json"),
        (lambda c: (c / "run_summary.json").write_text("[]", encoding="utf-8"), "run_summary"),
        (lambda c: (c / "state.json").unlink(), "state"),
        (lambda c: (c / "state.json").write_bytes(b"\xff\xfe"), "state.json does not validate"),
    ],
)
def test_unreadable_campaign_records_refuse_as_unsupported_input(
    tmp_path: Path,
    damage: Callable[[Path], None],
    fragment: str,
) -> None:
    cdir = _paused_calibration_copy(tmp_path)
    damage(cdir)
    out = tmp_path / "card.json"
    assert fragment in _assert_refused(cdir, out, "CAMPAIGN_INPUT_UNSUPPORTED")


def test_spec_reader_reports_its_own_path(tmp_path: Path) -> None:
    with pytest.raises(CampaignOutcomeRefusalError, match=r"spec\.json"):
        load_campaign_spec(tmp_path)
    assert isinstance(
        load_campaign_spec(RETAINED_CAMPAIGNS / "calibration_euclid"), CampaignTargetSpec
    )


def test_open_promoting_and_corrupt_journal_are_refused(tmp_path: Path) -> None:
    from math_engine.adapters.store import CampaignStore, JournalEntry
    from math_engine.campaign_outcome_evidence import promoting_dir_path
    from math_engine.exec_core.contracts import Intent, Receipt, ReceiptStatus, SideEffectClass

    cdir = _paused_calibration_copy(tmp_path)
    spec = load_campaign_spec(cdir)
    prom = promoting_dir_path(cdir)
    prom.mkdir()
    with pytest.raises(CampaignOutcomeRefusalError, match="promotion is in progress") as ref_p:
        evaluate_campaign_outcome(cdir, spec=spec, rederive=_never)
    assert ref_p.value.code == "CAMPAIGN_INPUT_UNSUPPORTED"
    prom.rmdir()

    prom.symlink_to(tmp_path)
    with pytest.raises(CampaignOutcomeRefusalError, match="promotion is in progress"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=_never)
    prom.unlink()

    # Malformed journal line
    j_path = cdir / "journal.jsonl"
    orig_j = j_path.read_bytes()
    j_path.write_bytes(orig_j + b"{corrupt\n")
    with pytest.raises(CampaignOutcomeRefusalError, match="Malformed journal") as ref_m:
        evaluate_campaign_outcome(cdir, spec=spec, rederive=_never)
    assert ref_m.value.code == "COST_INPUT_MALFORMED"

    # Orphan receipt without matching intent
    state = CampaignStore(cdir).load_state()
    stmt_sha = state.primary_statement_sha256()
    assert stmt_sha is not None
    orphan_r = JournalEntry(
        kind="receipt",
        receipt=Receipt(
            run_id="campaign-erdos_86",
            intent_sequence_id=999,
            capability="prior_art_sweep",
            target_id="root",
            statement_sha256=stmt_sha,
            epoch=0,
            status=ReceiptStatus.SUCCEEDED,
            detail="orphan",
            elapsed_seconds=0.01,
        ),
    )
    j_path.write_bytes(orig_j + (orphan_r.model_dump_json() + "\n").encode("utf-8"))
    with pytest.raises(CampaignOutcomeRefusalError, match="orphan receipt"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=_never)

    # Mismatched receipt (epoch differs from intent)
    bad_intent = JournalEntry(
        kind="intent",
        intent=Intent(
            run_id="campaign-erdos_86",
            sequence_id=900,
            capability="prior_art_sweep",
            target_id="root",
            statement_sha256=stmt_sha,
            revision=state.revision,
            epoch=0,
            payload_json="{}",
            side_effect=SideEffectClass.READ,
            idempotent=True,
        ),
    )
    bad_rec = JournalEntry(
        kind="receipt",
        receipt=Receipt(
            run_id="campaign-erdos_86",
            intent_sequence_id=900,
            capability="prior_art_sweep",
            target_id="root",
            statement_sha256=stmt_sha,
            epoch=99,
            status=ReceiptStatus.SUCCEEDED,
            detail="wrong epoch",
            elapsed_seconds=0.01,
        ),
    )
    j_path.write_bytes(
        orig_j + (bad_intent.model_dump_json() + "\n" + bad_rec.model_dump_json() + "\n").encode()
    )
    with pytest.raises(CampaignOutcomeRefusalError, match="mismatched"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=_never)

    # Uncommitted receipt beyond state.last_committed_sequence_id
    uncommitted_rec = bad_rec.model_copy(
        update={"receipt": bad_rec.receipt.model_copy(update={"epoch": 0})}
        if bad_rec.receipt is not None
        else {}
    )
    j_path.write_bytes(
        orig_j
        + (bad_intent.model_dump_json() + "\n" + uncommitted_rec.model_dump_json() + "\n").encode()
    )
    with pytest.raises(CampaignOutcomeRefusalError, match="uncommitted receipt"):
        evaluate_campaign_outcome(cdir, spec=spec, rederive=_never)
    j_path.write_bytes(orig_j)
