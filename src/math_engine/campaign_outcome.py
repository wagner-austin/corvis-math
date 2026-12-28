"""Evidence-bound campaign outcome: the campaign's own stop, and completion only when re-derived.

A run summary is a claim, not evidence. The recorded stop is strictly parsed from the frozen
`StopCode`/`Mode` vocabulary and must be a combination the coordinator can produce. A completion
stop is credited only when the frozen `CampaignAgenda`, deciding on the strictly loaded state
and a live re-hash of its statement, closure, sealed artifact and certificate bundle, reaches the
same stop. A verified theorem must also carry every piece of dual-kernel evidence the agenda would
otherwise skip when optional. Anything else is a typed refusal, never a downgraded success.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from pydantic import ValidationError

from math_engine.adapters.store import CampaignInputFormatError, CampaignStore, StoreError
from math_engine.brain import ActivityName, AgendaDecision, CampaignAgenda
from math_engine.brain.state import CampaignState
from math_engine.campaign_lock_observe import build_campaign_view
from math_engine.campaign_metadata import (
    CampaignMetadataFormatError,
    CampaignTelemetryMetadata,
    load_campaign_metadata,
    spec_digest_drift,
    spec_identity_drift,
)
from math_engine.campaign_models import CampaignRunSummary, CampaignTargetSpec
from math_engine.campaign_outcome_evidence import (
    is_final_audit_authorized as _is_final_audit_authorized,
)
from math_engine.campaign_outcome_evidence import (
    missing_theorem_evidence as _missing_theorem_evidence,
)
from math_engine.campaign_outcome_evidence import (
    promoting_dir_path as _promoting_dir_path,
)
from math_engine.campaign_outcome_evidence import (
    validate_campaign_journal as _validate_campaign_journal,
)
from math_engine.exec_core.contracts import Mode, StopCode
from math_engine.external_costs import (
    inactive_external_inputs,
    load_external_cost_report,
    resolve_campaign_external_inputs,
    verify_external_cost_report_binding,
)
from math_engine.scorecard_models import (
    ExternalInputRecord,
    OutcomeClass,
    TelemetryFormatError,
    campaign_claims_theorem,
    campaign_modes_for_stop,
    campaign_outcome_class,
)

OutcomeRefusalCode = Literal[
    "CAMPAIGN_INPUT_UNSUPPORTED",
    "SPEC_IDENTITY_DRIFT",
    "SPEC_DIGEST_DRIFT",
    "SPEC_UNBOUND",
    "STOP_MISSING",
    "STOP_UNKNOWN",
    "STOP_MODE_IMPOSSIBLE",
    "COMPLETION_NOT_REDERIVED",
    "COMPLETION_EVIDENCE_MISSING",
    "COST_INPUT_MALFORMED",
]
# Refusals meaning the live spec is not the campaign's pinned one: the runner quarantines on
# these itself, so its closeout records the quarantine and reports no scorecard.
SPEC_DRIFT_CODES: frozenset[OutcomeRefusalCode] = frozenset(
    {"SPEC_IDENTITY_DRIFT", "SPEC_DIGEST_DRIFT"}
)


def is_spec_drift_quarantine_refusal(mode: Mode, refusal_code: OutcomeRefusalCode) -> bool:
    """Return True iff a quarantined run's refusal is the admitted spec-drift no-scorecard case."""
    return mode is Mode.QUARANTINED and refusal_code in SPEC_DRIFT_CODES
_EVIDENCE_CLAIMS: frozenset[StopCode] = frozenset(
    {StopCode.GOAL_VERIFIED, StopCode.PRIOR_ART_VERIFIED}
)
_RESTORE_ACTION = (
    "restore the campaign's retained evidence (rehydrate an absent _TargetExport.ndjson with "
    "`python -m math_engine export rehydrate --manifest receipts/export_manifests.json "
    "--target-id campaign:<slug>`) and rerun; never edit run_summary.json or state.json"
)
_KEEP_ACTION = "campaign left unchanged; nothing was written"


class CampaignOutcomeRefusalError(Exception):
    """A campaign record whose outcome cannot be reported faithfully."""

    def __init__(self, code: OutcomeRefusalCode, detail: str, action: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code: OutcomeRefusalCode = code
        self.detail = detail
        self.action = action


@dataclass(frozen=True)
class CampaignOutcome:
    """The strictly parsed record and the outcome it supports."""

    summary: CampaignRunSummary
    state: CampaignState
    mode: Mode
    stop: StopCode
    outcome_class: OutcomeClass
    verified: bool
    external_inputs: tuple[ExternalInputRecord, ...]
    inactive_external_inputs: tuple[ExternalInputRecord, ...] = ()


HostCertifiedDisposition = Literal["goal_verified", "awaiting_final_audit"]
Rederive = Callable[[CampaignState], AgendaDecision]
_SPEC_ACTION = (
    "report with the campaign's own spec.json; a changed target or source is a new campaign"
)


def _bind_spec(
    spec: CampaignTargetSpec,
    summary: CampaignRunSummary,
    state: CampaignState,
    meta: CampaignTelemetryMetadata | None,
) -> CampaignTelemetryMetadata:
    """Require the live spec to be the one the campaign pinned, with the runner's own checks.

    Every spec field labels or locates what a scorecard reports (target, source, proof path),
    so a campaign without a pinned digest is refused rather than reported from a live spec.
    """
    slugs = {spec.slug, summary.slug, state.slug} | ({meta.slug} if meta is not None else set())
    if len(slugs) != 1:
        raise CampaignOutcomeRefusalError(
            "SPEC_IDENTITY_DRIFT", f"campaign slugs disagree: {sorted(slugs)}", _SPEC_ACTION
        )
    if state.statement_lock is None:
        raise CampaignOutcomeRefusalError(
            "SPEC_UNBOUND", "state holds no statement lock to bind the spec to", _SPEC_ACTION
        )
    identity_drift = spec_identity_drift(spec, state.statement_lock)
    if identity_drift is not None:
        raise CampaignOutcomeRefusalError("SPEC_IDENTITY_DRIFT", identity_drift, _SPEC_ACTION)
    if meta is None or meta.spec_sha256 is None:
        raise CampaignOutcomeRefusalError(
            "SPEC_UNBOUND",
            "campaign_metadata.json pins no spec_sha256, so no spec can be shown to be the one "
            "this campaign ran",
            "keep the campaign unchanged as evidence; rerun its spec.json in a new campaign "
            "directory, which pins its spec at initialization",
        )
    digest_drift = spec_digest_drift(meta.spec_sha256, spec)
    if digest_drift is not None:
        raise CampaignOutcomeRefusalError("SPEC_DIGEST_DRIFT", digest_drift, _SPEC_ACTION)
    return meta


def _load_metadata(campaign_dir: Path) -> CampaignTelemetryMetadata | None:
    try:
        return load_campaign_metadata(campaign_dir)
    except CampaignMetadataFormatError as exc:
        raise CampaignOutcomeRefusalError(
            "CAMPAIGN_INPUT_UNSUPPORTED", str(exc), _KEEP_ACTION
        ) from exc


def load_campaign_spec(campaign_dir: Path) -> CampaignTargetSpec:
    """Strictly read the campaign's own spec.json, refusing a missing or malformed one."""
    spec_path = campaign_dir / "spec.json"
    try:
        return CampaignTargetSpec.model_validate_json(spec_path.read_bytes())
    except ValidationError as exc:
        raise CampaignOutcomeRefusalError(
            "CAMPAIGN_INPUT_UNSUPPORTED",
            f"{spec_path} does not validate ({exc.error_count()} error(s))",
            _KEEP_ACTION,
        ) from exc
    except FileNotFoundError as exc:
        raise CampaignOutcomeRefusalError(
            "CAMPAIGN_INPUT_UNSUPPORTED", str(exc), _KEEP_ACTION
        ) from exc


def _load_record(campaign_dir: Path) -> tuple[CampaignRunSummary, CampaignState]:
    promoting_dir = _promoting_dir_path(campaign_dir)
    if promoting_dir.exists() or promoting_dir.is_symlink():
        raise CampaignOutcomeRefusalError(
            "CAMPAIGN_INPUT_UNSUPPORTED",
            f"campaign promotion is in progress ({promoting_dir.name}); "
            "finish host recovery before reading its outcome",
            "rerun the host campaign launcher to finish recovering the interrupted promotion",
        )
    summary_path = campaign_dir / "run_summary.json"
    try:
        summary = CampaignRunSummary.model_validate_json(summary_path.read_bytes())
        state = CampaignStore(campaign_dir).load_state()
    except ValidationError as exc:
        raise CampaignOutcomeRefusalError(
            "CAMPAIGN_INPUT_UNSUPPORTED",
            f"{summary_path} does not validate ({exc.error_count()} error(s))",
            _KEEP_ACTION,
        ) from exc
    except (CampaignInputFormatError, StoreError, FileNotFoundError) as exc:
        raise CampaignOutcomeRefusalError(
            "CAMPAIGN_INPUT_UNSUPPORTED", str(exc), _KEEP_ACTION
        ) from exc
    journal_err = _validate_campaign_journal(campaign_dir, state)
    if journal_err is not None:
        code: OutcomeRefusalCode = (
            "COST_INPUT_MALFORMED"
            if journal_err.startswith("Malformed journal.jsonl")
            else "CAMPAIGN_INPUT_UNSUPPORTED"
        )
        raise CampaignOutcomeRefusalError(code, journal_err, _KEEP_ACTION)
    return summary, state


def _recorded_stop(summary: CampaignRunSummary) -> tuple[Mode, StopCode]:
    if summary.final_stop_code is None:
        raise CampaignOutcomeRefusalError(
            "STOP_MISSING",
            f"run summary records mode {summary.final_mode} with no stop code",
            _KEEP_ACTION,
        )
    try:
        mode, stop = Mode(summary.final_mode), StopCode(summary.final_stop_code)
    except ValueError as exc:
        raise CampaignOutcomeRefusalError(
            "STOP_UNKNOWN",
            f"mode {summary.final_mode!r} / stop {summary.final_stop_code!r} is outside the "
            "campaign vocabulary",
            _KEEP_ACTION,
        ) from exc
    if mode not in campaign_modes_for_stop(stop):
        raise CampaignOutcomeRefusalError(
            "STOP_MODE_IMPOSSIBLE",
            f"the coordinator never leaves stop {stop.value} in mode {mode.value}",
            _KEEP_ACTION,
        )
    return mode, stop


def _require_completion_evidence(
    summary: CampaignRunSummary, state: CampaignState, spec: CampaignTargetSpec,
    campaign_dir: Path, stop: StopCode, rederive: Rederive, *,
    require_host_verification: bool = True, expected_statement_ref_sha256: str | None = None,
    allow_witness_route: bool = True,
) -> None:
    decision = rederive(state)
    decided = decision.stop.code if decision.stop is not None else None
    if decision.mode is not Mode.COMPLETE or decided is not stop:
        detail = decision.stop.detail if decision.stop is not None else "no stop"
        found = f"{decision.mode.value}/{decided.value if decided is not None else 'none'}"
        raise CampaignOutcomeRefusalError(
            "COMPLETION_NOT_REDERIVED",
            f"summary claims {stop.value} but the campaign agenda decides {found}: {detail}",
            _RESTORE_ACTION,
        )
    if stop is StopCode.GOAL_VERIFIED:
        missing = _missing_theorem_evidence(
            summary, state, spec, campaign_dir,
            require_host_verification=require_host_verification,
            expected_statement_ref_sha256=expected_statement_ref_sha256,
            require_final_audit=True,
            allow_witness_route=allow_witness_route,
        )
        if missing is not None:
            raise CampaignOutcomeRefusalError(
                "COMPLETION_EVIDENCE_MISSING",
                f"summary claims GOAL_VERIFIED without its {missing}",
                _RESTORE_ACTION,
            )


def _require_awaiting_final_audit_evidence(
    summary: CampaignRunSummary,
    state: CampaignState,
    spec: CampaignTargetSpec,
    campaign_dir: Path,
    rederive: Rederive,
    *,
    expected_statement_ref_sha256: str | None = None,
) -> None:
    decision = rederive(state)
    if (
        decision.mode is not Mode.ACTIVE
        or decision.activity is not ActivityName.ADVERSARIAL_AUDIT
        or decision.substate != "REQUEST_CODEX_REVIEW"
        or decision.stop is not None
    ):
        if decision.stop is not None:
            found = f"{decision.mode.value}/{decision.stop.code.value}"
            detail = decision.stop.detail
        else:
            found = f"{decision.mode.value}/{decision.activity}/{decision.substate}"
            detail = "not awaiting final audit"
        raise CampaignOutcomeRefusalError(
            "COMPLETION_NOT_REDERIVED",
            f"summary claims awaiting final audit but the campaign agenda decides {found}: "
            f"{detail}",
            _RESTORE_ACTION,
        )
    missing = _missing_theorem_evidence(
        summary,
        state,
        spec,
        campaign_dir,
        require_host_verification=True,
        expected_statement_ref_sha256=expected_statement_ref_sha256,
        require_final_audit=False,
        allow_witness_route=True,
    )
    if missing is not None:
        raise CampaignOutcomeRefusalError(
            "COMPLETION_EVIDENCE_MISSING",
            f"summary claims awaiting final audit without its {missing}",
            _RESTORE_ACTION,
        )


def campaign_external_inputs(
    state: CampaignState,
    spec: CampaignTargetSpec,
    attributions: tuple[ExternalInputRecord, ...] = (),
    *,
    supplied_costs: tuple[ExternalInputRecord, ...] = (),
) -> tuple[ExternalInputRecord, ...]:
    """Every active input an outside session supplied, with digest-bound attribution and costs."""
    try:
        return resolve_campaign_external_inputs(
            state, spec, persisted=attributions, supplied=supplied_costs
        )
    except TelemetryFormatError as exc:
        raise CampaignOutcomeRefusalError("COST_INPUT_MALFORMED", str(exc), _KEEP_ACTION) from exc


def evaluate_campaign_outcome(
    campaign_dir: Path, *, spec: CampaignTargetSpec, rederive: Rederive,
    require_host_verification: bool = True, expected_statement_ref_sha256: str | None = None,
    external_costs_path: Path | None = None,
) -> CampaignOutcome:
    """Report the campaign's recorded stop, crediting a completion only when it re-derives."""
    summary, state = _load_record(campaign_dir)
    meta = _bind_spec(spec, summary, state, _load_metadata(campaign_dir))
    mode, stop = _recorded_stop(summary)
    supplied_costs: tuple[ExternalInputRecord, ...] = ()
    if external_costs_path is not None:
        assert meta.spec_sha256 is not None
        try:
            report = load_external_cost_report(external_costs_path)
            supplied_costs = verify_external_cost_report_binding(
                report, campaign_slug=spec.slug, pinned_spec_sha256=meta.spec_sha256
            )
        except TelemetryFormatError as exc:
            raise CampaignOutcomeRefusalError(
                "COST_INPUT_MALFORMED", str(exc), _KEEP_ACTION
            ) from exc
    # Only a COMPLETE record claims its stop; a sticky quarantine beside one claims nothing.
    if mode is Mode.COMPLETE and stop in _EVIDENCE_CLAIMS:
        _require_completion_evidence(
            summary, state, spec, campaign_dir, stop, rederive,
            require_host_verification=require_host_verification,
            expected_statement_ref_sha256=expected_statement_ref_sha256,
        )
    active_ext = campaign_external_inputs(
        state, spec, meta.external_inputs, supplied_costs=supplied_costs
    )
    return CampaignOutcome(
        summary=summary,
        state=state,
        mode=mode,
        stop=stop,
        outcome_class=campaign_outcome_class(mode, stop),
        verified=campaign_claims_theorem(mode, stop),
        external_inputs=active_ext,
        inactive_external_inputs=inactive_external_inputs(meta.external_inputs, active_ext),
    )


def evaluate_host_certified_outcome(
    campaign_dir: Path,
    *,
    spec: CampaignTargetSpec,
    rederive: Rederive,
    expected_statement_ref_sha256: str | None = None,
    authorized_final_audit_shas: Sequence[str] = (),
) -> tuple[CampaignOutcome, HostCertifiedDisposition]:
    """Validate a host-verified bundle as either audited GOAL_VERIFIED or awaiting final audit."""
    summary, state = _load_record(campaign_dir)
    meta = _bind_spec(spec, summary, state, _load_metadata(campaign_dir))
    mode, stop = _recorded_stop(summary)
    if mode is Mode.COMPLETE and stop is StopCode.GOAL_VERIFIED:
        _require_completion_evidence(
            summary,
            state,
            spec,
            campaign_dir,
            stop,
            rederive,
            require_host_verification=True,
            expected_statement_ref_sha256=expected_statement_ref_sha256,
            allow_witness_route=True,
        )
        if not _is_final_audit_authorized(
            state.final_audit_artifact_sha256, authorized_final_audit_shas
        ):
            raise CampaignOutcomeRefusalError(
                "COMPLETION_EVIDENCE_MISSING",
                "summary claims GOAL_VERIFIED whose final_audit_artifact_sha256 was not "
                "authorized by host --final-audit-sha or prior live state",
                _RESTORE_ACTION,
            )
        disposition: HostCertifiedDisposition = "goal_verified"
    elif (
        mode is Mode.PAUSED
        and summary.final_activity == ActivityName.ADVERSARIAL_AUDIT.value
        and stop is StopCode.PAUSED_AWAITING_PROPOSAL
    ):
        _require_awaiting_final_audit_evidence(
            summary,
            state,
            spec,
            campaign_dir,
            rederive,
            expected_statement_ref_sha256=expected_statement_ref_sha256,
        )
        disposition = "awaiting_final_audit"
    else:
        raise CampaignOutcomeRefusalError(
            "COMPLETION_NOT_REDERIVED",
            f"host-certified bundle recorded unadmitted disposition "
            f"{mode.value}/{summary.final_activity or 'none'}/{stop.value} "
            "(admitted: COMPLETE/GOAL_VERIFIED or PAUSED/ADVERSARIAL_AUDIT/"
            "PAUSED_AWAITING_PROPOSAL)",
            _RESTORE_ACTION,
        )
    active_ext = campaign_external_inputs(state, spec, meta.external_inputs)
    outcome = CampaignOutcome(
        summary=summary,
        state=state,
        mode=mode,
        stop=stop,
        outcome_class=campaign_outcome_class(mode, stop),
        verified=campaign_claims_theorem(mode, stop),
        external_inputs=active_ext,
        inactive_external_inputs=inactive_external_inputs(meta.external_inputs, active_ext),
    )
    return outcome, disposition


def observed_agenda_decision(
    campaign_dir: Path, spec: CampaignTargetSpec, lean_base_dir: Path
) -> Rederive:
    """Re-decide from a live re-hash of the campaign directory, as the runner itself observes."""

    def _decide(state: CampaignState) -> AgendaDecision:
        # evaluate_campaign_outcome refuses a lockless state (SPEC_UNBOUND) before re-deriving.
        assert state.statement_lock is not None
        view = build_campaign_view(
            run_id=f"scorecard:{spec.slug}",
            lock=state.statement_lock,
            state=state,
            spec=spec,
            campaign_dir=campaign_dir,
            lean_base_dir=lean_base_dir,
            axiom_violation_reason=None,
        )
        return CampaignAgenda().decide(state, view)

    return _decide
