"""Truthful per-solve campaign drag scorecard builder (zero fabricated historical metrics)."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path

from math_engine.brain.agenda import ActivityName
from math_engine.campaign_models import CampaignTargetSpec
from math_engine.campaign_outcome import (
    CampaignOutcome,
    CampaignOutcomeRefusalError,
    HostCertifiedDisposition,
    Rederive,
    evaluate_campaign_outcome,
    evaluate_host_certified_outcome,
)
from math_engine.campaign_outcome_evidence import (
    load_host_kernel_verification_receipt,
    proof_blob_matches_host_receipt,
)
from math_engine.catalog.models import RouteDecisionSource, SolverFamily
from math_engine.exec_core.contracts import Mode, StopCode
from math_engine.host_verification_models import HostKernelVerificationReceipt
from math_engine.outcome_ledger import (
    first_action_required,
    select_top_findings,
)
from math_engine.outcome_ledger_models import OutcomeLedgerEntry
from math_engine.scorecard_costs import (
    aggregate_phase_costs,
    parse_export_bytes,
    read_audit_metadata,
    read_phase_traces,
    read_prior_art_receipt_counts,
)
from math_engine.scorecard_models import (
    DragFinding,
    LedgerIntegrityError,
    OutcomeClass,
    ScorecardPhase,
    SolveScorecard,
    TelemetryFormatError,
    compute_scorecard_sha256,
    summarize_external_costs,
)

_OVERSIZED_EXPORT_ACTION_BYTES = 5 * 1024 * 1024
_OVERSIZED_EXPORT_WARN_BYTES = 2 * 1024 * 1024
_OVERSIZED_STORAGE_WARN_BYTES = 10 * 1024 * 1024


def _build_campaign_variance_line(
    *,
    slug: str,
    outcome_class: OutcomeClass,
    verified: bool,
    predicted_family: SolverFamily | None,
    executed_family: SolverFamily | None,
    total_measured_engine_wall_ms: float,
    failed_actions: int,
    total_retries: int,
    prior_art_gaps: int,
    action_required_code: str | None,
) -> str:
    pred = predicted_family.value if predicted_family is not None else "unassigned"
    exec_fam = executed_family.value if executed_family is not None else "unassigned"
    base = (
        f"OUTCOME_VARIANCE scope=campaign slug={slug} outcome={outcome_class.value} "
        f"verified={verified} predicted={pred} executed={exec_fam} "
        f"engine_wall_ms={total_measured_engine_wall_ms:.3f} failed={failed_actions} "
        f"retries={total_retries} prior_art_gaps={prior_art_gaps}"
    )
    if action_required_code is not None:
        return f"{base} ACTION_REQUIRED:{action_required_code}"
    return base


def _cost_input_refusal(exc: TelemetryFormatError) -> CampaignOutcomeRefusalError:
    return CampaignOutcomeRefusalError(
        "COST_INPUT_MALFORMED",
        str(exc),
        "campaign left unchanged; restore the named cost record from its run, or drop the "
        "--audit-json that does not parse",
    )


def retained_prior_art_counts(campaign_dir: Path, hits: int, gaps: int) -> tuple[int, int]:
    """The hit and gap counts of the campaign's retained sweep receipt, else those given.

    A resumed run skips the completed sweep, so only the receipt that sweep wrote still
    knows how many hits it found; a malformed receipt refuses as a malformed cost input.
    """
    try:
        return read_prior_art_receipt_counts(campaign_dir, hits, gaps)
    except TelemetryFormatError as exc:
        raise _cost_input_refusal(exc) from exc


def _build_scorecard_from_outcome(
    campaign_dir: Path,
    *,
    spec: CampaignTargetSpec,
    outcome: CampaignOutcome,
    audit_json_path: Path | None = None,
    board_task_id: str | None = None,
    predicted_family: SolverFamily | None = None,
    executed_family: SolverFamily | None = None,
    route_policy_id: str | None = None,
    route_policy_sha256: str | None = None,
    executed_arm_id: str | None = None,
    baseline_arm_id: str | None = None,
    route_source: RouteDecisionSource | None = None,
    method_annotation: str | None = None,
    wall_budget_ms: float | None = None,
    embed_host_kernel_verification: bool = True,
) -> SolveScorecard:
    active_spec = spec
    summary, state = outcome.summary, outcome.state
    used_storage_bytes = state.budget_ledger.used_storage_bytes
    canonical_host = state.canonical_writer_host
    receipt = state.dual_kernel_receipt
    export_ndjson_sha256 = receipt.export_ndjson_sha256 if receipt is not None else None
    export_bytes = parse_export_bytes(receipt.second_kernel_detail if receipt else None)
    host_kernel_verification: HostKernelVerificationReceipt | None = None
    if embed_host_kernel_verification and receipt is not None:
        try:
            host_kernel_verification = load_host_kernel_verification_receipt(campaign_dir)
        except (OSError, ValueError) as exc:
            raise _cost_input_refusal(
                TelemetryFormatError(
                    f"Malformed host_kernel_verification.json at {campaign_dir}: {exc}"
                )
            ) from exc
        awaiting_audit = (
            outcome.mode is Mode.PAUSED
            and summary.final_activity == ActivityName.ADVERSARIAL_AUDIT.value
            and outcome.stop is StopCode.PAUSED_AWAITING_PROPOSAL
        )
        if host_kernel_verification is None:
            if receipt.dual_kernel_certified and awaiting_audit:
                raise CampaignOutcomeRefusalError(
                    "COMPLETION_EVIDENCE_MISSING",
                    "campaign awaiting final audit with certified Lean receipt is missing "
                    "host_kernel_verification.json",
                    "campaign left unchanged; run host verification before reporting",
                )
        elif not proof_blob_matches_host_receipt(campaign_dir, state, host_kernel_verification):
            raise CampaignOutcomeRefusalError(
                "COMPLETION_EVIDENCE_MISSING",
                "host_kernel_verification.json proof_blob_sha256 does not match "
                "state.json or the sealed proof blob on disk",
                "campaign left unchanged; restore the matching host receipt and sealed blob",
            )

    try:
        audit_wall_ms, audit_host, audit_digest, audit_export_bytes = read_audit_metadata(
            audit_json_path
        )
        if export_bytes is None:
            export_bytes = audit_export_bytes
        prior_art_hits, prior_art_gaps = read_prior_art_receipt_counts(
            campaign_dir, summary.prior_art_hits, summary.prior_art_gaps
        )
        costs = aggregate_phase_costs(campaign_dir, read_phase_traces(campaign_dir), export_bytes)
        ext_cost_summary = summarize_external_costs(outcome.external_inputs)
    except TelemetryFormatError as exc:
        raise _cost_input_refusal(exc) from exc
    total_measured_engine_wall_ms = costs.total_measured_engine_wall_ms
    unmeasured_phases = costs.unmeasured_phases
    phases = costs.phases
    failed_actions = costs.failed_actions
    total_retries = costs.total_retries

    verified = outcome.verified
    outcome_class = outcome.outcome_class
    end_to_end_complete = not unmeasured_phases and all(
        p.measurement_status == "measured" for p in phases
    )

    findings: list[DragFinding] = []
    if wall_budget_ms is not None and total_measured_engine_wall_ms > wall_budget_ms:
        findings.append(
            DragFinding(
                cause_code="wall_budget_exceeded",
                severity="action_required",
                metric_summary=(
                    f"engine_wall_ms={total_measured_engine_wall_ms:.3f} "
                    f"> budget_ms={wall_budget_ms:.3f}"
                ),
                detail="Campaign measured engine wall time exceeded configured wall budget.",
                recommended_action="Profile slowest phase and tighten per-stage budget.",
            )
        )
    if export_bytes is not None and export_bytes >= _OVERSIZED_EXPORT_WARN_BYTES:
        sev = "action_required" if export_bytes >= _OVERSIZED_EXPORT_ACTION_BYTES else "warn"
        mib = export_bytes / (1024 * 1024)
        findings.append(
            DragFinding(
                cause_code="oversized_export_artifact",
                severity=sev,
                phase=ScorecardPhase.DUAL_KERNEL_VERIFICATION,
                metric_summary=f"export_bytes={export_bytes} ({mib:.2f} MiB)",
                detail="Raw second-kernel _TargetExport.ndjson exceeds 2 MiB hygiene limit.",
                recommended_action="Prove deterministic export rebuild or archive by SHA-256.",
            )
        )
    beyond_export = (
        export_bytes is None or used_storage_bytes - export_bytes >= _OVERSIZED_EXPORT_WARN_BYTES
    )
    if used_storage_bytes >= _OVERSIZED_STORAGE_WARN_BYTES and beyond_export:
        s_mib = used_storage_bytes / (1024 * 1024)
        findings.append(
            DragFinding(
                cause_code="oversized_campaign_storage",
                severity="warn",
                metric_summary=f"used_storage_bytes={used_storage_bytes} ({s_mib:.2f} MiB)",
                detail="Total campaign storage exceeds 10 MiB beyond raw NDJSON export.",
                recommended_action="Inspect non-export blobs and prune transient logs.",
            )
        )
    if total_retries > 0:
        findings.append(
            DragFinding(
                cause_code="retry_drag",
                severity="action_required" if total_retries >= 2 else "warn",
                metric_summary=f"retries={total_retries}, failed={failed_actions}",
                detail="One or more campaign capabilities were retried on the same target.",
                recommended_action="Inspect repeated receipts and remove redundant runs.",
            )
        )
    if prior_art_gaps > 0:
        findings.append(
            DragFinding(
                cause_code="prior_art_coverage_gaps",
                severity="warn",
                phase=ScorecardPhase.SCREENING,
                metric_summary=f"prior_art_gaps={prior_art_gaps}, hits={prior_art_hits}",
                detail="Venue rate limits or unavailable endpoints left coverage gaps.",
                recommended_action="Add mathdb.com shield and bounded scholarly_* guide.",
            )
        )
    if unmeasured_phases:
        findings.append(
            DragFinding(
                cause_code="unmeasured_phase_telemetry",
                severity="info",
                metric_summary=f"unmeasured_phases={len(unmeasured_phases)}/{len(ScorecardPhase)}",
                detail="Some phases lack engine telemetry; wall time is not end-to-end.",
                recommended_action="Use board_task_id + phase_traces.json on prospective runs.",
            )
        )

    top_findings = select_top_findings(findings)
    action_req = first_action_required(top_findings)
    variance_line = _build_campaign_variance_line(
        slug=active_spec.slug,
        outcome_class=outcome_class,
        verified=verified,
        predicted_family=predicted_family,
        executed_family=executed_family,
        total_measured_engine_wall_ms=total_measured_engine_wall_ms,
        failed_actions=failed_actions,
        total_retries=total_retries,
        prior_art_gaps=prior_art_gaps,
        action_required_code=action_req,
    )

    # Bound to the journal's own actions, never a trace file's stored totals (which may predate
    # unknown propagation or cover only some actions).
    total_cpu = costs.total_cpu_ms
    peak_rss = costs.peak_rss_mb
    llm_calls = costs.engine_llm_calls
    tok_summary = costs.engine_tokens

    provisional = SolveScorecard(
        slug=active_spec.slug,
        problem_id=active_spec.problem_id,
        board_task_id=board_task_id,
        source_url=active_spec.primary_source_url,
        final_mode=outcome.mode,
        final_stop_code=outcome.stop,
        external_inputs=outcome.external_inputs,
        inactive_external_inputs=outcome.inactive_external_inputs,
        external_cost_summary=ext_cost_summary,
        outcome_class=outcome_class,
        verified=verified,
        predicted_family=predicted_family,
        executed_family=executed_family,
        route_policy_id=route_policy_id,
        route_policy_sha256=route_policy_sha256,
        executed_arm_id=executed_arm_id,
        baseline_arm_id=baseline_arm_id,
        route_source=route_source,
        method_annotation=method_annotation,
        host=audit_host or canonical_host,
        image_digest=audit_digest,
        statement_sha256=summary.statement_sha256,
        sealed_artifact_sha256=summary.sealed_artifact_sha256,
        export_ndjson_sha256=export_ndjson_sha256,
        export_bytes=export_bytes,
        host_kernel_verification=host_kernel_verification,
        prior_art_hits=prior_art_hits,
        prior_art_gaps=prior_art_gaps,
        total_actions=costs.total_actions,
        failed_actions=failed_actions,
        total_retries=total_retries,
        bookkeeping_actions=costs.bookkeeping_actions,
        bookkeeping_wall_ms=costs.bookkeeping_wall_ms,
        unclassified_actions=costs.unclassified_actions,
        unclassified_wall_ms=costs.unclassified_wall_ms,
        used_storage_bytes=used_storage_bytes,
        total_measured_engine_wall_ms=total_measured_engine_wall_ms,
        end_to_end_wall_ms_complete=end_to_end_complete,
        independent_audit_wall_ms=audit_wall_ms,
        measured_phase_count=len(ScorecardPhase) - len(unmeasured_phases),
        unmeasured_phases=unmeasured_phases,
        total_measured_cpu_ms=total_cpu,
        peak_rss_mb=peak_rss,
        llm_calls=llm_calls,
        token_breakdown=tok_summary,
        phases=phases,
        top_drag_causes=top_findings,
        action_required_code=action_req,
        outcome_variance_line=variance_line,
        scorecard_sha256="0" * 64,
    )
    digest = compute_scorecard_sha256(provisional)
    return provisional.model_copy(update={"scorecard_sha256": digest})


def build_campaign_scorecard(
    campaign_dir: Path,
    *,
    spec: CampaignTargetSpec,
    rederive: Rederive,
    audit_json_path: Path | None = None,
    board_task_id: str | None = None,
    predicted_family: SolverFamily | None = None,
    executed_family: SolverFamily | None = None,
    route_policy_id: str | None = None,
    route_policy_sha256: str | None = None,
    executed_arm_id: str | None = None,
    baseline_arm_id: str | None = None,
    route_source: RouteDecisionSource | None = None,
    method_annotation: str | None = None,
    wall_budget_ms: float | None = None,
    require_host_verification: bool = True,
    expected_statement_ref_sha256: str | None = None,
    external_costs_path: Path | None = None,
) -> SolveScorecard:
    """Build a truthful per-solve SolveScorecard from the campaign's evidence-bound outcome.

    Raises `CampaignOutcomeRefusalError` when the recorded outcome cannot be reported faithfully.
    """
    outcome = evaluate_campaign_outcome(
        campaign_dir,
        spec=spec,
        rederive=rederive,
        require_host_verification=require_host_verification,
        expected_statement_ref_sha256=expected_statement_ref_sha256,
        external_costs_path=external_costs_path,
    )
    return _build_scorecard_from_outcome(
        campaign_dir,
        spec=spec,
        outcome=outcome,
        audit_json_path=audit_json_path,
        board_task_id=board_task_id,
        predicted_family=predicted_family,
        executed_family=executed_family,
        route_policy_id=route_policy_id,
        route_policy_sha256=route_policy_sha256,
        executed_arm_id=executed_arm_id,
        baseline_arm_id=baseline_arm_id,
        route_source=route_source,
        method_annotation=method_annotation,
        wall_budget_ms=wall_budget_ms,
        embed_host_kernel_verification=require_host_verification,
    )


def build_host_certified_scorecard(
    campaign_dir: Path,
    *,
    spec: CampaignTargetSpec,
    rederive: Rederive,
    expected_statement_ref_sha256: str | None = None,
    authorized_final_audit_shas: Sequence[str] = (),
) -> tuple[SolveScorecard, HostCertifiedDisposition]:
    """Build a host-certified SolveScorecard, admitting only audited or awaiting-final-audit."""
    outcome, disposition = evaluate_host_certified_outcome(
        campaign_dir,
        spec=spec,
        rederive=rederive,
        expected_statement_ref_sha256=expected_statement_ref_sha256,
        authorized_final_audit_shas=authorized_final_audit_shas,
    )
    return (
        _build_scorecard_from_outcome(
            campaign_dir,
            spec=spec,
            outcome=outcome,
            embed_host_kernel_verification=True,
        ),
        disposition,
    )


def build_campaign_ledger_entry(
    card: SolveScorecard,
    *,
    source_catalog: str,
    problem_key: str,
    source_receipt_path: str,
    recorded_utc: str,
    engine_version: str = "corvis-math-hfsm",
    executed_solver_id: str | None = None,
) -> OutcomeLedgerEntry:
    """Convert a SolveScorecard into a canonical OutcomeLedgerEntry (never fabricating nulls)."""
    return OutcomeLedgerEntry(
        entry_id=f"campaign:{card.slug}",
        problem_key=problem_key,
        board_task_id=card.board_task_id,
        source_catalog=source_catalog,
        source_sha256=None,
        statement_lock_sha256=card.statement_sha256,
        statement_contract_sha256=None,
        encoding_payload_sha256=None,
        predicted_family=card.predicted_family,
        executed_solver_id=executed_solver_id,
        executed_family=card.executed_family,
        executed_arm_id=card.executed_arm_id,
        baseline_arm_id=card.baseline_arm_id,
        route_source=card.route_source,
        method_annotation=card.method_annotation,
        engine_version=engine_version,
        image_digest=card.image_digest,
        budget_mode="campaign_engine_replay",
        seed=None,
        policy_version=card.route_policy_id,
        policy_sha256=card.route_policy_sha256,
        host=card.host,
        outcome_class=card.outcome_class,
        verified=card.verified,
        measured_wall_ms=card.total_measured_engine_wall_ms,
        solve_wall_ms=None,
        replay_wall_ms=card.independent_audit_wall_ms,
        measured_cpu_ms=card.total_measured_cpu_ms,
        peak_rss_mb=card.peak_rss_mb,
        llm_calls=card.llm_calls,
        token_breakdown=card.token_breakdown,
        retry_count=card.total_retries,
        storage_bytes=card.used_storage_bytes,
        certificate_sha256=card.sealed_artifact_sha256,
        result_file_sha256=None,
        source_receipt_path=source_receipt_path,
        recorded_utc=recorded_utc,
    )


def write_solve_scorecard(card: SolveScorecard, out_path: Path) -> None:
    """Persist a SolveScorecard as deterministic UTF-8 JSON."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(card.model_dump_json(indent=2) + "\n", encoding="utf-8")


def load_solve_scorecard(path: Path) -> SolveScorecard:
    """Strictly load and SHA-256 seal-verify a SolveScorecard from disk."""
    card = SolveScorecard.model_validate_json(path.read_text(encoding="utf-8"))
    expected = compute_scorecard_sha256(card)
    if card.scorecard_sha256 != expected:
        raise LedgerIntegrityError(
            f"SolveScorecard SHA-256 mismatch at {path}: "
            f"stored={card.scorecard_sha256[:16]} computed={expected[:16]}"
        )
    return card
