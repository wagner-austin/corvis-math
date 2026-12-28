"""Canonical closed-loop outcome ledger aggregator."""

from __future__ import annotations

import statistics
from collections import Counter
from pathlib import Path

from math_engine.outcome_ledger_models import (
    FamilyOutcomeStats,
    OutcomeLedger,
    OutcomeLedgerEntry,
    compute_ledger_sha256,
    family_outcome_counts,
)
from math_engine.scorecard_models import (
    DragFinding,
    LedgerConflictError,
    LedgerIntegrityError,
    OutcomeClass,
    ScorecardPhase,
)

SEVERITY_ORDER: dict[str, int] = {"action_required": 0, "warn": 1, "info": 2}
_MIN_SHADOW_EVAL_PROBLEMS = 20
_MIN_SHADOW_EVAL_FAMILIES = 2


def select_top_findings(findings: list[DragFinding]) -> tuple[DragFinding, ...]:
    """Return at most 3 highest-severity deterministic DragFindings."""
    ordered = sorted(findings, key=lambda f: (SEVERITY_ORDER[f.severity], f.cause_code))
    return tuple(ordered[:3])


def first_action_required(findings: tuple[DragFinding, ...]) -> str | None:
    """Return the first `action_required` cause code among ordered findings, if any."""
    for finding in findings:
        if finding.severity == "action_required":
            return finding.cause_code
    return None


def _deduplicate_entries(
    entries: tuple[OutcomeLedgerEntry, ...],
) -> tuple[OutcomeLedgerEntry, ...]:
    """Idempotently deduplicate identical entry_ids and reject conflicting duplicates."""
    by_id: dict[str, OutcomeLedgerEntry] = {}
    ordered: list[OutcomeLedgerEntry] = []
    for entry in entries:
        existing = by_id.get(entry.entry_id)
        if existing is not None:
            if existing.model_dump_json() != entry.model_dump_json():
                raise LedgerConflictError(
                    f"Conflicting duplicate OutcomeLedgerEntry for entry_id={entry.entry_id!r}"
                )
            continue
        by_id[entry.entry_id] = entry
        ordered.append(entry)
    return tuple(ordered)


def aggregate_outcome_ledger(
    entries: tuple[OutcomeLedgerEntry, ...],
    *,
    ledger_id: str,
    generated_utc: str,
) -> OutcomeLedger:
    """Idempotently aggregate OutcomeLedgerEntries into an immutable SHA-256-sealed ledger."""
    deduped = _deduplicate_entries(entries)
    outcome_counts = dict(sorted(Counter(e.outcome_class.value for e in deduped).items()))
    budget_mode_counts = dict(
        sorted(Counter(e.budget_mode or "unrecorded" for e in deduped).items())
    )
    unique_problems = len({e.problem_key for e in deduped})
    by_family: dict[str, list[OutcomeLedgerEntry]] = {}
    for entry in deduped:
        fam_label = (
            entry.executed_family.value
            if entry.executed_family is not None
            else (
                entry.predicted_family.value
                if entry.predicted_family is not None
                else "unassigned"
            )
        )
        by_family.setdefault(fam_label, []).append(entry)

    family_stats: list[FamilyOutcomeStats] = []
    non_unsupported = 0
    observed_executed_families: set[str] = set()
    eligible_problem_revs: set[tuple[str, str | None]] = set()
    total_timeouts = 0
    total_infra = 0
    total_known_retries = 0
    total_divergences = 0
    total_unsupported = 0

    for entry in deduped:
        if (
            entry.executed_family is not None
            and entry.outcome_class
            not in {OutcomeClass.UNSUPPORTED_SCHEMA, OutcomeClass.INFRASTRUCTURE_FAILURE}
        ):
            observed_executed_families.add(entry.executed_family.value)
            eligible_problem_revs.add((entry.problem_key, entry.source_sha256))

    for fam_name in sorted(by_family):
        group = by_family[fam_name]
        counts = Counter(e.outcome_class for e in group)
        walls = [e.measured_wall_ms for e in group if e.measured_wall_ms is not None]
        med_wall = round(statistics.median(walls), 3) if walls else None
        known_retries = sum(e.retry_count for e in group if e.retry_count is not None)
        unknown_retries = sum(1 for e in group if e.retry_count is None)
        divs = sum(
            1
            for e in group
            if e.predicted_family is not None
            and e.executed_family is not None
            and e.predicted_family is not e.executed_family
        )
        non_unsup_group = len(group) - counts[OutcomeClass.UNSUPPORTED_SCHEMA]
        non_unsupported += non_unsup_group
        total_timeouts += counts[OutcomeClass.CENSORED_TIMEOUT]
        total_infra += counts[OutcomeClass.INFRASTRUCTURE_FAILURE]
        total_known_retries += known_retries
        total_divergences += divs
        total_unsupported += counts[OutcomeClass.UNSUPPORTED_SCHEMA]

        family_stats.append(
            FamilyOutcomeStats.model_validate(
                {
                    "family": fam_name,
                    "attempted": len(group),
                    **family_outcome_counts(counts),
                    "known_retry_total": known_retries,
                    "unknown_retry_entries": unknown_retries,
                    "route_divergence_count": divs,
                    "median_measured_wall_ms": med_wall,
                    "total_measured_wall_ms": round(sum(walls), 3),
                }
            )
        )

    unique_eligible = len(eligible_problem_revs)
    eligible_shadow = (
        unique_eligible >= _MIN_SHADOW_EVAL_PROBLEMS
        and len(observed_executed_families) >= _MIN_SHADOW_EVAL_FAMILIES
    )
    gate_reason = (
        f"Eligible for Phase 5A shadow evaluation ONLY (not automatic weight mutation): "
        f"{unique_eligible} independent executed problems across "
        f"{len(observed_executed_families)} observed solver families."
        if eligible_shadow
        else (
            f"Blocked from shadow evaluation: requires >= {_MIN_SHADOW_EVAL_PROBLEMS} independent "
            f"non-infra executed problems across >= {_MIN_SHADOW_EVAL_FAMILIES} observed solver "
            f"families (observed {unique_eligible} across {len(observed_executed_families)})."
        )
    )

    bottlenecks: list[DragFinding] = []
    if total_infra > 0:
        bottlenecks.append(
            DragFinding(
                cause_code="infra_error_drag",
                severity="action_required",
                phase=None,
                metric_summary=f"infra_failures={total_infra} / entries={len(deduped)}",
                detail="Infrastructure failures occurred during batch or campaign execution.",
                recommended_action="Inspect host/container logs before tuning solver budgets.",
            )
        )
    if total_divergences > 0:
        bottlenecks.append(
            DragFinding(
                cause_code="route_family_divergence",
                severity="action_required",
                phase=ScorecardPhase.SCREENING,
                metric_summary=f"divergences={total_divergences} / entries={len(deduped)}",
                detail="Executed solver family diverged from ranker predicted family.",
                recommended_action="Evaluate decoupled RoutePolicy in Phase 5A shadow mode.",
            )
        )
    if non_unsupported > 0 and total_timeouts / non_unsupported >= 0.10:
        bottlenecks.append(
            DragFinding(
                cause_code="timeout_drag",
                severity="action_required" if total_timeouts / non_unsupported >= 0.25 else "warn",
                phase=ScorecardPhase.NATIVE_SEARCH,
                metric_summary=(
                    f"timeouts={total_timeouts}/{non_unsupported} "
                    f"({total_timeouts / non_unsupported * 100:.1f}%)"
                ),
                detail="Censored timeouts consume >= 10% of executable runs.",
                recommended_action="Tighten short-budget slices and prioritize faster families.",
            )
        )
    if total_known_retries > 0:
        bottlenecks.append(
            DragFinding(
                cause_code="retry_drag",
                severity="warn",
                phase=ScorecardPhase.LEAN_FORMALIZATION_REPAIR,
                metric_summary=f"known_retries={total_known_retries} across {len(deduped)} entries",
                detail="Multi-iteration retries were recorded across executable runs.",
                recommended_action="Profile repair loop latency before staging persistent Lean.",
            )
        )
    if deduped and total_unsupported / len(deduped) >= 0.20:
        bottlenecks.append(
            DragFinding(
                cause_code="unsupported_schema_drag",
                severity="info",
                phase=ScorecardPhase.SCREENING,
                metric_summary=(
                    f"unsupported={total_unsupported}/{len(deduped)} "
                    f"({total_unsupported / len(deduped) * 100:.1f}%)"
                ),
                detail=(
                    "Unformalized prose catalogs remain unsupported until faithful encoders exist."
                ),
                recommended_action=(
                    "Add typed graph/algebraic encoders for concrete target families."
                ),
            )
        )

    top_bottlenecks = select_top_findings(bottlenecks)
    action_req = first_action_required(top_bottlenecks)
    variance = (
        f"OUTCOME_VARIANCE scope=ledger ledger_id={ledger_id} entries={len(deduped)} "
        f"unique={unique_problems} complete={outcome_counts.get('complete_theorem', 0)} "
        f"witness={outcome_counts.get('finite_witness', 0)} timeouts={total_timeouts} "
        f"infra={total_infra} divergences={total_divergences} retries={total_known_retries} "
        f"shadow_gate={'OPEN' if eligible_shadow else 'CLOSED'}"
    )
    if action_req is not None:
        variance = f"{variance} ACTION_REQUIRED:{action_req}"

    provisional = OutcomeLedger(
        ledger_id=ledger_id,
        generated_utc=generated_utc,
        entry_count=len(deduped),
        unique_problem_count=unique_problems,
        non_unsupported_count=non_unsupported,
        unique_eligible_problem_count=unique_eligible,
        families_covered=len(observed_executed_families),
        eligible_for_shadow_policy_eval=eligible_shadow,
        policy_update_gate_reason=gate_reason,
        budget_mode_counts=budget_mode_counts,
        outcome_counts=outcome_counts,
        family_stats=tuple(family_stats),
        top_bottlenecks=top_bottlenecks,
        action_required_code=action_req,
        outcome_variance_line=variance,
        entries=deduped,
        ledger_sha256="0" * 64,
    )
    digest = compute_ledger_sha256(provisional)
    return provisional.model_copy(update={"ledger_sha256": digest})


def write_outcome_ledger(ledger: OutcomeLedger, out_path: Path) -> None:
    """Persist an OutcomeLedger as deterministic UTF-8 JSON."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(ledger.model_dump_json(indent=2) + "\n", encoding="utf-8")


def load_outcome_ledger(path: Path) -> OutcomeLedger:
    """Strictly load, seal-verify, and recompute-check an OutcomeLedger from disk."""
    ledger = OutcomeLedger.model_validate_json(path.read_text(encoding="utf-8"))
    expected = compute_ledger_sha256(ledger)
    if ledger.ledger_sha256 != expected:
        raise LedgerIntegrityError(
            f"OutcomeLedger SHA-256 mismatch at {path}: "
            f"stored={ledger.ledger_sha256[:16]} computed={expected[:16]}"
        )
    if ledger.entry_count != len(ledger.entries):
        raise LedgerIntegrityError(
            f"OutcomeLedger entry_count mismatch at {path}: "
            f"entry_count={ledger.entry_count} != len(entries)={len(ledger.entries)}"
        )
    rebuilt = aggregate_outcome_ledger(
        ledger.entries,
        ledger_id=ledger.ledger_id,
        generated_utc=ledger.generated_utc,
    )
    if rebuilt != ledger:
        raise LedgerIntegrityError(
            f"OutcomeLedger aggregate mismatch at {path}: "
            "stored summary fields do not match recomputed entries"
        )
    return ledger
