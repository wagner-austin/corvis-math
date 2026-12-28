"""Per-phase campaign cost aggregation from journal receipts and retained phase traces."""

from __future__ import annotations

import json
import math
import re
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from pydantic import ValidationError

from math_engine.adapters.store import CampaignStore
from math_engine.adapters.venue_registry import PriorArtSweepReceipt
from math_engine.exec_core.contracts import Receipt, ReceiptStatus
from math_engine.scorecard_models import (
    MeasurementStatus,
    PhaseCostRecord,
    ScorecardPhase,
    TelemetryFormatError,
    TokenBreakdown,
)
from math_engine.telemetry import RunTraceSummary, TraceSpan, known_peak, known_sum

_CAPABILITY_PHASE: dict[str, ScorecardPhase] = {
    "sweep_prior_art": ScorecardPhase.SCREENING,
    "probe_finite": ScorecardPhase.NATIVE_SEARCH,
    "finite_probe": ScorecardPhase.NATIVE_SEARCH,
    "native_search": ScorecardPhase.NATIVE_SEARCH,
    "retrieve_premises": ScorecardPhase.LEAN_FORMALIZATION_REPAIR,
    "propose_proof_branch": ScorecardPhase.LEAN_FORMALIZATION_REPAIR,
    "search_proof_branch": ScorecardPhase.LEAN_FORMALIZATION_REPAIR,
    "lean_repair": ScorecardPhase.LEAN_FORMALIZATION_REPAIR,
    "verify_shared_lean": ScorecardPhase.DUAL_KERNEL_VERIFICATION,
    "verify_lean": ScorecardPhase.DUAL_KERNEL_VERIFICATION,
    "audit_wait": ScorecardPhase.AUDIT_WAIT,
    "publish_wiki": ScorecardPhase.PUBLICATION,
}

# Bookkeeping/lookup actions are accounted separately and never mislabeled as solve phases.
_BOOKKEEPING_CAPABILITIES: frozenset[str] = frozenset({"recon_mathlib", "record_final_audit"})
_EXPORT_BYTES_RE = re.compile(r"\((\d+)\s+bytes\s+NDJSON\)")
# The runner names each action span `seq:<intent sequence id>:rev:<state revision>`.
_SPAN_SEQ_RE = re.compile(r"^seq:(\d+):")


def parse_export_bytes(detail: str | None) -> int | None:
    """Read the NDJSON byte count a second-kernel detail line records, if any."""
    if detail is None:
        return None
    m = _EXPORT_BYTES_RE.search(detail)
    return int(m.group(1)) if m is not None else None


def _audit_wall_ms(fields: dict[object, object], key: str, path: Path) -> float | None:
    """Seconds as milliseconds; absent or JSON null is unknown, anything else must be a
    nonnegative number whose milliseconds are finite."""
    val = fields.get(key)
    if val is None:
        return None
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise TelemetryFormatError(f"Audit JSON {path} {key}={val!r} is not a number")
    try:
        wall_ms = float(val) * 1000.0
    except OverflowError:
        wall_ms = math.inf
    if not math.isfinite(wall_ms):
        raise TelemetryFormatError(f"Audit JSON {path} {key}={val!r} is not a finite time")
    if wall_ms < 0:
        raise TelemetryFormatError(f"Audit JSON {path} {key}={val!r} is negative")
    return round(wall_ms, 3)


def _audit_count(fields: dict[object, object], key: str, path: Path) -> int | None:
    """A count kept exact as an int; absent or JSON null is unknown."""
    val = fields.get(key)
    if val is None:
        return None
    if isinstance(val, bool) or not isinstance(val, int):
        raise TelemetryFormatError(f"Audit JSON {path} {key}={val!r} is not a whole count")
    if val < 0:
        raise TelemetryFormatError(f"Audit JSON {path} {key}={val!r} is negative")
    return val


def _as_str(val: object) -> str | None:
    return val if isinstance(val, str) and val.strip() else None


def read_audit_metadata(
    audit_json_path: Path | None,
) -> tuple[float | None, str | None, str | None, int | None]:
    """Read elapsed wall, host, image digest and export bytes from an independent audit JSON."""
    if audit_json_path is None:
        return None, None, None, None
    try:
        raw_obj: object = json.loads(audit_json_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise TelemetryFormatError(f"Unreadable audit JSON {audit_json_path}: {exc}") from exc
    if not isinstance(raw_obj, dict):
        raise TelemetryFormatError(f"Audit JSON must be an object: {audit_json_path}")
    exec_obj: object = raw_obj.get("execution")
    exec_map: dict[object, object] = exec_obj if isinstance(exec_obj, dict) else {}

    elapsed_ms = _audit_wall_ms(exec_map, "elapsed_seconds", audit_json_path)
    if elapsed_ms is None:
        elapsed_ms = _audit_wall_ms(raw_obj, "elapsed_seconds", audit_json_path)

    host = _as_str(exec_map.get("host")) or _as_str(raw_obj.get("host"))
    digest = _as_str(exec_map.get("image_digest")) or _as_str(raw_obj.get("image_digest"))
    export_bytes = _audit_count(raw_obj, "export_bytes", audit_json_path)
    return elapsed_ms, host, digest, export_bytes


def read_prior_art_receipt_counts(
    campaign_dir: Path, default_hits: int, default_gaps: int
) -> tuple[int, int]:
    """Count retained prior-art hits and coverage gaps, defaulting to the run summary's."""
    receipt_path = campaign_dir / "prior_art_receipt.json"
    if not receipt_path.is_file():
        return default_hits, default_gaps
    try:
        sweep = PriorArtSweepReceipt.model_validate_json(receipt_path.read_bytes())
    except ValidationError as exc:
        raise TelemetryFormatError(
            f"Malformed prior_art_receipt.json at {receipt_path}: "
            f"{exc.error_count()} validation error(s)"
        ) from exc
    return len(sweep.hits), len(sweep.coverage_gaps)


def read_phase_traces(campaign_dir: Path) -> RunTraceSummary | None:
    """Strictly load the campaign's cumulative phase_traces.json, if retained."""
    trace_path = campaign_dir / "phase_traces.json"
    if not trace_path.is_file():
        return None
    try:
        return RunTraceSummary.model_validate_json(trace_path.read_text(encoding="utf-8"))
    except ValueError as exc:
        raise TelemetryFormatError(f"Malformed phase_traces.json at {trace_path}: {exc}") from exc


@dataclass(frozen=True)
class PhaseCostAggregate:
    """Journal action counts and per-phase cost records for one campaign directory."""

    phases: tuple[PhaseCostRecord, ...]
    unmeasured_phases: tuple[ScorecardPhase, ...]
    total_actions: int
    failed_actions: int
    total_retries: int
    bookkeeping_actions: int
    bookkeeping_wall_ms: float
    unclassified_actions: int
    unclassified_wall_ms: float
    total_measured_engine_wall_ms: float
    total_cpu_ms: float | None
    peak_rss_mb: float | None
    engine_llm_calls: int | None
    engine_tokens: TokenBreakdown | None


@dataclass(frozen=True)
class SpanCosts:
    """Costs over a set of actions' spans; every field is None unless every action was traced."""

    cpu_ms: float | None
    peak_rss_mb: float | None
    llm_calls: int | None
    tokens: TokenBreakdown | None


def _journal_receipts(journal_path: Path) -> tuple[Receipt, ...]:
    """Read validated campaign journal receipts in order; none when there is no journal."""
    if not journal_path.is_file():
        return ()
    entries = CampaignStore(journal_path.parent).read_journal()
    return tuple(e.receipt for e in entries if e.receipt is not None)


def _require_finite(what: str, *values: float | None) -> None:
    """Refuse a cost that is not a finite number: an infinite or overflowed total is no cost.

    Retained spans already refuse non-finite fields at parse; this catches the frozen journal
    receipt's elapsed time and sums of finite values that overflow.
    """
    for value in values:
        if value is not None and not math.isfinite(value):
            raise TelemetryFormatError(f"{what}={value!r} is not a finite cost")


def _span_costs(spans: list[TraceSpan | None]) -> SpanCosts:
    if not spans or None in spans:
        return SpanCosts(cpu_ms=None, peak_rss_mb=None, llm_calls=None, tokens=None)
    traced = tuple(sp for sp in spans if sp is not None)
    usages = tuple(sp.token_usage for sp in traced if sp.token_usage is not None)
    tokens = (
        TokenBreakdown(
            input_tokens=sum(u.input_tokens for u in usages),
            cached_input_tokens=sum(u.cached_input_tokens for u in usages),
            output_tokens=sum(u.output_tokens for u in usages),
            reasoning_tokens=sum(u.reasoning_tokens for u in usages),
        )
        if usages
        else None
    )
    cpu_ms = known_sum(tuple(sp.cpu_ms for sp in traced))
    _require_finite("summed span cpu_ms", cpu_ms)
    return SpanCosts(
        cpu_ms=cpu_ms,
        peak_rss_mb=known_peak(tuple(sp.peak_rss_mb for sp in traced)),
        llm_calls=sum(1 for sp in traced if sp.llm_invoked),
        tokens=tokens,
    )


def aggregate_phase_costs(
    campaign_dir: Path,
    phase_trace: RunTraceSummary | None,
    export_bytes: int | None,
) -> PhaseCostAggregate:
    """Map journal receipts and their own trace spans onto solve phases, never fabricating zeros.

    Costs are read from each receipt's span (matched by intent sequence id), never from a trace
    file's stored totals, so an old trace or a partly traced run cannot report a known total.
    """
    span_by_seq: dict[int, TraceSpan] = {}
    for sp in phase_trace.spans if phase_trace is not None else ():
        seq_match = _SPAN_SEQ_RE.match(sp.action_id or "")
        if seq_match is not None:
            span_by_seq[int(seq_match.group(1))] = sp

    # Map journal receipts cleanly: solve phases vs bookkeeping vs unclassified (never conflated)
    phase_wall_ms: dict[ScorecardPhase, float] = {}
    phase_actions: Counter[ScorecardPhase] = Counter()
    phase_failed: Counter[ScorecardPhase] = Counter()
    phase_retries: Counter[ScorecardPhase] = Counter()
    phase_receipts: dict[ScorecardPhase, list[str]] = {p: [] for p in ScorecardPhase}
    # Each receipt's own traced span, or None when it has none: an untraced action leaves its
    # phase's and the run's CPU/RSS unknown instead of letting the traced remainder stand in.
    phase_spans: dict[ScorecardPhase, list[TraceSpan | None]] = {p: [] for p in ScorecardPhase}
    action_spans: list[TraceSpan | None] = []
    attempt_seen: Counter[tuple[str, str]] = Counter()
    total_actions = 0
    failed_actions = 0
    total_retries = 0
    bookkeeping_actions = 0
    bookkeeping_wall_ms = 0.0
    unclassified_actions = 0
    unclassified_wall_ms = 0.0

    for rec in _journal_receipts(campaign_dir / "journal.jsonl"):
        total_actions += 1
        rec_span = span_by_seq.get(rec.intent_sequence_id)
        action_spans.append(rec_span)
        attempt_key = (rec.capability, rec.target_id)
        attempt_seen[attempt_key] += 1
        is_retry = attempt_seen[attempt_key] > 1
        if is_retry:
            total_retries += 1
        is_failed = rec.status is not ReceiptStatus.SUCCEEDED
        if is_failed:
            failed_actions += 1
        elapsed_ms = rec.elapsed_seconds * 1000.0
        _require_finite(f"journal seq {rec.intent_sequence_id} elapsed_ms", elapsed_ms)
        if rec.capability in _BOOKKEEPING_CAPABILITIES:
            bookkeeping_actions += 1
            bookkeeping_wall_ms += elapsed_ms
            continue
        phase = _CAPABILITY_PHASE.get(rec.capability)
        if phase is None:
            unclassified_actions += 1
            unclassified_wall_ms += elapsed_ms
            continue
        phase_wall_ms[phase] = phase_wall_ms.get(phase, 0.0) + elapsed_ms
        phase_spans[phase].append(rec_span)
        phase_actions[phase] += 1
        if is_failed:
            phase_failed[phase] += 1
        if is_retry:
            phase_retries[phase] += 1
        phase_receipts[phase].append(f"journal:seq={rec.intent_sequence_id}:{rec.capability}")

    total_measured_engine_wall_ms = round(sum(phase_wall_ms.values()), 3)
    _require_finite(
        "summed journal wall_ms",
        total_measured_engine_wall_ms,
        bookkeeping_wall_ms,
        unclassified_wall_ms,
    )
    phases: list[PhaseCostRecord] = []
    unmeasured_phases: list[ScorecardPhase] = []

    for phase in ScorecardPhase:
        if phase in phase_wall_ms:
            w_ms = round(phase_wall_ms[phase], 3)
            share = (
                round(w_ms / total_measured_engine_wall_ms, 6)
                if total_measured_engine_wall_ms > 0
                else 0.0
            )
            storage = export_bytes if phase is ScorecardPhase.DUAL_KERNEL_VERIFICATION else None
            phase_costs = _span_costs(phase_spans[phase])
            all_traced = None not in phase_spans[phase]
            m_status: MeasurementStatus = (
                "engine_only_partial"
                if (phase is ScorecardPhase.SCREENING or not all_traced)
                else "measured"
            )
            note = (
                "Engine-only duration from journal.jsonl; does not capture off-engine wall/CPU, "
                "and CPU/RSS stay unknown unless every action in the phase was traced."
                if m_status == "engine_only_partial"
                else "Measured from journal.jsonl + phase_traces.json (process high-water RSS)."
            )
            phases.append(
                PhaseCostRecord(
                    phase=phase,
                    measurement_status=m_status,
                    wall_ms=w_ms,
                    cpu_ms=phase_costs.cpu_ms,
                    peak_rss_mb=phase_costs.peak_rss_mb,
                    llm_calls=phase_costs.llm_calls,
                    token_breakdown=phase_costs.tokens,
                    wall_share_of_measured_engine=share,
                    action_count=phase_actions[phase],
                    failed_action_count=phase_failed[phase],
                    retry_count=phase_retries[phase],
                    storage_bytes=storage,
                    source_receipts=tuple(phase_receipts[phase]),
                    notes=note,
                )
            )
        else:
            unmeasured_phases.append(phase)
            phases.append(
                PhaseCostRecord(
                    phase=phase,
                    measurement_status="unmeasured",
                    notes=(
                        "Unmeasured: no solve-phase receipt recorded "
                        "(explicit null, never fabricated zero)."
                    ),
                )
            )

    run_costs = _span_costs(action_spans)
    return PhaseCostAggregate(
        total_cpu_ms=run_costs.cpu_ms,
        peak_rss_mb=run_costs.peak_rss_mb,
        engine_llm_calls=run_costs.llm_calls,
        engine_tokens=run_costs.tokens,
        phases=tuple(phases),
        unmeasured_phases=tuple(unmeasured_phases),
        total_actions=total_actions,
        failed_actions=failed_actions,
        total_retries=total_retries,
        bookkeeping_actions=bookkeeping_actions,
        bookkeeping_wall_ms=round(bookkeeping_wall_ms, 3),
        unclassified_actions=unclassified_actions,
        unclassified_wall_ms=round(unclassified_wall_ms, 3),
        total_measured_engine_wall_ms=total_measured_engine_wall_ms,
    )
