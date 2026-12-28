"""Campaign costs bound to each journal action's own span; an unmeasured cost stays unknown."""

from __future__ import annotations

import json
import math
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path

import pytest
from pydantic import ValidationError

from math_engine.adapters.store import JournalEntry
from math_engine.brain import AgendaDecision
from math_engine.brain.state import CampaignState, PriorArtResolutionReceipt
from math_engine.campaign_metadata import (
    CampaignMetadataFormatError,
    CampaignTelemetryMetadata,
    record_external_inputs,
    write_campaign_metadata,
)
from math_engine.campaign_models import compute_spec_sha256
from math_engine.campaign_outcome import (
    CampaignOutcomeRefusalError,
    load_campaign_spec,
    observed_agenda_decision,
)
from math_engine.exec_core.contracts import Intent, Receipt, ReceiptStatus, SideEffectClass
from math_engine.external_costs import (
    merge_external_input_records,
    resolve_campaign_external_inputs,
)
from math_engine.scorecard import (
    build_campaign_ledger_entry,
    build_campaign_scorecard,
    load_solve_scorecard,
    write_solve_scorecard,
)
from math_engine.scorecard_costs import read_audit_metadata
from math_engine.scorecard_models import (
    ExternalInputRecord,
    ExternalTokenBreakdown,
    ScorecardPhase,
    SolveScorecard,
    TelemetryFormatError,
    TokenBreakdown,
)
from math_engine.telemetry import (
    RunTraceSummary,
    TokenUsage,
    TraceCollector,
    TraceSpan,
    append_span_to_trace,
    known_peak,
    known_sum,
    merge_run_trace_summaries,
)
from tests.campaign_fixtures import (
    BoundCampaign,
    bind_calibration,
    load_state,
    load_summary,
    write_state,
    write_summary,
)

_USAGE = TokenUsage(
    model="fixture-model",
    input_tokens=100,
    cached_input_tokens=20,
    output_tokens=50,
    reasoning_tokens=10,
)
_MIB = 1024 * 1024


def _receipts(cdir: Path) -> list[Receipt]:
    entries = (
        JournalEntry.model_validate_json(line)
        for line in (cdir / "journal.jsonl").read_text(encoding="utf-8").splitlines()
        if line.strip()
    )
    return [e.receipt for e in entries if e.receipt is not None]


def _span(rec: Receipt, cpu_ms: float | None, rss_mb: float | None, *, llm: bool) -> TraceSpan:
    return TraceSpan(
        stage=rec.capability,
        action_id=f"seq:{rec.intent_sequence_id}:rev:{rec.intent_sequence_id - 1}",
        started_utc="2026-12-17T00:00:00Z",
        wall_ms=rec.elapsed_seconds * 1000.0,
        cpu_ms=cpu_ms,
        peak_rss_mb=rss_mb,
        host="worker-a",
        llm_invoked=llm,
        token_usage=_USAGE if llm else None,
    )


def _write_trace(cdir: Path, spans: tuple[TraceSpan, ...]) -> None:
    # Stored totals that contradict the spans: reporting must never read them.
    (cdir / "phase_traces.json").write_text(
        RunTraceSummary(
            run_name="campaign:fixture",
            host="worker-a",
            total_wall_ms=0.0,
            total_cpu_ms=0.0,
            peak_rss_mb=0.0,
            llm_calls=0,
            total_input_tokens=0,
            total_cached_input_tokens=0,
            total_output_tokens=0,
            total_reasoning_tokens=0,
            spans=spans,
        ).model_dump_json(),
        encoding="utf-8",
    )


def _matched_spans(
    cdir: Path, edit: Callable[[int, Receipt], TraceSpan | None] | None = None
) -> tuple[TraceSpan, ...]:
    """Span i (1-based, journal order) costs i ms CPU and 10*i MB RSS; Lean calls a model."""
    spans: list[TraceSpan] = []
    for i, rec in enumerate(_receipts(cdir), start=1):
        sp = _span(rec, float(i), 10.0 * i, llm=rec.capability == "verify_shared_lean")
        chosen = edit(i, rec) if edit is not None else sp
        if chosen is not None:
            spans.append(chosen)
    return tuple(spans)


def _cli_card(tmp_path: Path, bound: BoundCampaign) -> SolveScorecard:
    out = tmp_path / "card.json"
    spec = load_campaign_spec(bound.campaign_dir)
    card = build_campaign_scorecard(
        bound.campaign_dir,
        spec=spec,
        rederive=observed_agenda_decision(bound.campaign_dir, spec, bound.lean_base_dir),
    )
    write_solve_scorecard(card, out)
    return load_solve_scorecard(out)


def _phase(card: SolveScorecard, phase: ScorecardPhase) -> tuple[str, float | None, float | None]:
    (record,) = (p for p in card.phases if p.phase is phase)
    return record.measurement_status, record.cpu_ms, record.peak_rss_mb


def test_a_fully_journal_matched_trace_reports_its_known_totals_through_the_cli(
    tmp_path: Path,
) -> None:
    bound = bind_calibration(tmp_path)
    receipts = _receipts(bound.campaign_dir)
    n = len(receipts)
    lean_index = next(i for i, r in enumerate(receipts, 1) if r.capability == "verify_shared_lean")
    _write_trace(bound.campaign_dir, _matched_spans(bound.campaign_dir))

    card = _cli_card(tmp_path, bound)
    assert card.total_measured_cpu_ms == n * (n + 1) / 2
    assert card.peak_rss_mb == 10.0 * n
    assert card.llm_calls == 1
    assert card.token_breakdown == TokenBreakdown(
        input_tokens=100, cached_input_tokens=20, output_tokens=50, reasoning_tokens=10
    )
    assert _phase(card, ScorecardPhase.DUAL_KERNEL_VERIFICATION) == (
        "measured",
        float(lean_index),
        10.0 * lean_index,
    )
    # Screening is engine-only by definition: its prior-art venues run off the engine.
    assert _phase(card, ScorecardPhase.SCREENING)[0] == "engine_only_partial"
    assert card.end_to_end_wall_ms_complete is False


def _drop_lean(_i: int, rec: Receipt) -> TraceSpan | None:
    return None if rec.capability == "verify_shared_lean" else _span(rec, 1.0, 1.0, llm=False)


def _unknown_lean_cpu(i: int, rec: Receipt) -> TraceSpan:
    return _span(rec, None if rec.capability == "verify_shared_lean" else 1.0, 10.0 * i, llm=False)


def _untagged(_i: int, rec: Receipt) -> TraceSpan:
    return _span(rec, 1.0, 1.0, llm=False).model_copy(update={"action_id": None})


@pytest.mark.parametrize(
    ("edit", "lean_status", "peak_known"),
    [
        (_drop_lean, "engine_only_partial", False),
        (_unknown_lean_cpu, "measured", True),
        (_untagged, "engine_only_partial", False),
        (None, "engine_only_partial", False),
    ],
    ids=["action_without_span", "span_without_cpu", "historical_untagged_spans", "no_trace"],
)
def test_an_unmeasured_action_leaves_cpu_unknown_never_zero(
    tmp_path: Path,
    edit: Callable[[int, Receipt], TraceSpan | None] | None,
    lean_status: str,
    peak_known: bool,
) -> None:
    bound = bind_calibration(tmp_path)
    if edit is not None:
        _write_trace(bound.campaign_dir, _matched_spans(bound.campaign_dir, edit))
    card = _cli_card(tmp_path, bound)
    assert card.total_measured_cpu_ms is None
    assert (card.peak_rss_mb is not None) is peak_known
    status, cpu, _rss = _phase(card, ScorecardPhase.DUAL_KERNEL_VERIFICATION)
    assert (status, cpu) == (lean_status, None)
    entry = build_campaign_ledger_entry(
        card,
        source_catalog="campaign_run",
        problem_key="campaign:calibration_euclid",
        source_receipt_path="run_summary.json",
        recorded_utc="2026-12-17T00:00:00Z",
    )
    assert entry.measured_cpu_ms is None


def _paused(bound: BoundCampaign) -> None:
    summary = load_summary(bound.campaign_dir)
    write_summary(
        bound.campaign_dir,
        summary.model_copy(update={"final_mode": "PAUSED", "final_stop_code": "PAUSED_BUDGET"}),
    )


def _no_rederive(state: CampaignState) -> AgendaDecision:
    raise AssertionError(f"a paused campaign is never re-derived ({state.slug})")


def _card(bound: BoundCampaign, **kwargs: object) -> SolveScorecard:
    spec = load_campaign_spec(bound.campaign_dir)
    audit = kwargs.get("audit_json_path")
    budget = kwargs.get("wall_budget_ms")
    return build_campaign_scorecard(
        bound.campaign_dir,
        spec=spec,
        rederive=_no_rederive,
        audit_json_path=audit if isinstance(audit, Path) else None,
        wall_budget_ms=budget if isinstance(budget, float) else None,
    )


def _write_journal(cdir: Path, rows: tuple[tuple[str, ReceiptStatus, float], ...]) -> None:
    template = _receipts(cdir)[0]
    state = load_state(cdir)
    lines: list[str] = []
    for seq, (cap, status, elapsed) in enumerate(rows, start=1):
        lines.append(
            JournalEntry(
                kind="intent",
                intent=Intent(
                    run_id=template.run_id,
                    sequence_id=seq,
                    capability=cap,
                    target_id=template.target_id,
                    statement_sha256=template.statement_sha256,
                    revision=state.revision,
                    epoch=template.epoch,
                    payload_json="{}",
                    side_effect=SideEffectClass.READ,
                    idempotent=True,
                ),
            ).model_dump_json()
        )
        lines.append(
            JournalEntry(
                kind="receipt",
                receipt=template.model_copy(
                    update={
                        "intent_sequence_id": seq,
                        "capability": cap,
                        "status": status,
                        "elapsed_seconds": elapsed,
                        "detail": f"{cap}:{status.value}",
                    }
                ),
            ).model_dump_json()
        )
    (cdir / "journal.jsonl").write_text("\n".join(lines) + "\n", encoding="utf-8")
    write_state(cdir, state.model_copy(update={"last_committed_sequence_id": len(rows)}))


def test_failures_retries_bookkeeping_and_unclassified_actions_are_counted_apart(
    tmp_path: Path,
) -> None:
    bound = bind_calibration(tmp_path)
    _paused(bound)
    _write_journal(
        bound.campaign_dir,
        (
            ("sweep_prior_art", ReceiptStatus.FAILED, 0.5),
            ("verify_shared_lean", ReceiptStatus.FAILED, 1.0),
            ("verify_shared_lean", ReceiptStatus.FAILED, 1.0),
            ("verify_shared_lean", ReceiptStatus.SUCCEEDED, 0.5),
            ("custom_unknown_cap", ReceiptStatus.SUCCEEDED, 0.2),
            ("recon_mathlib", ReceiptStatus.SUCCEEDED, 0.25),
        ),
    )
    card = _card(bound, wall_budget_ms=100.0)
    assert (card.total_actions, card.failed_actions, card.total_retries) == (6, 3, 2)
    assert (card.unclassified_actions, card.unclassified_wall_ms) == (1, 200.0)
    assert (card.bookkeeping_actions, card.bookkeeping_wall_ms) == (1, 250.0)
    assert card.total_measured_engine_wall_ms == 3000.0
    # Three action-required findings, ordered by cause: the retained 10 MB export, then these.
    assert [f.cause_code for f in card.top_drag_causes] == [
        "oversized_export_artifact",
        "retry_drag",
        "wall_budget_exceeded",
    ]
    assert card.action_required_code == "oversized_export_artifact"
    lean = next(p for p in card.phases if p.phase is ScorecardPhase.DUAL_KERNEL_VERIFICATION)
    assert (lean.action_count, lean.failed_action_count, lean.retry_count) == (3, 2, 2)


def test_a_journal_reaching_every_phase_leaves_none_unmeasured(tmp_path: Path) -> None:
    bound = bind_calibration(tmp_path)
    _paused(bound)
    capabilities = (
        "sweep_prior_art",
        "probe_finite",
        "lean_repair",
        "verify_shared_lean",
        "audit_wait",
        "publish_wiki",
    )
    _write_journal(
        bound.campaign_dir, tuple((cap, ReceiptStatus.SUCCEEDED, 0.5) for cap in capabilities)
    )
    card = _card(bound)
    assert {p.phase for p in card.phases if p.action_count == 1} == set(ScorecardPhase)
    assert card.unmeasured_phases == () and card.measured_phase_count == len(ScorecardPhase)
    assert "unmeasured_phase_telemetry" not in {f.cause_code for f in card.top_drag_causes}


def test_a_campaign_without_a_journal_has_every_phase_unmeasured(tmp_path: Path) -> None:
    bound = bind_calibration(tmp_path)
    _paused(bound)
    (bound.campaign_dir / "journal.jsonl").unlink()
    card = _card(bound)
    assert card.total_actions == 0
    assert set(card.unmeasured_phases) == set(ScorecardPhase)
    assert "unmeasured_phase_telemetry" in {f.cause_code for f in card.top_drag_causes}


@pytest.mark.parametrize(
    ("export_bytes", "storage_bytes", "causes"),
    [
        (6 * _MIB, 12 * _MIB, {"oversized_export_artifact", "oversized_campaign_storage"}),
        (3 * _MIB, 4 * _MIB, {"oversized_export_artifact"}),
        (int(9.5 * _MIB), int(10.5 * _MIB), {"oversized_export_artifact"}),
        (None, 12 * _MIB, {"oversized_campaign_storage"}),
        (None, _MIB, set()),
    ],
)
def test_storage_findings_separate_the_export_from_the_rest(
    tmp_path: Path, export_bytes: int | None, storage_bytes: int, causes: set[str]
) -> None:
    bound = bind_calibration(tmp_path)
    _paused(bound)
    state = load_state(bound.campaign_dir)
    assert state.dual_kernel_receipt is not None
    detail = "nanoda_bin ok" + (f" ({export_bytes} bytes NDJSON)" if export_bytes else "")
    write_state(
        bound.campaign_dir,
        state.model_copy(
            update={
                "budget_ledger": state.budget_ledger.model_copy(
                    update={"used_storage_bytes": storage_bytes}
                ),
                "dual_kernel_receipt": state.dual_kernel_receipt.model_copy(
                    update={"second_kernel_detail": detail}
                ),
            }
        ),
    )
    card = _card(bound)
    storage_causes = {"oversized_export_artifact", "oversized_campaign_storage"}
    assert {f.cause_code for f in card.top_drag_causes} & storage_causes == causes
    assert card.export_bytes == export_bytes
    if export_bytes is not None and export_bytes >= 5 * _MIB:
        assert card.action_required_code == "oversized_export_artifact"


def test_independent_audit_metadata_is_read_from_its_execution_block(tmp_path: Path) -> None:
    bound = bind_calibration(tmp_path)
    _paused(bound)
    audit = tmp_path / "audit.json"
    audit.write_text(
        json.dumps(
            {
                "execution": {"elapsed_seconds": 6.155, "host": "worker-b", "image_digest": "d1"},
                "elapsed_seconds": 99.0,
                "export_bytes": 512,
            }
        ),
        encoding="utf-8",
    )
    card = _card(bound, audit_json_path=audit)
    expected = (6155.0, "worker-b", "d1")
    assert (card.independent_audit_wall_ms, card.host, card.image_digest) == expected
    # An execution block without a time falls back to the top level; a blank host is no host.
    audit.write_text(
        json.dumps({"execution": {"host": "worker-b"}, "elapsed_seconds": 2.5, "host": " "}),
        encoding="utf-8",
    )
    fallback = _card(bound, audit_json_path=audit)
    assert (fallback.independent_audit_wall_ms, fallback.host) == (2500.0, "worker-b")
    # An absent or null measurement stays unknown, never zero.
    audit.write_text(json.dumps({"execution": "not a block", "host": " "}), encoding="utf-8")
    unknown = _card(bound, audit_json_path=audit)
    assert (unknown.independent_audit_wall_ms, unknown.host) == (None, "local")
    audit.write_text(
        json.dumps({"execution": {"elapsed_seconds": None}, "export_bytes": None}),
        encoding="utf-8",
    )
    assert read_audit_metadata(audit) == (None, None, None, None)
    # A count past float precision stays exact.
    audit.write_text('{"export_bytes": 9007199254740993}', encoding="utf-8")
    assert read_audit_metadata(audit)[3] == 9007199254740993


def _write(rel: str, data: bytes) -> Callable[[Path, Path], None]:
    def _put(cdir: Path, _audit: Path) -> None:
        (cdir / rel).write_bytes(data)

    return _put


def _audit(data: bytes | None) -> Callable[[Path, Path], None]:
    def _put(_cdir: Path, audit: Path) -> None:
        if data is None:
            audit.unlink()
        else:
            audit.write_bytes(data)

    return _put


def _trace_span(field: str, value: bytes) -> Callable[[Path, Path], None]:
    """A retained trace whose one span holds `value` (raw JSON) for `field`."""
    wall = b"" if field == "wall_ms" else b'"wall_ms": 1.0, '
    span = b'{"stage": "s", "started_utc": "t", "host": "h", %s"%s": %s}' % (
        wall,
        field.encode(),
        value,
    )
    return _write(
        "phase_traces.json",
        b'{"run_name": "r", "host": "h", "total_wall_ms": 1.0, "total_cpu_ms": null, '
        b'"peak_rss_mb": null, "llm_calls": 0, "total_input_tokens": 0, '
        b'"total_cached_input_tokens": 0, "total_output_tokens": 0, '
        b'"total_reasoning_tokens": 0, "spans": [' + span + b"]}",
    )


def _journal_elapsed(seconds: float) -> Callable[[Path, Path], None]:
    """The retained journal with its first receipt's elapsed time replaced."""

    def _put(cdir: Path, _audit: Path) -> None:
        lines = (cdir / "journal.jsonl").read_text(encoding="utf-8").splitlines()
        first = next(i for i, line in enumerate(lines) if json.loads(line).get("receipt"))
        raw = json.loads(lines[first])
        raw["receipt"]["elapsed_seconds"] = seconds
        lines[first] = json.dumps(raw)
        (cdir / "journal.jsonl").write_text("\n".join(lines) + "\n", encoding="utf-8")

    return _put


def _overflowing_cpu(cdir: Path, _audit: Path) -> None:
    """Every action traced with a finite CPU time whose sum overflows a float."""
    _write_trace(cdir, _matched_spans(cdir, lambda _i, rec: _span(rec, 1e308, 1.0, llm=False)))


@pytest.mark.parametrize(
    ("damage", "message"),
    [
        (_trace_span("cpu_ms", b"Infinity"), "Malformed phase_traces.json"),
        (_trace_span("peak_rss_mb", b"Infinity"), "Malformed phase_traces.json"),
        (_trace_span("wall_ms", b"NaN"), "Malformed phase_traces.json"),
        (_overflowing_cpu, "summed span cpu_ms=inf is not a finite cost"),
        (_journal_elapsed(math.inf), "elapsed_ms=inf is not a finite cost"),
        (_journal_elapsed(1e308), "elapsed_ms=inf is not a finite cost"),
        (_write("prior_art_receipt.json", b"{bad json"), "Malformed prior_art_receipt.json"),
        (_write("prior_art_receipt.json", b"\xff\xfe"), "Malformed prior_art_receipt.json"),
        (_write("prior_art_receipt.json", b"[]"), "Malformed prior_art_receipt.json"),
        (_write("prior_art_receipt.json", b'{"hits": "bad"}'), "Malformed prior_art_receipt.json"),
        (_write("phase_traces.json", b"{bad"), "Malformed phase_traces.json"),
        (_write("journal.jsonl", b'{"kind": "receipt"}\n'), "Malformed journal.jsonl"),
        (_write("journal.jsonl", b"\xff\n"), "Malformed journal.jsonl"),
        (_audit(b"[]"), "Audit JSON must be an object"),
        (_audit(b"{bad"), "Unreadable audit JSON"),
        (_audit(b"\xff\xfe"), "Unreadable audit JSON"),
        (_audit(None), "Unreadable audit JSON"),
        (_audit(b'{"elapsed_seconds": -1}'), "elapsed_seconds=-1 is negative"),
        (_audit(b'{"elapsed_seconds": NaN}'), "elapsed_seconds=nan is not a finite time"),
        (_audit(b'{"execution": {"elapsed_seconds": Infinity}}'), "=inf is not a finite time"),
        # Finite seconds whose milliseconds overflow, and an int too large for a float.
        (_audit(b'{"elapsed_seconds": 1e308}'), "elapsed_seconds=1e+308 is not a finite time"),
        (_audit(b'{"elapsed_seconds": 1' + b"0" * 400 + b"}"), "is not a finite time"),
        (_audit(b'{"elapsed_seconds": "12"}'), "elapsed_seconds='12' is not a number"),
        (_audit(b'{"elapsed_seconds": true}'), "elapsed_seconds=True is not a number"),
        (_audit(b'{"export_bytes": -1}'), "export_bytes=-1 is negative"),
        (_audit(b'{"export_bytes": 12.5}'), "export_bytes=12.5 is not a whole count"),
        (_audit(b'{"export_bytes": 12.0}'), "export_bytes=12.0 is not a whole count"),
    ],
)
def test_malformed_cost_inputs_are_refusals_that_write_nothing(
    tmp_path: Path,
    damage: Callable[[Path, Path], None],
    message: str,
) -> None:
    bound = bind_calibration(tmp_path)
    _paused(bound)
    audit = tmp_path / "audit.json"
    audit.write_text("{}", encoding="utf-8")
    damage(bound.campaign_dir, audit)
    before = {p.name: p.read_bytes() for p in bound.campaign_dir.iterdir() if p.is_file()}
    spec = load_campaign_spec(bound.campaign_dir)
    with pytest.raises(CampaignOutcomeRefusalError) as refusal:
        build_campaign_scorecard(
            bound.campaign_dir,
            spec=spec,
            rederive=_no_rederive,
            audit_json_path=audit,
        )
    assert refusal.value.code == "COST_INPUT_MALFORMED"
    assert message in refusal.value.detail
    after = {p.name: p.read_bytes() for p in bound.campaign_dir.iterdir() if p.is_file()}
    assert after == before


def test_prior_art_counts_come_from_the_retained_receipt(tmp_path: Path) -> None:
    bound = bind_calibration(tmp_path)
    _paused(bound)
    raw = json.loads((bound.campaign_dir / "prior_art_receipt.json").read_text(encoding="utf-8"))
    if not raw.get("hits"):
        raw["hits"] = [
            {
                "venue_id": "arxiv",
                "record_id": "0000.00001",
                "title": "Synthetic hit",
                "url": "https://arxiv.org/abs/0000.00001",
                "raw_body_sha256": "a" * 64,
            }
        ]
    (bound.campaign_dir / "prior_art_receipt.json").write_text(json.dumps(raw), encoding="utf-8")
    card = _card(bound)
    assert card.prior_art_hits == len(raw["hits"]) > 0
    assert card.prior_art_gaps == len(raw["coverage_gaps"]) > 0
    assert "prior_art_coverage_gaps" in {f.cause_code for f in card.top_drag_causes}
    (bound.campaign_dir / "prior_art_receipt.json").unlink()
    summary = load_summary(bound.campaign_dir)
    card = _card(bound)
    assert (card.prior_art_hits, card.prior_art_gaps) == (
        summary.prior_art_hits,
        summary.prior_art_gaps,
    )


def test_known_totals_require_every_measurement() -> None:
    assert known_sum((1.0, 2.5)) == 3.5
    assert known_sum((1.0, None)) is None
    assert known_sum(()) == 0.0
    assert known_peak((1.0, 4.0)) == 4.0
    assert known_peak((1.0, None)) is None
    assert known_peak(()) is None


def test_a_collected_span_measures_child_cpu_and_rss_on_the_named_host(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("ERDOS_HOST_NAME", "worker-a")
    collector = TraceCollector("probe")
    with collector.span("child_cpu"):
        subprocess.run([sys.executable, "-c", "sum(range(50000))"], check=True)
    summary = collector.summarize()
    assert summary.host == "worker-a"
    assert summary.total_cpu_ms is not None and summary.total_cpu_ms >= 0.0
    assert summary.peak_rss_mb is not None and summary.peak_rss_mb > 0.0


def test_appending_or_merging_an_unmeasured_span_never_erases_the_unknown() -> None:
    measured = TraceSpan(
        stage="a", action_id="seq:1:rev:0", started_utc="t", wall_ms=1.0, cpu_ms=2.0,
        peak_rss_mb=3.0, host="h",
    )
    unmeasured = measured.model_copy(
        update={"action_id": "seq:2:rev:1", "cpu_ms": None, "peak_rss_mb": None}
    )
    first = append_span_to_trace(None, measured)
    assert (first.total_cpu_ms, first.peak_rss_mb) == (2.0, 3.0)
    both = append_span_to_trace(first, unmeasured)
    assert (both.total_cpu_ms, both.peak_rss_mb) == (None, None)
    alone = append_span_to_trace(None, unmeasured)
    assert (alone.total_cpu_ms, alone.peak_rss_mb) == (None, None)
    merged = merge_run_trace_summaries(first, alone)
    assert (merged.total_cpu_ms, merged.peak_rss_mb) == (None, None)
    assert merge_run_trace_summaries(None, first).total_cpu_ms == 2.0


def _ext_rec(kind: str, session: str, sha: str, **extra: object) -> dict[str, object]:
    return {"kind": kind, "session_id": session, "evidence_sha256": sha, **extra}


def _ext_tok(
    inp: int | None, out: int | None, cached: int | None = 0, reason: int | None = 0,
) -> dict[str, int | None]:
    return {"input_tokens": inp, "cached_input_tokens": cached,
            "output_tokens": out, "reasoning_tokens": reason}


def _write_ext_costs(
    path: Path, records: list[dict[str, object]], *, slug: str, spec_sha: str
) -> Path:
    doc = {"schema_version": 1, "campaign_slug": slug, "spec_sha256": spec_sha, "records": records}
    path.write_text(json.dumps(doc) + "\n", encoding="utf-8")
    return path


def test_external_costs_report_measured_proposer_readback_audit_and_prior_art(
    tmp_path: Path,
) -> None:
    bound = bind_calibration(tmp_path)
    spec = load_campaign_spec(bound.campaign_dir)
    spec_sha, state = compute_spec_sha256(spec), load_state(bound.campaign_dir)
    assert (
        state.readback_receipt
        and state.sealed_artifact_sha256
        and state.final_audit_artifact_sha256
    )
    ext_path = _write_ext_costs(
        tmp_path / "external_costs.json",
        [
            _ext_rec("semantic_readback", state.readback_receipt.reviewer_id,
                     state.readback_receipt.readback_sha256, wall_ms=1450.25, llm_calls=1,
                     token_breakdown=_ext_tok(800, 220, 100, 40), model="codex-readback-v1"),
            _ext_rec("proof_artifact", "proposer-session-1", state.sealed_artifact_sha256,
                     wall_ms=5200.5, llm_calls=3,
                     token_breakdown=_ext_tok(2400, 600, 300, 120), model="proposer-model-v1"),
            _ext_rec("final_audit", "auditor-session-1", state.final_audit_artifact_sha256,
                     wall_ms=2100.125, llm_calls=2,
                     token_breakdown=_ext_tok(1500, 380, 0, 50), model="codex-audit-v1"),
        ],
        slug=spec.slug, spec_sha=spec_sha,
    )
    before = {p.name: p.read_bytes() for p in bound.campaign_dir.iterdir() if p.is_file()}
    out = tmp_path / "card.json"
    built = build_campaign_scorecard(
        bound.campaign_dir,
        spec=spec,
        rederive=observed_agenda_decision(bound.campaign_dir, spec, bound.lean_base_dir),
        external_costs_path=ext_path,
    )
    write_solve_scorecard(built, out)
    assert {
        p.name: p.read_bytes() for p in bound.campaign_dir.iterdir() if p.is_file()
    } == before
    card = load_solve_scorecard(out)
    assert all(r.cost_status == "measured" for r in card.external_inputs)
    by_kind = {r.kind: r for r in card.external_inputs}
    assert (by_kind["proof_artifact"].supplied_by, by_kind["final_audit"].supplied_by,
            by_kind["semantic_readback"].model) == (
        "proposer-session-1", "auditor-session-1", "codex-readback-v1"
    )
    s = card.external_cost_summary
    assert s is not None
    assert (
        s.measured_input_count, s.untracked_input_count, s.all_external_inputs_measured,
        s.wall_ms_complete, s.tokens_complete, s.measured_llm_calls, s.measured_wall_ms,
        s.untracked_kinds, s.missing_wall_ms_kinds, s.missing_token_kinds,
    ) == (3, 0, True, True, True, 6, 8750.875, (), (), ())
    assert s.token_breakdown == ExternalTokenBreakdown(
        input_tokens=4700, cached_input_tokens=400, output_tokens=1200, reasoning_tokens=210
    )

    tampered = json.loads(out.read_text(encoding="utf-8"))
    tampered["external_cost_summary"]["measured_llm_calls"] = 99
    out.write_text(json.dumps(tampered), encoding="utf-8")
    with pytest.raises(ValidationError, match="external_cost_summary must match"):
        load_solve_scorecard(out)

    prior = PriorArtResolutionReceipt(
        venue_id="arxiv", source_url="https://example.test/p", raw_body_sha256="c" * 64,
        target_statement_sha256=state.primary_statement_sha256() or ("0" * 64),
        exact_statement_match=True, implication_checked=True,
        verified_by="prior-art-auditor", summary="verified prior art",
    )
    _paused(bound)
    write_state(bound.campaign_dir, state.model_copy(update={"prior_art_verified": prior}))
    pa_costs = _write_ext_costs(
        tmp_path / "pa.json",
        [_ext_rec("prior_art_resolution", "prior-art-auditor", "c" * 64, wall_ms=950.0)],
        slug=spec.slug, spec_sha=spec_sha,
    )
    pa_card = build_campaign_scorecard(
        bound.campaign_dir, spec=spec, rederive=_no_rederive, external_costs_path=pa_costs,
    )
    pa_rec = next(r for r in pa_card.external_inputs if r.kind == "prior_art_resolution")
    assert (pa_rec.cost_status, pa_rec.wall_ms, pa_rec.llm_calls) == ("measured", 950.0, None)


def test_external_costs_partial_nullable_tokens_and_historical_preservation(
    tmp_path: Path,
) -> None:
    hist_bound = bind_calibration(tmp_path / "hist")
    _paused(hist_bound)
    hist_card = _card(hist_bound)
    raw_hist = json.loads(hist_card.model_dump_json())
    raw_hist.pop("external_cost_summary", None)
    raw_hist.pop("inactive_external_inputs", None)
    for rec in raw_hist.get("external_inputs", []):
        for k in ("cost_status", "wall_ms", "llm_calls", "token_breakdown"):
            rec.pop(k, None)
    hist_path = tmp_path / "legacy_scorecard.json"
    hist_path.write_text(json.dumps(raw_hist), encoding="utf-8")
    hist = load_solve_scorecard(hist_path)
    assert hist.external_cost_summary is None and hist.inactive_external_inputs == ()
    assert all(
        r.cost_status == "external_untracked" and r.wall_ms is None
        and r.llm_calls is None and r.token_breakdown is None
        for r in hist.external_inputs
    )
    bound = bind_calibration(tmp_path)
    _paused(bound)
    state = load_state(bound.campaign_dir)
    assert state.readback_receipt is not None and state.sealed_artifact_sha256 is not None
    spec = load_campaign_spec(bound.campaign_dir)
    spec_sha = compute_spec_sha256(spec)
    rb_rev, rb_sha = state.readback_receipt.reviewer_id, state.readback_receipt.readback_sha256

    wall_only = _write_ext_costs(tmp_path / "w.json", [
        _ext_rec("semantic_readback", rb_rev, rb_sha, wall_ms=0.001),
        _ext_rec("proof_artifact", "det-script", state.sealed_artifact_sha256,
                 wall_ms=250.0, llm_calls=0),
    ], slug=spec.slug, spec_sha=spec_sha)
    card_w = build_campaign_scorecard(
        bound.campaign_dir, spec=spec, rederive=_no_rederive, external_costs_path=wall_only
    )
    s_w = card_w.external_cost_summary
    assert s_w is not None and (
        s_w.measured_input_count, s_w.untracked_input_count, s_w.all_external_inputs_measured,
        s_w.wall_ms_complete, s_w.tokens_complete, s_w.measured_wall_ms, s_w.measured_llm_calls,
        s_w.token_breakdown, s_w.untracked_kinds, s_w.missing_wall_ms_kinds,
        s_w.missing_token_kinds,
    ) == (
        2, 1, False, False, False, 250.001, 0, None,
        ("final_audit",), ("final_audit",), ("semantic_readback", "final_audit"),
    )
    raw_audit = next(
        r for r in json.loads(card_w.model_dump_json())["external_inputs"]
        if r["kind"] == "final_audit"
    )
    assert set(raw_audit) == {"kind", "supplied_by", "evidence_sha256", "cost_status"}

    # Explicit nulls for unreported cached/reasoning tokens stay null through sum & set incomplete.
    null_tok = _write_ext_costs(tmp_path / "nt.json", [
        _ext_rec("semantic_readback", rb_rev, rb_sha, llm_calls=1,
                 token_breakdown=_ext_tok(120, 30, cached=None, reason=None)),
        _ext_rec("proof_artifact", "prop-1", state.sealed_artifact_sha256,
                 llm_calls=1, token_breakdown=_ext_tok(200, 50, cached=20, reason=10)),
    ], slug=spec.slug, spec_sha=spec_sha)
    card_nt = build_campaign_scorecard(
        bound.campaign_dir, spec=spec, rederive=_no_rederive, external_costs_path=null_tok
    )
    s_nt = card_nt.external_cost_summary
    assert s_nt is not None and (
        s_nt.measured_wall_ms, s_nt.tokens_complete, s_nt.missing_wall_ms_kinds,
        s_nt.missing_token_kinds, s_nt.token_breakdown,
    ) == (
        None, False, ("semantic_readback", "proof_artifact", "final_audit"),
        ("semantic_readback", "final_audit"),
        ExternalTokenBreakdown(
            input_tokens=320, cached_input_tokens=None, output_tokens=80, reasoning_tokens=None
        ),
    )
    tiny_only = _write_ext_costs(
        tmp_path / "tiny.json", [_ext_rec("semantic_readback", rb_rev, rb_sha, wall_ms=0.0004)],
        slug=spec.slug, spec_sha=spec_sha,
    )
    card_tiny = build_campaign_scorecard(
        bound.campaign_dir, spec=spec, rederive=_no_rederive, external_costs_path=tiny_only
    )
    s_tiny = card_tiny.external_cost_summary
    assert s_tiny is not None and s_tiny.measured_wall_ms == 0.0004


def test_external_cost_model_truthfulness_merge_and_inactive_proof(tmp_path: Path) -> None:
    def _tb(i: int, c: int | None, o: int, r: int | None) -> ExternalTokenBreakdown:
        return ExternalTokenBreakdown(
            input_tokens=i, cached_input_tokens=c, output_tokens=o, reasoning_tokens=r
        )

    sha = "a" * 64
    tok, tok_null = _tb(10, 0, 5, 0), _tb(10, None, 5, None)
    tok_fill, tok_zero = _tb(10, 3, 5, 2), _tb(0, None, 0, None)
    b: dict[str, object] = {"kind": "final_audit", "supplied_by": "s", "evidence_sha256": sha}
    m = {**b, "cost_status": "measured"}
    for payload, msg in (
        ({"kind": "final_audit", "evidence_sha256": sha}, "supplied_by"),
        ({**b, "supplied_by": "   "}, "blank"),
        ({**m, "llm_calls": 1, "token_breakdown": tok, "model": "  "}, "model must not be blank"),
        ({**b, "wall_ms": 1.0}, "external_untracked record must leave"),
        ({**m, "supplied_by": None, "wall_ms": 1.0}, "requires non-null supplied_by"),
        (m, "requires wall_ms and/or token_breakdown"),
        ({**m, "wall_ms": 1e13}, "less than or equal"),
        ({**m, "llm_calls": 1, "token_breakdown": tok_zero}, "positive total"),
        ({**m, "llm_calls": 0, "token_breakdown": tok}, "requires llm_calls >= 1"),
        ({**m, "wall_ms": 1.0, "llm_calls": 1}, "requires non-null token_breakdown"),
        ({**m, "wall_ms": 1.0, "model": "m"}, "requires non-null token_breakdown"),
    ):
        with pytest.raises(ValidationError, match=msg):
            ExternalInputRecord.model_validate(payload)
    with pytest.raises(ValidationError, match="cached_input_tokens"):
        ExternalTokenBreakdown.model_validate({"input_tokens": 10, "output_tokens": 5})

    u_none = ExternalInputRecord(kind="final_audit", supplied_by=None, evidence_sha256=sha)
    u_s1 = ExternalInputRecord(kind="final_audit", supplied_by="s1", evidence_sha256=sha)
    u_s2 = ExternalInputRecord(kind="final_audit", supplied_by="s2", evidence_sha256=sha)
    m_wall = ExternalInputRecord(
        kind="final_audit", supplied_by="s1", evidence_sha256=sha,
        cost_status="measured", wall_ms=10.0,
    )
    m_tok = ExternalInputRecord(
        kind="final_audit", supplied_by="s1", evidence_sha256=sha,
        cost_status="measured", llm_calls=1, token_breakdown=tok_null, model="aud-v1",
    )
    m_fill = m_tok.model_copy(update={"token_breakdown": tok_fill})
    m_full = ExternalInputRecord(
        kind="final_audit", supplied_by="s1", evidence_sha256=sha,
        cost_status="measured", wall_ms=10.0, llm_calls=1, token_breakdown=tok_fill, model="aud-v1",
    )
    m_diff = m_wall.model_copy(update={"wall_ms": 20.0})
    # S2-B: untracked-only pairs append unchanged (exact base semantics; never replace first).
    assert merge_external_input_records((u_none,), (u_s1,)) == (u_none, u_s1)
    assert merge_external_input_records((u_s1,), (u_s1,)) == (u_s1,)
    assert merge_external_input_records((u_s1,), (u_s2,)) == (u_s1, u_s2)
    assert merge_external_input_records((u_none, u_s1), (m_wall,)) == (m_wall,)
    assert merge_external_input_records((m_wall,), (u_s1,)) == (m_wall,)
    assert merge_external_input_records((m_wall,), (m_wall,)) == (m_wall,)
    # Complementary wall-only + nullable-token + complete-token records merge per field.
    assert merge_external_input_records((m_wall, m_tok), (m_fill,)) == (m_full,)
    for other in (m_tok, m_fill, m_wall):
        assert merge_external_input_records((m_full,), (other,)) == (m_full,)
    with pytest.raises(TelemetryFormatError, match="Conflicting supplied_by"):
        merge_external_input_records((m_wall,), (u_s2,))
    with pytest.raises(TelemetryFormatError, match="Conflicting measured external costs"):
        merge_external_input_records((m_wall,), (m_diff,))
    bad_tok = ExternalTokenBreakdown(
        input_tokens=10, cached_input_tokens=99, output_tokens=5, reasoning_tokens=2
    )
    m_bad_tok = m_fill.model_copy(update={"token_breakdown": bad_tok})
    with pytest.raises(TelemetryFormatError, match="Conflicting measured external costs"):
        merge_external_input_records((m_full,), (m_bad_tok,))

    # S2-1 & S3-1: inactive proof A + inactive prior_art stay beside sum; first untracked wins.
    bound = bind_calibration(tmp_path)
    _paused(bound)
    spec, state = load_campaign_spec(bound.campaign_dir), load_state(bound.campaign_dir)
    assert state.sealed_artifact_sha256 and state.final_audit_artifact_sha256
    aud_sha = state.final_audit_artifact_sha256
    aud_u1 = ExternalInputRecord(kind="final_audit", supplied_by="aud-1", evidence_sha256=aud_sha)
    aud_u2 = ExternalInputRecord(kind="final_audit", supplied_by="aud-2", evidence_sha256=aud_sha)
    resolved_u = resolve_campaign_external_inputs(state, spec, persisted=(aud_u1, aud_u2))
    assert next(r for r in resolved_u if r.kind == "final_audit").supplied_by == "aud-1"
    proof_a = ExternalInputRecord(
        kind="proof_artifact", supplied_by="prop-a", evidence_sha256="b" * 64,
        cost_status="measured", wall_ms=777.0,
    )
    pa_inactive = ExternalInputRecord(
        kind="prior_art_resolution", supplied_by="pa-prev", evidence_sha256="c" * 64,
        cost_status="measured", wall_ms=12.0,
    )
    proof_b = ExternalInputRecord(
        kind="proof_artifact", supplied_by="prop-b", evidence_sha256=state.sealed_artifact_sha256,
        cost_status="measured", wall_ms=333.0,
    )
    record_external_inputs(bound.campaign_dir, (proof_a, pa_inactive, proof_b))
    card_inact = build_campaign_scorecard(bound.campaign_dir, spec=spec, rederive=_no_rederive)
    assert card_inact.inactive_external_inputs == (proof_a, pa_inactive)
    assert card_inact.external_cost_summary is not None
    assert card_inact.external_cost_summary.measured_wall_ms == 333.0
    raw_inact = json.loads(card_inact.model_dump_json())
    for bad_rec in (u_s1, proof_b):
        raw_inact["inactive_external_inputs"] = [json.loads(bad_rec.model_dump_json())]
        with pytest.raises(ValidationError, match="non-active measured records"):
            SolveScorecard.model_validate_json(json.dumps(raw_inact))
    with pytest.raises(CampaignMetadataFormatError, match="Conflicting measured"):
        record_external_inputs(bound.campaign_dir, (proof_b.model_copy(update={"wall_ms": 99.0}),))


def test_malformed_cross_campaign_and_mismatched_external_costs_refuse(
    tmp_path: Path,
) -> None:
    v2_bound = bind_calibration(tmp_path / "v2")
    v3_bound = bind_calibration(tmp_path / "v3")
    v2_spec = load_campaign_spec(v2_bound.campaign_dir).model_copy(update={"slug": "cal_v2"})
    v3_spec = load_campaign_spec(v3_bound.campaign_dir).model_copy(update={"slug": "cal_v3"})
    (v2_bound.campaign_dir / "spec.json").write_text(v2_spec.model_dump_json(indent=2))
    (v3_bound.campaign_dir / "spec.json").write_text(v3_spec.model_dump_json(indent=2))
    write_campaign_metadata(
        v2_bound.campaign_dir,
        CampaignTelemetryMetadata(slug=v2_spec.slug, spec_sha256=compute_spec_sha256(v2_spec)),
    )
    write_campaign_metadata(
        v3_bound.campaign_dir,
        CampaignTelemetryMetadata(slug=v3_spec.slug, spec_sha256=compute_spec_sha256(v3_spec)),
    )
    write_state(
        v2_bound.campaign_dir,
        load_state(v2_bound.campaign_dir).model_copy(update={"slug": "cal_v2"}),
    )
    write_state(
        v3_bound.campaign_dir,
        load_state(v3_bound.campaign_dir).model_copy(update={"slug": "cal_v3"}),
    )
    write_summary(
        v2_bound.campaign_dir,
        load_summary(v2_bound.campaign_dir).model_copy(update={"slug": "cal_v2"}),
    )
    write_summary(
        v3_bound.campaign_dir,
        load_summary(v3_bound.campaign_dir).model_copy(update={"slug": "cal_v3"}),
    )
    v2_state = load_state(v2_bound.campaign_dir)
    assert v2_state.readback_receipt and v2_state.sealed_artifact_sha256
    v2_spec_sha, v3_spec_sha = compute_spec_sha256(v2_spec), compute_spec_sha256(v3_spec)
    v2_costs = _write_ext_costs(
        tmp_path / "v2_costs.json",
        [
            _ext_rec("semantic_readback", v2_state.readback_receipt.reviewer_id,
                     v2_state.readback_receipt.readback_sha256, wall_ms=100.0),
            _ext_rec("proof_artifact", "prop-v2", v2_state.sealed_artifact_sha256, wall_ms=200.0),
        ],
        slug=v2_spec.slug, spec_sha=v2_spec_sha,
    )
    with pytest.raises(CampaignOutcomeRefusalError) as ref_cross:
        build_campaign_scorecard(
            v3_bound.campaign_dir,
            spec=v3_spec,
            rederive=observed_agenda_decision(
                v3_bound.campaign_dir, v3_spec, v3_bound.lean_base_dir
            ),
            external_costs_path=v2_costs,
        )
    err_cross = ref_cross.value.detail
    assert ref_cross.value.code == "COST_INPUT_MALFORMED"
    assert "campaign binding mismatch" in err_cross
    assert v2_spec_sha in err_cross and v3_spec_sha in err_cross and v3_spec.slug != v2_spec.slug

    bound = bind_calibration(tmp_path)
    _paused(bound)
    spec, state = load_campaign_spec(bound.campaign_dir), load_state(bound.campaign_dir)
    spec_sha = compute_spec_sha256(spec)
    assert state.readback_receipt and state.sealed_artifact_sha256
    rb_sha, rb_rev = state.readback_receipt.readback_sha256, state.readback_receipt.reviewer_id

    def _run_scorecard(ec_path: Path) -> str:
        before = {p.name: p.read_bytes() for p in bound.campaign_dir.iterdir() if p.is_file()}
        with pytest.raises(CampaignOutcomeRefusalError) as refusal:
            build_campaign_scorecard(
                bound.campaign_dir,
                spec=spec,
                rederive=_no_rederive,
                external_costs_path=ec_path,
            )
        assert refusal.value.code == "COST_INPUT_MALFORMED"
        assert {
            p.name: p.read_bytes() for p in bound.campaign_dir.iterdir() if p.is_file()
        } == before
        return refusal.value.detail

    assert "Malformed external cost JSON" in _run_scorecard(tmp_path / "missing.json")
    real_f = _write_ext_costs(
        tmp_path / "r.json", [_ext_rec("semantic_readback", rb_rev, rb_sha, wall_ms=10.0)],
        slug=spec.slug, spec_sha=spec_sha,
    )
    link_f = tmp_path / "link.json"
    link_f.symlink_to(real_f)
    assert "must not be a symlink" in _run_scorecard(link_f)

    def _doc(recs: list[dict[str, object]], slug: str = spec.slug, sha: str = spec_sha) -> bytes:
        return json.dumps({
            "schema_version": 1, "campaign_slug": slug, "spec_sha256": sha, "records": recs
        }).encode()

    def _raw_wall(val: str) -> bytes:
        return (
            f'{{"schema_version":1,"campaign_slug":"{spec.slug}","spec_sha256":"{spec_sha}",'
            f'"records":[{{"kind":"semantic_readback","session_id":"{rb_rev}",'
            f'"evidence_sha256":"{rb_sha}","wall_ms":{val}}}]}}'
        ).encode()

    raw_cases: list[tuple[bytes, str]] = [
        (b"{bad", "Malformed external cost JSON"), (b"\xff\xfe", "Malformed external cost JSON"),
        (_doc([]), "Malformed external cost JSON"),
        (json.dumps({"campaign_slug": spec.slug, "spec_sha256": spec_sha,
                     "records": [_ext_rec("semantic_readback", rb_rev, rb_sha, wall_ms=10.0)]})
         .encode(), "schema_version"),
        (_doc([_ext_rec("semantic_readback", rb_rev, rb_sha, wall_ms=10.0)], slug="  "), "blank"),
        (_doc([_ext_rec("semantic_readback", rb_rev, rb_sha, wall_ms=10.0)], sha="0" * 64),
         "campaign binding mismatch"),
        (_doc([_ext_rec("semantic_readback", rb_rev, rb_sha, wall_ms=-5.0)]), "Malformed"),
        (_doc([_ext_rec("semantic_readback", rb_rev, rb_sha, wall_ms=0.0)]), "Malformed"),
        (_raw_wall("NaN"), "Malformed"), (_raw_wall("Infinity"), "Malformed"),
        (_doc([_ext_rec("semantic_readback", rb_rev, rb_sha, wall_ms=10.0),
               _ext_rec("semantic_readback", rb_rev, rb_sha, wall_ms=20.0)]), "duplicate"),
        (_doc([_ext_rec("semantic_readback", rb_rev, rb_sha, llm_calls=1,
                        token_breakdown={"input_tokens": 10, "output_tokens": 5})]), "Malformed"),
        (_doc([_ext_rec("semantic_readback", rb_rev, rb_sha, llm_calls=1,
                        token_breakdown=_ext_tok(0, 0, None, None))]), "positive"),
        (_doc([_ext_rec("semantic_readback", rb_rev, "e" * 64, wall_ms=10.0)]), "digest mismatch"),
        (_doc([_ext_rec("semantic_readback", "wrong-rev", rb_sha, wall_ms=10.0)]), "session"),
        (_doc([_ext_rec("prior_art_resolution", "a", "c" * 64, wall_ms=10.0)]), "no active"),
        (_doc([_ext_rec("semantic_readback", rb_rev, rb_sha, wall_ms=1e13)]), "Malformed"),
        (_doc([_ext_rec("semantic_readback", rb_rev, rb_sha, llm_calls=10_000_001,
                        token_breakdown=_ext_tok(10, 0, 5, 0))]), "Malformed"),
        (_doc([_ext_rec("semantic_readback", rb_rev, rb_sha, llm_calls=1,
                        token_breakdown=_ext_tok(10**12 + 1, 0, 5, 0))]), "Malformed"),
    ]
    bad_file = tmp_path / "bad_ext.json"
    for payload, expected_msg in raw_cases:
        bad_file.write_bytes(payload)
        assert expected_msg in _run_scorecard(bad_file)
    meta_path = bound.campaign_dir / "campaign_metadata.json"
    orig_meta = meta_path.read_bytes()
    record_external_inputs(bound.campaign_dir, (ExternalInputRecord(
        kind="semantic_readback", supplied_by="wrong-persisted", evidence_sha256=rb_sha,
        cost_status="measured", wall_ms=10.0,
    ),))
    with pytest.raises(CampaignOutcomeRefusalError) as ref_p:
        build_campaign_scorecard(bound.campaign_dir, spec=spec, rederive=_no_rederive)
    assert ref_p.value.code == "COST_INPUT_MALFORMED"
    assert "Persisted measured external cost session" in ref_p.value.detail
    meta_path.write_bytes(orig_meta)
