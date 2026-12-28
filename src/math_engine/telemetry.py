"""Compact monotonic wall/CPU/RSS timing and truthful LLM token tracing across math_engine."""

from __future__ import annotations

import os
import resource
import socket
import time
from collections.abc import Iterator
from contextlib import contextmanager
from datetime import UTC, datetime

from pydantic import BaseModel, Field, model_validator

from math_engine.exec_core.contracts import STRICT_CONFIG


class TokenUsage(BaseModel):
    """Verbatim LLM token accounting (present ONLY when an LLM callback actually ran)."""

    model_config = STRICT_CONFIG

    model: str = Field(min_length=1)
    input_tokens: int = Field(ge=0)
    cached_input_tokens: int = Field(ge=0, default=0)
    output_tokens: int = Field(ge=0)
    reasoning_tokens: int = Field(ge=0, default=0)


class TraceSpan(BaseModel):
    """Single timed pipeline/solver stage with truthful LLM invocation & token fields."""

    model_config = STRICT_CONFIG

    stage: str = Field(min_length=1)
    action_id: str | None = None
    started_utc: str = Field(min_length=1)
    # A measurement is a finite number or unknown (None); Infinity and NaN are neither.
    wall_ms: float = Field(ge=0.0, allow_inf_nan=False)
    cpu_ms: float | None = Field(default=None, ge=0.0, allow_inf_nan=False)
    peak_rss_mb: float | None = Field(default=None, ge=0.0, allow_inf_nan=False)
    host: str = Field(min_length=1)
    image_digest: str | None = None
    llm_invoked: bool = False
    token_usage: TokenUsage | None = None
    detail: str | None = None

    @model_validator(mode="after")
    def _validate_token_truthfulness(self) -> TraceSpan:
        if not self.llm_invoked and self.token_usage is not None:
            raise ValueError("token_usage must be None when llm_invoked=False")
        if self.llm_invoked and self.token_usage is None:
            raise ValueError("token_usage is required when llm_invoked=True")
        return self


class RunTraceSummary(BaseModel):
    """Aggregated per-run timing and token totals embedded onto harvest/solver/batch receipts.

    `total_cpu_ms` and `peak_rss_mb` are None when any contributing span lacks that
    measurement: a total over partly unknown spans is unknown, never the known subset or zero.
    """

    model_config = STRICT_CONFIG

    run_name: str = Field(min_length=1)
    host: str = Field(min_length=1)
    image_digest: str | None = None
    total_wall_ms: float = Field(ge=0.0, allow_inf_nan=False)
    total_cpu_ms: float | None = Field(ge=0.0, allow_inf_nan=False)
    peak_rss_mb: float | None = Field(ge=0.0, allow_inf_nan=False)
    llm_calls: int = Field(ge=0)
    total_input_tokens: int = Field(ge=0)
    total_cached_input_tokens: int = Field(ge=0)
    total_output_tokens: int = Field(ge=0)
    total_reasoning_tokens: int = Field(ge=0)
    budget_seconds: float | None = Field(default=None, gt=0.0, allow_inf_nan=False)
    budget_exhausted: bool = False
    spans: tuple[TraceSpan, ...] = ()


def known_sum(values: tuple[float | None, ...]) -> float | None:
    """Sum measurements, or None when any one is unknown."""
    known = tuple(v for v in values if v is not None)
    return round(sum(known), 3) if len(known) == len(values) else None


def known_peak(values: tuple[float | None, ...]) -> float | None:
    """Maximum of measurements, or None when any one is unknown or none were taken."""
    known = tuple(v for v in values if v is not None)
    return round(max(known), 3) if known and len(known) == len(values) else None


def append_span_to_trace(
    trace: RunTraceSummary | None,
    span: TraceSpan,
    *,
    run_name: str = "replay_verify",
    budget_seconds: float | None = None,
    budget_exhausted: bool = False,
) -> RunTraceSummary:
    """Append a timed span (such as consumer verification replay) onto a RunTraceSummary."""
    if trace is None:
        in_tok = span.token_usage.input_tokens if span.token_usage is not None else 0
        cached_tok = span.token_usage.cached_input_tokens if span.token_usage is not None else 0
        out_tok = span.token_usage.output_tokens if span.token_usage is not None else 0
        reason_tok = span.token_usage.reasoning_tokens if span.token_usage is not None else 0
        return RunTraceSummary(
            run_name=run_name,
            host=span.host,
            image_digest=span.image_digest,
            total_wall_ms=round(span.wall_ms, 3),
            total_cpu_ms=known_sum((span.cpu_ms,)),
            peak_rss_mb=known_peak((span.peak_rss_mb,)),
            llm_calls=1 if span.token_usage is not None else 0,
            total_input_tokens=in_tok,
            total_cached_input_tokens=cached_tok,
            total_output_tokens=out_tok,
            total_reasoning_tokens=reason_tok,
            budget_seconds=budget_seconds,
            budget_exhausted=budget_exhausted,
            spans=(span,),
        )
    extra_llm = 1 if span.token_usage is not None else 0
    extra_in = span.token_usage.input_tokens if span.token_usage is not None else 0
    extra_cached = span.token_usage.cached_input_tokens if span.token_usage is not None else 0
    extra_out = span.token_usage.output_tokens if span.token_usage is not None else 0
    extra_reason = span.token_usage.reasoning_tokens if span.token_usage is not None else 0
    return RunTraceSummary(
        run_name=trace.run_name,
        host=trace.host,
        image_digest=trace.image_digest,
        total_wall_ms=round(trace.total_wall_ms + span.wall_ms, 3),
        total_cpu_ms=known_sum((trace.total_cpu_ms, span.cpu_ms)),
        peak_rss_mb=known_peak((trace.peak_rss_mb, span.peak_rss_mb)),
        llm_calls=trace.llm_calls + extra_llm,
        total_input_tokens=trace.total_input_tokens + extra_in,
        total_cached_input_tokens=trace.total_cached_input_tokens + extra_cached,
        total_output_tokens=trace.total_output_tokens + extra_out,
        total_reasoning_tokens=trace.total_reasoning_tokens + extra_reason,
        budget_seconds=budget_seconds if budget_seconds is not None else trace.budget_seconds,
        budget_exhausted=trace.budget_exhausted or budget_exhausted,
        spans=(*trace.spans, span),
    )


def current_peak_rss_mb() -> float:
    """Return max peak RSS in MiB across self and waited children (single-process/container scope).

    Note: `RUSAGE_CHILDREN` reports the maximum RSS of any single waited child process, not
    aggregate concurrent memory across threads; per-problem container isolation provides exact
    per-job attribution.
    """
    self_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    child_kb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    return round(max(self_kb, child_kb) / 1024.0, 3)


def current_total_cpu_ms() -> float:
    """Return cumulative user+system CPU milliseconds across self and waited children."""
    u_self = resource.getrusage(resource.RUSAGE_SELF)
    u_child = resource.getrusage(resource.RUSAGE_CHILDREN)
    total_sec = (u_self.ru_utime + u_self.ru_stime) + (u_child.ru_utime + u_child.ru_stime)
    return total_sec * 1000.0


_current_total_cpu_ms = current_total_cpu_ms


class TraceCollector:
    """Lightweight monotonic span collector producing an immutable RunTraceSummary."""

    def __init__(
        self,
        run_name: str,
        *,
        host: str | None = None,
        image_digest: str | None = None,
        budget_seconds: float | None = None,
    ) -> None:
        self._run_name = run_name
        self._host = (
            host
            if host is not None
            else (os.environ.get("ERDOS_HOST_NAME") or socket.gethostname())
        )
        self._image_digest = (
            image_digest if image_digest is not None else os.environ.get("ERDOS_IMAGE_DIGEST")
        )
        self._budget_seconds = budget_seconds
        self._t0_wall = time.perf_counter_ns()
        self._t0_cpu_ms = _current_total_cpu_ms()
        self._spans: list[TraceSpan] = []

    def record_span(
        self,
        *,
        stage: str,
        started_utc: str,
        wall_ms: float,
        action_id: str | None = None,
        cpu_ms: float | None = None,
        peak_rss_mb: float | None = None,
        token_usage: TokenUsage | None = None,
        detail: str | None = None,
    ) -> TraceSpan:
        """Append one completed span directly."""
        span = TraceSpan(
            stage=stage,
            action_id=action_id,
            started_utc=started_utc,
            wall_ms=round(wall_ms, 3),
            cpu_ms=round(cpu_ms, 3) if cpu_ms is not None else None,
            peak_rss_mb=round(peak_rss_mb, 3) if peak_rss_mb is not None else None,
            host=self._host,
            image_digest=self._image_digest,
            llm_invoked=token_usage is not None,
            token_usage=token_usage,
            detail=detail,
        )
        self._spans.append(span)
        return span

    @contextmanager
    def span(self, stage: str, *, detail: str | None = None) -> Iterator[None]:
        """Time a deterministic non-LLM stage with monotonic wall/CPU/RSS counters."""
        started = datetime.now(UTC).isoformat()
        w0 = time.perf_counter_ns()
        c0 = _current_total_cpu_ms()
        try:
            yield
        finally:
            wall_ms = (time.perf_counter_ns() - w0) / 1_000_000.0
            cpu_ms = max(0.0, _current_total_cpu_ms() - c0)
            self.record_span(
                stage=stage,
                started_utc=started,
                wall_ms=wall_ms,
                cpu_ms=cpu_ms,
                peak_rss_mb=current_peak_rss_mb(),
                detail=detail,
            )

    def summarize(self, *, budget_exhausted: bool = False) -> RunTraceSummary:
        """Produce the immutable RunTraceSummary across all recorded spans."""
        total_wall = round((time.perf_counter_ns() - self._t0_wall) / 1_000_000.0, 3)
        total_cpu = round(max(0.0, _current_total_cpu_ms() - self._t0_cpu_ms), 3)
        peak = current_peak_rss_mb()
        llm_calls = 0
        in_tok = 0
        cached_tok = 0
        out_tok = 0
        reason_tok = 0
        for s in self._spans:
            if s.peak_rss_mb is not None and s.peak_rss_mb > peak:
                peak = s.peak_rss_mb
            if s.token_usage is not None:
                llm_calls += 1
                in_tok += s.token_usage.input_tokens
                cached_tok += s.token_usage.cached_input_tokens
                out_tok += s.token_usage.output_tokens
                reason_tok += s.token_usage.reasoning_tokens
        return RunTraceSummary(
            run_name=self._run_name,
            host=self._host,
            image_digest=self._image_digest,
            total_wall_ms=total_wall,
            total_cpu_ms=total_cpu,
            peak_rss_mb=round(peak, 3),
            llm_calls=llm_calls,
            total_input_tokens=in_tok,
            total_cached_input_tokens=cached_tok,
            total_output_tokens=out_tok,
            total_reasoning_tokens=reason_tok,
            budget_seconds=self._budget_seconds,
            budget_exhausted=budget_exhausted,
            spans=tuple(self._spans),
        )


def merge_run_trace_summaries(
    existing: RunTraceSummary | None,
    current: RunTraceSummary,
) -> RunTraceSummary:
    """Idempotently merge multi-pass TraceSpans under one consistent action-span scope.

    Always normalizes `total_wall_ms`, `total_cpu_ms`, `peak_rss_mb`, `llm_calls`, and token
    totals from the deduplicated action spans starting from Pass 1 onward (never mixing
    full-process pass overhead on Pass 1 with action-span sums on Pass 2+ no-op resumes).
    A span without CPU or RSS makes that total unknown, so a resume never erases an unknown.
    """
    prior_spans = existing.spans if existing is not None else ()
    merged: list[TraceSpan] = []
    seen_keys: set[tuple[object, ...]] = set()
    for sp in (*prior_spans, *current.spans):
        key: tuple[object, ...] = (
            ("action_id", sp.action_id)
            if sp.action_id is not None
            else ("span", sp.stage, sp.started_utc, sp.wall_ms, sp.detail)
        )
        if key in seen_keys:
            continue
        seen_keys.add(key)
        merged.append(sp)

    total_wall = round(sum(s.wall_ms for s in merged), 3)
    total_cpu = known_sum(tuple(s.cpu_ms for s in merged))
    peak = known_peak(tuple(s.peak_rss_mb for s in merged))
    llm_calls = sum(1 for s in merged if s.llm_invoked)
    in_tok = sum(s.token_usage.input_tokens for s in merged if s.token_usage is not None)
    cached_tok = sum(
        s.token_usage.cached_input_tokens for s in merged if s.token_usage is not None
    )
    out_tok = sum(s.token_usage.output_tokens for s in merged if s.token_usage is not None)
    reason_tok = sum(s.token_usage.reasoning_tokens for s in merged if s.token_usage is not None)
    return RunTraceSummary(
        run_name=current.run_name,
        host=current.host,
        image_digest=current.image_digest or (existing.image_digest if existing else None),
        total_wall_ms=total_wall,
        total_cpu_ms=total_cpu,
        peak_rss_mb=peak,
        llm_calls=llm_calls,
        total_input_tokens=in_tok,
        total_cached_input_tokens=cached_tok,
        total_output_tokens=out_tok,
        total_reasoning_tokens=reason_tok,
        budget_seconds=(
            current.budget_seconds
            if current.budget_seconds is not None
            else (existing.budget_seconds if existing is not None else None)
        ),
        budget_exhausted=(
            (existing.budget_exhausted if existing is not None else False)
            or current.budget_exhausted
        ),
        spans=tuple(merged),
    )
