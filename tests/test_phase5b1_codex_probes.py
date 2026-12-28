"""Permanent retention of Codex 8eac Phase 5B-1 adversarial probes and root-repair regressions."""

from __future__ import annotations

from pathlib import Path

import pytest

from math_engine.solvers import (
    ToolchainBenchmarkSample,
    ToolchainGateVerdict,
    ToolchainSampleStatus,
    evaluate_toolchain_gate,
)

OPT_LEAN = Path("/opt/erdos-lean")


@pytest.mark.parametrize(
    "case",
    [
        "failed_baseline",
        "duplicate_candidate",
        "duplicate_baseline",
        "duplicate_required",
        "missing_wall",
        "no_timed_targets",
        "incompatible_kind_hammer",
        "incompatible_kind_solve",
    ],
)
def test_codex_probe_toolchain_gate_rejects_invalid_comparison_evidence(case: str) -> None:
    """Retained Codex 8eac probe family (1): invalid/duplicate/missing evidence stays UNKNOWN."""
    baseline = ToolchainBenchmarkSample(
        target_id="synthetic",
        kind="calibration",
        status=ToolchainSampleStatus.PASS,
        dual_kernel_certified=True,
        wall_seconds=10.0,
    )
    candidate = baseline.model_copy(update={"wall_seconds": 1.0})
    baselines: tuple[ToolchainBenchmarkSample, ...] = (baseline,)
    candidates: tuple[ToolchainBenchmarkSample, ...] = (candidate,)
    required: tuple[str, ...] = ("synthetic",)
    if case == "failed_baseline":
        baselines = (
            baseline.model_copy(
                update={"status": ToolchainSampleStatus.FAIL, "dual_kernel_certified": False}
            ),
        )
    elif case == "duplicate_candidate":
        candidates = (
            candidate.model_copy(
                update={"status": ToolchainSampleStatus.FAIL, "dual_kernel_certified": False}
            ),
            candidate,
        )
    elif case == "duplicate_baseline":
        baselines = (baseline, baseline.model_copy(update={"wall_seconds": 20.0}))
    elif case == "duplicate_required":
        required = ("synthetic", "synthetic")
    elif case == "missing_wall":
        candidates = (candidate.model_copy(update={"wall_seconds": None}),)
    elif case == "incompatible_kind_hammer":
        candidates = (candidate.model_copy(update={"kind": "offline_hammer"}),)
    elif case == "incompatible_kind_solve":
        candidates = (candidate.model_copy(update={"kind": "certified_solve"}),)
    else:
        baselines = (baseline.model_copy(update={"kind": "offline_hammer"}),)
        candidates = (candidate.model_copy(update={"kind": "offline_hammer"}),)

    report = evaluate_toolchain_gate(
        baseline_toolchain="baseline",
        candidate_toolchain="candidate",
        baseline_samples=baselines,
        candidate_samples=candidates,
        required_targets=required,
    )
    assert report.promote_recommended is False
    assert report.verdict == ToolchainGateVerdict.UNKNOWN
