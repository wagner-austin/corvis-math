"""Mandatory 4-gate adversarial, offline Hammer, toolchain-gate, and CLI tests for Phase 5B-1."""

from __future__ import annotations

import os
from pathlib import Path

import pytest

from math_engine.solvers import (
    ToolchainBenchmarkSample,
    ToolchainGateVerdict,
    ToolchainSampleStatus,
    evaluate_toolchain_gate,
    write_text_atomic,
)

OPT_LEAN = Path("/opt/erdos-lean")
















def test_adversarial_b_and_c_toolchain_gate_and_atomic_sentinel(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Mandatory adversarial gates (b) zero/missing -> UNKNOWN & (c) atomic sentinel intact."""
    empty_ev = evaluate_toolchain_gate(
        baseline_toolchain="v4.33.1",
        candidate_toolchain="v4.36.0",
        required_targets=("wow3_gt11",),
        baseline_samples=(),
        candidate_samples=(),
    )
    assert empty_ev.verdict is ToolchainGateVerdict.UNKNOWN and not empty_ev.promote_recommended

    def _s(
        tid: str,
        status: ToolchainSampleStatus,
        wall: float | None,
        *,
        kind: str = "certified_solve",
        dk: bool = True,
    ) -> ToolchainBenchmarkSample:
        return ToolchainBenchmarkSample(
            target_id=tid, kind=kind, status=status, dual_kernel_certified=dk, wall_seconds=wall
        )

    assert (
        evaluate_toolchain_gate(
            baseline_toolchain="v4.33.1",
            candidate_toolchain="v4.36.0",
            required_targets=("t1", "t2"),
            baseline_samples=(_s("t1", ToolchainSampleStatus.PASS, 10.0),),
            candidate_samples=(_s("t1", ToolchainSampleStatus.PASS, 8.0),),
        ).verdict
        is ToolchainGateVerdict.UNKNOWN
    )
    assert (
        evaluate_toolchain_gate(
            baseline_toolchain="v4.33.1",
            candidate_toolchain="v4.36.0",
            required_targets=("t1",),
            baseline_samples=(_s("t1", ToolchainSampleStatus.PASS, 10.0),),
            candidate_samples=(_s("t1", ToolchainSampleStatus.UNKNOWN, None),),
        ).verdict
        is ToolchainGateVerdict.UNKNOWN
    )
    assert (
        evaluate_toolchain_gate(
            baseline_toolchain="v4.33.1",
            candidate_toolchain="v4.36.0",
            required_targets=("t1", "h1"),
            baseline_samples=(
                _s("t1", ToolchainSampleStatus.PASS, 10.0),
                _s("h1", ToolchainSampleStatus.PASS, 1.0, kind="offline_hammer"),
            ),
            candidate_samples=(
                _s("t1", ToolchainSampleStatus.PASS, 5.0),
                _s("h1", ToolchainSampleStatus.FAIL, 56.8, kind="offline_hammer", dk=False),
            ),
        ).verdict
        is ToolchainGateVerdict.KEEP_BASELINE
    )
    slower_ev = evaluate_toolchain_gate(
        baseline_toolchain="v4.33.1",
        candidate_toolchain="v4.36.0",
        required_targets=("wow3_gt8", "calibration_euclid"),
        baseline_samples=(
            _s("wow3_gt8", ToolchainSampleStatus.PASS, 16.456),
            _s("calibration_euclid", ToolchainSampleStatus.PASS, 7.645),
        ),
        candidate_samples=(
            _s("wow3_gt8", ToolchainSampleStatus.PASS, 41.669),
            _s("calibration_euclid", ToolchainSampleStatus.PASS, 30.074),
        ),
    )
    assert slower_ev.verdict is ToolchainGateVerdict.KEEP_BASELINE
    assert slower_ev.wall_gain_seconds is not None and slower_ev.wall_gain_seconds < 0.0
    assert (
        evaluate_toolchain_gate(
            baseline_toolchain="v4.33.1",
            candidate_toolchain="v4.36.0",
            required_targets=("t1",),
            baseline_samples=(_s("t1", ToolchainSampleStatus.PASS, None),),
            candidate_samples=(_s("t1", ToolchainSampleStatus.PASS, 5.0),),
        ).verdict
        is ToolchainGateVerdict.UNKNOWN
    )
    fast_ev = evaluate_toolchain_gate(
        baseline_toolchain="v4.33.1",
        candidate_toolchain="v4.36.0",
        required_targets=("t1", "h1"),
        baseline_samples=(
            _s("t1", ToolchainSampleStatus.PASS, 20.0),
            _s("h1", ToolchainSampleStatus.FAIL, 1.0, kind="offline_hammer", dk=False),
        ),
        candidate_samples=(
            _s("t1", ToolchainSampleStatus.PASS, 12.0),
            _s("h1", ToolchainSampleStatus.PASS, 1.0, kind="offline_hammer", dk=True),
        ),
    )
    assert fast_ev.verdict is ToolchainGateVerdict.PROMOTE_CANDIDATE and fast_ev.promote_recommended

    # Gate (c): failed atomic write leaves pre-existing sentinel byte-unchanged
    sentinel = tmp_path / "sentinel.json"
    orig_bytes = b'{"sentinel":"untouched-v1"}\n'
    sentinel.write_bytes(orig_bytes)
    def _bad_validator(_s: str) -> None:
        raise ValueError("bad payload")

    with pytest.raises(ValueError, match="bad payload"):
        write_text_atomic(sentinel, "{}", validator=_bad_validator)
    assert sentinel.read_bytes() == orig_bytes and list(tmp_path.glob(".*.tmp.*")) == []

    def _boom_replace(_s: Path | str, _d: Path | str) -> None:
        raise OSError("replace fail")

    monkeypatch.setattr(os, "replace", _boom_replace)
    with pytest.raises(OSError, match="replace fail"):
        write_text_atomic(sentinel, '{"new":1}\n')
    assert sentinel.read_bytes() == orig_bytes and list(tmp_path.glob(".*.tmp.*")) == []
