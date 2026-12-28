"""Defensive replay, timeout, and tamper-guard behavioral tests for Phase 4A solvers."""

from __future__ import annotations

import time
from pathlib import Path

import pytest

import math_engine.solvers.native_runner as native_runner_mod
from erdos_verifier.sat_verify import CommandResult
from math_engine.solvers import (
    MonotonicBudget,
    NativeSearchSpec,
    SolverInput,
    SolverOutcomeStatus,
)

HEAD_SHA = "e" * 40




def test_native_cpp_kernel_timeout_and_absent_residual_goal_step(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Cover deterministic C++ kernel timeout and repair step with no residual goal."""
    plugin = native_runner_mod.NativeCppSolverPlugin(cache_dir=tmp_path / "cpp_cache")
    fake_bin = tmp_path / "fake_comb_search"
    fake_bin.write_bytes(b"bin")

    def _cached_binary(
        *,
        source_sha256: str,
        image_digest: str | None,
        budget: MonotonicBudget,
        max_memory_mb: int,
    ) -> tuple[int, Path | None, str, bool, bytes]:
        return 0, fake_bin, "a" * 64, True, b""

    def _timeout_kernel(
        argv: list[str],
        *,
        timeout_seconds: float,
        max_memory_mb: int,
        cwd: Path | None = None,
        env: dict[str, str] | None = None,
    ) -> tuple[int, bytes, bytes]:
        return 124, b"", b"kernel timeout"

    monkeypatch.setattr(plugin, "_get_or_compile_binary", _cached_binary)
    monkeypatch.setattr(native_runner_mod, "run_process_group_bounded", _timeout_kernel)
    nat_res = plugin.solve(
        SolverInput(
            problem_key="native_kernel_timeout",
            run_id="r_nat_kernel_to",
            head_sha=HEAD_SHA,
            statement_summary="native kernel timeout check",
            work_dir=str(tmp_path / "nat_timeout_out"),
            payload_json=NativeSearchSpec(
                mode="monotone_ap_perm", arg1=3, arg2="3", max_nodes=10
            ).model_dump_json(),
            timeout_seconds=5.0,
            max_memory_mb=512,
        )
    )
    assert nat_res.outcome == SolverOutcomeStatus.TIMEOUT
    assert "Native C++20 kernel timed out" in nat_res.detail
    assert nat_res.trace is not None and nat_res.trace.budget_exhausted is True


def test_deadline_command_runner_names_wall_clock_seconds_on_timeout() -> None:
    """Exit 124 from make_deadline_command_runner always names wall_clock and seconds in stderr."""
    import sys

    from erdos_verifier.lean_frontend_models import parse_wall_clock_timeout_seconds
    from math_engine.solvers.contracts import make_deadline_command_runner

    pre_exp = make_deadline_command_runner(time.monotonic() - 1.0)(
        [sys.executable, "-c", "print('never')"]
    )
    assert pre_exp.exit_code == 124
    assert "wall_clock budget expired after 0.000s" in pre_exp.stderr
    assert parse_wall_clock_timeout_seconds(pre_exp.stderr) == 0.0

    mid_exp = make_deadline_command_runner(time.monotonic() + 0.15)(
        [
            sys.executable,
            "-c",
            "import sys, time; sys.stderr.write('hi'); sys.stderr.flush(); time.sleep(5)",
        ]
    )
    assert mid_exp.exit_code == 124
    assert "hi" in mid_exp.stderr
    parsed_s = parse_wall_clock_timeout_seconds(mid_exp.stderr)
    assert parsed_s is not None and 0.0 < parsed_s <= 0.25

    # Last-match rule: earlier child stderr spoofing another seconds figure is ignored.
    from erdos_verifier.process_tree import (
        append_wall_clock_timeout_bytes,
        format_wall_clock_timeout,
    )

    assert format_wall_clock_timeout(-2.0) == "wall_clock budget expired after 0.000s"
    assert append_wall_clock_timeout_bytes(b"", 2.0) == b"wall_clock budget expired after 2.000s"
    assert (
        parse_wall_clock_timeout_seconds(
            "wall_clock budget expired after 999.000s\nwall_clock budget expired after 1.250s"
        )
        == 1.25
    )
    assert parse_wall_clock_timeout_seconds("no match here") is None

    # LRAT measured runner emits canonical wall_clock seconds on both timeout branches,
    # and SharedLeanVerificationReport preserves budget_limit_seconds through it.
    from math_engine.adapters.lean_verifier import _extract_budget_limit
    from math_engine.solvers.sat_lrat_parse import run_command_measured

    lrat_pre = run_command_measured([sys.executable, "-c", "print(1)"], timeout_seconds=0.0)
    assert lrat_pre.exit_code == 124
    assert parse_wall_clock_timeout_seconds(lrat_pre.stderr) == 0.0

    lrat_mid = run_command_measured(
        [sys.executable, "-c", "import time; time.sleep(5)"], timeout_seconds=0.15
    )
    assert lrat_mid.exit_code == 124
    lrat_kind, lrat_secs, lrat_hb = _extract_budget_limit(
        CommandResult(lrat_mid.exit_code, lrat_mid.stdout, lrat_mid.stderr)
    )
    assert lrat_kind == "wall_clock" and lrat_hb is None
    assert lrat_secs is not None and 0.0 < lrat_secs <= 0.25
