"""Atomic artifact writer and Lean toolchain staging-gate evaluator."""

from __future__ import annotations

import hashlib
import os
import secrets
from collections.abc import Callable
from enum import StrEnum
from pathlib import Path

from pydantic import BaseModel, Field

from math_engine.exec_core.contracts import STRICT_CONFIG


class ToolchainSampleStatus(StrEnum):
    """Per-target outcome status in a Lean toolchain staging comparison."""

    PASS = "PASS"
    FAIL = "FAIL"
    UNKNOWN = "UNKNOWN"


class ToolchainBenchmarkSample(BaseModel):
    """Measured replay result for one certified solve, calibration case, or offline hammer test."""

    model_config = STRICT_CONFIG

    target_id: str = Field(min_length=1)
    kind: str = Field(pattern=r"^(certified_solve|calibration|offline_hammer)$")
    status: ToolchainSampleStatus
    dual_kernel_certified: bool
    wall_seconds: float | None = Field(default=None, ge=0.0)
    detail: str = ""


class ToolchainGateVerdict(StrEnum):
    """Deterministic toolchain promotion gate verdict."""

    PROMOTE_CANDIDATE = "PROMOTE_CANDIDATE"
    KEEP_BASELINE = "KEEP_BASELINE"
    UNKNOWN = "UNKNOWN"


class ToolchainGateEvaluation(BaseModel):
    """Auditable head-to-head staging evaluation comparing candidate Lean 4.36+ vs baseline."""

    model_config = STRICT_CONFIG

    schema_version: int = Field(default=1, ge=1)
    baseline_toolchain: str = Field(min_length=1)
    candidate_toolchain: str = Field(min_length=1)
    required_targets: tuple[str, ...]
    baseline_passed: int = Field(ge=0)
    candidate_passed: int = Field(ge=0)
    baseline_total_wall_seconds: float | None = Field(default=None, ge=0.0)
    candidate_total_wall_seconds: float | None = Field(default=None, ge=0.0)
    wall_gain_seconds: float | None = None
    verdict: ToolchainGateVerdict
    promote_recommended: bool
    reasons: tuple[str, ...]
    report_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")


def write_text_atomic(
    target_path: Path,
    content: str,
    *,
    validator: Callable[[str], None] | None = None,
) -> Path:
    """Stage -> validate -> fsync -> atomic replace; leaves any existing file untouched on error."""
    if validator is not None:
        validator(content)
    target_path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = target_path.parent / f".{target_path.name}.tmp.{os.getpid()}.{secrets.token_hex(6)}"
    try:
        with tmp_path.open("w", encoding="utf-8") as fh:
            fh.write(content)
            fh.flush()
            os.fsync(fh.fileno())
        if validator is not None:
            validator(tmp_path.read_text(encoding="utf-8"))
        os.replace(tmp_path, target_path)
    except Exception:
        if tmp_path.exists():
            tmp_path.unlink()
        raise
    return target_path


def evaluate_toolchain_gate(
    *,
    baseline_toolchain: str,
    candidate_toolchain: str,
    required_targets: tuple[str, ...],
    baseline_samples: tuple[ToolchainBenchmarkSample, ...],
    candidate_samples: tuple[ToolchainBenchmarkSample, ...],
) -> ToolchainGateEvaluation:
    """Evaluate staged Lean toolchain promotion strictly from empirical replay evidence.

    Zero/missing/UNKNOWN evidence ALWAYS yields `UNKNOWN` (`promote_recommended=False`).
    Promotion requires 100% pass + `dual_kernel_certified=True` across all required targets
    AND strictly positive wall-clock gain (`baseline_total > candidate_total`).
    """
    reasons: list[str] = []
    if not required_targets or not baseline_samples or not candidate_samples:
        reasons.append("Zero or empty required/baseline/candidate evidence; refusing promotion")
        verdict = ToolchainGateVerdict.UNKNOWN
        base_pass = sum(1 for s in baseline_samples if s.status is ToolchainSampleStatus.PASS)
        cand_pass = sum(1 for s in candidate_samples if s.status is ToolchainSampleStatus.PASS)
        payload = {
            "baseline_toolchain": baseline_toolchain,
            "candidate_toolchain": candidate_toolchain,
            "required_targets": list(required_targets),
            "verdict": verdict.value,
            "reasons": reasons,
        }
        return ToolchainGateEvaluation(
            baseline_toolchain=baseline_toolchain,
            candidate_toolchain=candidate_toolchain,
            required_targets=required_targets,
            baseline_passed=base_pass,
            candidate_passed=cand_pass,
            baseline_total_wall_seconds=None,
            candidate_total_wall_seconds=None,
            wall_gain_seconds=None,
            verdict=verdict,
            promote_recommended=False,
            reasons=tuple(reasons),
            report_sha256=hashlib.sha256(str(payload).encode("utf-8")).hexdigest(),
        )

    missing_or_unknown = len(set(required_targets)) != len(required_targets)
    if missing_or_unknown:
        reasons.append("Duplicate target_id in required_targets; refusing ambiguous comparison")
    base_map: dict[str, ToolchainBenchmarkSample] = {}
    for s in baseline_samples:
        if s.target_id in base_map:
            missing_or_unknown = True
            reasons.append(f"Duplicate baseline sample for target {s.target_id!r}")
        base_map[s.target_id] = s
    cand_map: dict[str, ToolchainBenchmarkSample] = {}
    for s in candidate_samples:
        if s.target_id in cand_map:
            missing_or_unknown = True
            reasons.append(f"Duplicate candidate sample for target {s.target_id!r}")
        cand_map[s.target_id] = s

    candidate_failed = False
    base_passed = 0
    cand_passed = 0
    base_wall = 0.0
    cand_wall = 0.0
    wall_complete = True
    timed_targets = 0

    for tid in required_targets:
        bs = base_map.get(tid)
        cs = cand_map.get(tid)
        if bs is None or cs is None:
            missing_or_unknown = True
            reasons.append(f"Missing baseline or candidate sample for required target {tid!r}")
            continue
        if bs.status is ToolchainSampleStatus.UNKNOWN or cs.status is ToolchainSampleStatus.UNKNOWN:
            missing_or_unknown = True
            reasons.append(f"UNKNOWN status recorded for required target {tid!r}")
            continue
        if bs.kind != cs.kind:
            missing_or_unknown = True
            reasons.append(
                f"Incompatible sample kinds for required target {tid!r} "
                f"(baseline={bs.kind!r}, candidate={cs.kind!r})"
            )
            continue
        if bs.status is ToolchainSampleStatus.PASS and bs.dual_kernel_certified:
            base_passed += 1
        elif bs.kind != "offline_hammer":
            missing_or_unknown = True
            reasons.append(
                f"Baseline did not pass dual-kernel verification for required target {tid!r} "
                f"(status={bs.status.value}, dual_kernel={bs.dual_kernel_certified})"
            )
        if cs.status is ToolchainSampleStatus.PASS and cs.dual_kernel_certified:
            cand_passed += 1
        else:
            candidate_failed = True
            reasons.append(
                f"Candidate failed required target {tid!r} "
                f"(status={cs.status.value}, dual_kernel={cs.dual_kernel_certified})"
            )
        if bs.wall_seconds is None or cs.wall_seconds is None:
            wall_complete = False
            missing_or_unknown = True
            reasons.append(f"Missing wall_seconds timing for required target {tid!r}")
        elif bs.kind != "offline_hammer":
            base_wall += bs.wall_seconds
            cand_wall += cs.wall_seconds
            timed_targets += 1

    if timed_targets == 0:
        wall_complete = False
        missing_or_unknown = True
        reasons.append("No timed certified_solve/calibration targets available for speed gate")

    base_total = round(base_wall, 3) if wall_complete else None
    cand_total = round(cand_wall, 3) if wall_complete else None
    gain = round(base_wall - cand_wall, 3) if wall_complete else None

    if missing_or_unknown or gain is None:
        verdict = ToolchainGateVerdict.UNKNOWN
        promote = False
    elif candidate_failed:
        verdict = ToolchainGateVerdict.KEEP_BASELINE
        promote = False
    elif gain <= 0.0:
        reasons.append(
            f"Candidate has no measurable replay speedup over baseline "
            f"(baseline={base_total}s, candidate={cand_total}s, gain={gain}s)"
        )
        verdict = ToolchainGateVerdict.KEEP_BASELINE
        promote = False
    else:
        reasons.append(
            f"Candidate passed all {len(required_targets)} required targets with "
            f"{gain}s wall-clock gain ({base_total}s -> {cand_total}s)"
        )
        verdict = ToolchainGateVerdict.PROMOTE_CANDIDATE
        promote = True

    digest_input = (
        f"{baseline_toolchain}|{candidate_toolchain}|{required_targets}|"
        f"{verdict.value}|{base_total}|{cand_total}|{reasons}"
    )
    return ToolchainGateEvaluation(
        baseline_toolchain=baseline_toolchain,
        candidate_toolchain=candidate_toolchain,
        required_targets=required_targets,
        baseline_passed=base_passed,
        candidate_passed=cand_passed,
        baseline_total_wall_seconds=base_total,
        candidate_total_wall_seconds=cand_total,
        wall_gain_seconds=gain,
        verdict=verdict,
        promote_recommended=promote,
        reasons=tuple(reasons),
        report_sha256=hashlib.sha256(digest_input.encode("utf-8")).hexdigest(),
    )
