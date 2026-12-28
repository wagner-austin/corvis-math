"""Strict Pydantic v2 models for kernel-checked LRAT replay and predeclared size sweeps."""

from __future__ import annotations

import errno
import json
import re
from collections.abc import Mapping
from pathlib import Path
from types import MappingProxyType
from typing import Literal

from pydantic import BaseModel, Field, ValidationError, model_validator

from erdos_verifier.lean_audit import ALLOWED_AXIOMS
from erdos_verifier.lean_frontend_models import FrontendResult
from erdos_verifier.lock import compute_sha256
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.brain.state import DualKernelReceipt
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.solvers.contracts import ClaimScope
from math_engine.solvers.registration import ReceiptReplayOutcome
from math_engine.solvers.sat_lrat_parse import (
    SECOND_KERNEL_LRAT_DIR,
    LratReceiptProofStrategy,
)

_HEX64 = r"^[0-9a-f]{64}$"
_RESOURCE_LIMIT_MARKERS: tuple[str, ...] = (
    "out of memory",
    "std::bad_alloc",
    "cannot allocate memory",
    "memoryerror",
    "no space left on device",
    "disk quota exceeded",
)
_RESOURCE_LIMIT_ERRNOS: frozenset[int] = frozenset(
    {errno.ENOSPC, errno.EDQUOT, errno.ENOMEM}
)
_LEAN_RESOURCE_ERROR_LINE_RE = re.compile(
    r"^[^\n]+\.lean:\d+:\d+: error(?:\([^)]*\))?: "
    r".*(?:maximum recursion depth has been reached|maximum number of heartbeats)",
    re.MULTILINE,
)
_LEAN_RESOURCE_MESSAGE_RE = re.compile(
    r"maximum recursion depth has been reached|maximum number of heartbeats"
)


def _parse_frontend_stdout(stdout: str) -> FrontendResult | None:
    stripped = stdout.strip()
    if not stripped.startswith("{"):
        return None
    try:
        return FrontendResult.model_validate_json(stripped)
    except ValidationError:
        return None

SAT_SCOPE_BY_RECEIPT_KIND: Mapping[str, ClaimScope] = MappingProxyType(
    {
        "sat_witness": ClaimScope.FINITE_WITNESS,
        "unsat_drat": ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
        "unsat_lrat": ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
    }
)


class SatLratKernelConfig(BaseModel):
    """Configuration for kernel-checked LRAT replay inside `sat_drat_symmetry`.

    All optional paths/overrides are untrusted inputs verified fail-closed by the consumer
    replay against the canonical DIMACS CNF derived from `SatProblemSpec`. `lean_proof_source`
    accepts an untrusted user-supplied Lean proof module that is audited under `untrusted=True`
    and verified through `verify_shared_lean_proof` identically to generated LRAT proofs.
    """

    model_config = STRICT_CONFIG

    expected_cnf_sha256: str | None = Field(default=None, pattern=_HEX64)
    drat_proof_path: str | None = Field(default=None, min_length=1)
    lrat_proof_path: str | None = Field(default=None, min_length=1)
    lrat_proof_text: str | None = Field(default=None, min_length=1)
    lean_proof_source: str | None = Field(default=None, min_length=1)
    lean_base_dir: str = Field(default="/opt/erdos-lean", min_length=1)

    @model_validator(mode="after")
    def _validate_proof_sources(self) -> SatLratKernelConfig:
        supplied = sum(
            item is not None
            for item in (self.drat_proof_path, self.lrat_proof_path, self.lrat_proof_text)
        )
        if supplied > 1:
            raise ValueError(
                "At most one of drat_proof_path, lrat_proof_path, or lrat_proof_text may be set"
            )
        for field_name, val in (
            ("drat_proof_path", self.drat_proof_path),
            ("lrat_proof_path", self.lrat_proof_path),
            ("lrat_proof_text", self.lrat_proof_text),
            ("lean_proof_source", self.lean_proof_source),
        ):
            if val is not None and not val.strip():
                raise ValueError(f"{field_name} must not be blank")
        return self


class SatLratKernelReceipt(BaseModel):
    """Sealed receipt recording kernel-checked LRAT replay sizes, timings, RSS, and dual kernel."""

    model_config = STRICT_CONFIG

    run_id: str = Field(min_length=1)
    head_sha: str = Field(pattern=r"^[0-9a-f]{40}$")
    problem_key: str = Field(min_length=1)
    cnf_sha256: str = Field(pattern=_HEX64)
    drat_sha256: str | None = Field(default=None, pattern=_HEX64)
    drat_bytes: int | None = Field(default=None, ge=0)
    drat_trim_stdout_sha256: str | None = Field(default=None, pattern=_HEX64)
    lrat_sha256: str = Field(pattern=_HEX64)
    lrat_bytes: int = Field(ge=0)
    lrat_lines: int = Field(ge=0)
    lrat_actions: int = Field(ge=0)
    proof_strategy: LratReceiptProofStrategy
    lean_statement_sha256: str = Field(pattern=_HEX64)
    lean_proof_sha256: str = Field(pattern=_HEX64)
    lean_report_sha256: str = Field(pattern=_HEX64)
    lean_elab_wall_ms: float = Field(ge=0.0)
    lean_elab_peak_rss_mb: float = Field(ge=0.0)
    leanchecker_wall_ms: float = Field(ge=0.0)
    lean4export_wall_ms: float = Field(ge=0.0)
    nanoda_wall_ms: float = Field(ge=0.0)
    nanoda_peak_rss_mb: float = Field(ge=0.0)
    axioms: tuple[str, ...]
    dual_kernel_certified: bool
    dual_kernel_receipt: DualKernelReceipt
    verified: bool
    detail: str = Field(min_length=1)

    @model_validator(mode="after")
    def _enforce_verified_invariants(self) -> SatLratKernelReceipt:
        drat_fields = (self.drat_sha256, self.drat_bytes, self.drat_trim_stdout_sha256)
        set_count = sum(val is not None for val in drat_fields)
        if set_count not in {0, 3}:
            raise ValueError(
                "drat_sha256, drat_bytes, and drat_trim_stdout_sha256 must be all set or all None"
            )
        if self.verified:
            if not self.dual_kernel_certified or not self.dual_kernel_receipt.dual_kernel_certified:
                raise ValueError("verified=True requires dual_kernel_certified=True")
            disallowed = [ax for ax in self.axioms if ax not in ALLOWED_AXIOMS]
            if disallowed:
                raise ValueError(f"verified=True forbids disallowed axioms: {disallowed}")
        return self


class LratSweepCaseSpec(BaseModel):
    """One retained DRAT certificate entry in a predeclared kernel-LRAT size sweep."""

    model_config = STRICT_CONFIG

    case_id: str = Field(min_length=1)
    problem_key: str = Field(min_length=1)
    cnf_path: str = Field(min_length=1)
    drat_path: str = Field(min_length=1)
    expected_cnf_sha256: str = Field(pattern=_HEX64)
    expected_drat_sha256: str = Field(pattern=_HEX64)
    drat_bytes: int = Field(ge=1)
    note: str = Field(min_length=1)
    same_problem_as: str | None = Field(default=None, min_length=1)


class LratSweepManifest(BaseModel):
    """Predeclared size-sweep manifest committed before executing the sweep."""

    model_config = STRICT_CONFIG

    sweep_id: str = Field(min_length=1)
    timeout_seconds: float = Field(gt=0.0)
    max_memory_mb: int = Field(ge=256)
    lean_base_dir: str = Field(default="/opt/erdos-lean", min_length=1)
    cases: tuple[LratSweepCaseSpec, ...] = Field(min_length=3)

    @model_validator(mode="after")
    def _validate_unique_ordered_cases(self) -> LratSweepManifest:
        by_id: dict[str, LratSweepCaseSpec] = {}
        for case in self.cases:
            if case.case_id in by_id:
                raise ValueError(f"Duplicate sweep case_id: {case.case_id!r}")
            by_id[case.case_id] = case
        for case in self.cases:
            if case.same_problem_as is not None:
                if case.same_problem_as == case.case_id:
                    raise ValueError(f"Sweep case {case.case_id!r} cannot set same_problem_as self")
                ref = by_id.get(case.same_problem_as)
                if ref is None:
                    raise ValueError(
                        f"Sweep case {case.case_id!r} references unknown same_problem_as "
                        f"{case.same_problem_as!r}"
                    )
                if (
                    ref.expected_cnf_sha256 != case.expected_cnf_sha256
                    or ref.problem_key != case.problem_key
                ):
                    raise ValueError(
                        f"Sweep case {case.case_id!r} same_problem_as {case.same_problem_as!r} "
                        "must share problem_key and expected_cnf_sha256"
                    )
        return self


class LratSweepCaseResult(BaseModel):
    """Measured outcome of one case in a kernel-LRAT sweep (retaining timeouts and failures)."""

    model_config = STRICT_CONFIG

    case_id: str = Field(min_length=1)
    problem_key: str = Field(min_length=1)
    same_problem_as: str | None = Field(default=None, min_length=1)
    cnf_sha256: str = Field(pattern=_HEX64)
    drat_sha256: str = Field(pattern=_HEX64)
    drat_bytes: int = Field(ge=1)
    lrat_bytes: int | None = Field(default=None, ge=0)
    lrat_lines: int | None = Field(default=None, ge=0)
    lrat_actions: int | None = Field(default=None, ge=0)
    proof_strategy: LratReceiptProofStrategy | None = None
    status: Literal["verified", "timeout", "resource_limit", "rejected", "error"]
    total_wall_ms: float = Field(ge=0.0)
    lean_elab_wall_ms: float | None = Field(default=None, ge=0.0)
    lean_elab_peak_rss_mb: float | None = Field(default=None, ge=0.0)
    leanchecker_wall_ms: float | None = Field(default=None, ge=0.0)
    lean4export_wall_ms: float | None = Field(default=None, ge=0.0)
    nanoda_wall_ms: float | None = Field(default=None, ge=0.0)
    nanoda_peak_rss_mb: float | None = Field(default=None, ge=0.0)
    max_observed_rss_mb: float | None = Field(default=None, ge=0.0)
    failed_tool: str | None = None
    failed_exit_code: int | None = None
    stderr_excerpt: str | None = None
    axioms: tuple[str, ...] = ()
    detail: str = Field(min_length=1)


class LratSweepReport(BaseModel):
    """Complete predeclared size-sweep report with largest checked certificate and timeouts."""

    model_config = STRICT_CONFIG

    sweep_id: str = Field(min_length=1)
    run_id: str | None = Field(default=None, min_length=1)
    head_sha: str = Field(pattern=r"^[0-9a-f]{40}$")
    image_digest: str | None = Field(default=None, pattern=r"^sha256:[0-9a-f]{64}$")
    manifest_sha256: str = Field(pattern=_HEX64)
    timeout_seconds: float = Field(gt=0.0)
    max_memory_mb: int = Field(ge=256)
    total_cases: int = Field(ge=3)
    verified_count: int = Field(ge=0)
    timeout_count: int = Field(ge=0)
    resource_limit_count: int = Field(default=0, ge=0)
    rejected_count: int = Field(ge=0)
    error_count: int = Field(ge=0)
    largest_verified_case_id: str | None = None
    largest_verified_drat_bytes: int | None = Field(default=None, ge=0)
    largest_verified_lrat_bytes: int | None = Field(default=None, ge=0)
    shared_problem_notes: tuple[str, ...] = ()
    cases: tuple[LratSweepCaseResult, ...] = Field(min_length=3)


def has_exact_marker_line(text: str, marker: str) -> bool:
    """Return True iff `text` contains a line whose stripped content equals `marker`."""
    return any(line.strip() == marker for line in text.splitlines())


def is_resource_limit_failure(
    exit_code: int,
    stderr: str,
    peak_rss_mb: float,
    max_memory_mb: int,
    *,
    output_capped: bool = False,
    stdout: str = "",
    tool: str | None = None,
) -> bool:
    """Return True iff concrete resource-limit evidence was observed (not a plain crash)."""
    if output_capped or peak_rss_mb > float(max_memory_mb):
        return True
    if exit_code in {-9, 137}:
        return True
    if tool == "lean" and exit_code != 0:
        if (
            _LEAN_RESOURCE_ERROR_LINE_RE.search(stdout) is not None
            or _LEAN_RESOURCE_ERROR_LINE_RE.search(stderr) is not None
        ):
            return True
        parsed = _parse_frontend_stdout(stdout)
        if parsed is not None and (
            parsed.status == "out_of_budget"
            or any(
                _LEAN_RESOURCE_MESSAGE_RE.search(msg) is not None
                for msg in (
                    *parsed.errors,
                    *(d.message for d in parsed.diagnostics if d.severity == "error"),
                )
            )
        ):
            return True
    low = stderr.lower()
    return any(marker in low for marker in _RESOURCE_LIMIT_MARKERS)


def classify_replay_os_error(
    err_no: int | None, msg: str, *, tool: str
) -> ReceiptReplayOutcome:
    """Classify an `OSError` raised during replay as `resource_limit` or `error`."""
    errno_text = str(err_no) if err_no is not None else "none"
    meta: dict[str, str] = {"failed_tool": tool, "errno": errno_text}
    if err_no in _RESOURCE_LIMIT_ERRNOS:
        meta["resource_exceeded"] = "true"
        return ReceiptReplayOutcome.resource_limit(
            f"Receipt semantic replay resource limit (errno={errno_text}): {msg}",
            failure_metadata=meta,
        )
    return ReceiptReplayOutcome.error(
        f"Receipt semantic replay I/O error (errno={errno_text}): {msg}",
        failure_metadata=meta,
    )


def classify_replay_memory_error(msg: str, *, tool: str) -> ReceiptReplayOutcome:
    """Classify a `MemoryError` raised during replay as `resource_limit` with ENOMEM."""
    detail = msg.strip() or "MemoryError"
    return ReceiptReplayOutcome.resource_limit(
        f"Receipt semantic replay memory limit (errno={errno.ENOMEM}): {detail}",
        failure_metadata={
            "failed_tool": tool,
            "errno": str(errno.ENOMEM),
            "resource_exceeded": "true",
        },
    )


def is_tool_crash_failure(exit_code: int) -> bool:
    """Return True iff a child exited on a non-SIGKILL signal (crash, not resource limit)."""
    return (exit_code < 0 or exit_code >= 129) and exit_code not in {-9, 137}


def format_stderr_excerpt(
    stderr: str, stdout: str = "", *, max_chars: int = 300
) -> str | None:
    """Return a compact single-line diagnostic excerpt bounded by max_chars, or None if empty."""
    if not stderr.strip():
        parsed = _parse_frontend_stdout(stdout)
        if parsed is not None:
            parts = [
                *parsed.errors,
                *(d.message for d in parsed.diagnostics if d.severity == "error"),
                *(f"{rule}:{token}" for rule, _kind, _line, token in parsed.findings),
            ]
            if parts:
                return " ".join("; ".join(parts).split())[:max_chars]
    raw = (stderr or stdout).strip()
    if not raw:
        return None
    return " ".join(raw.split())[:max_chars]


def _check_regular_digest(path: Path, expected_sha: str, label: str) -> tuple[bool, str]:
    if path.is_symlink() or not path.is_file():
        return False, f"Retained second-kernel file {label!r} missing or symlink"
    actual = compute_sha256(path)
    if actual != expected_sha:
        return (
            False,
            f"Retained second-kernel file {label!r} SHA-256 mismatch: "
            f"expected {expected_sha[:16]} got {actual[:16]}",
        )
    return True, "ok"


def verify_retained_second_kernel_files(
    work_dir: Path, report: SharedLeanVerificationReport
) -> tuple[bool, str]:
    """Verify retained `nanoda_config.json`, `_TargetExport.ndjson`, and `nanoda.stdout.txt`.

    Refuses any uncertified report, any `retained_artifact_dir != SECOND_KERNEL_LRAT_DIR`,
    any empty/None required digest field in `dual_kernel_receipt`, any symlink, or any
    on-disk SHA-256 mismatch.
    """
    dual = report.dual_kernel_receipt
    if (
        not report.passed
        or not report.lock_verified
        or not report.all_owned_expr_passed
        or not report.stock_replay_passed
        or dual is None
        or not dual.dual_kernel_certified
    ):
        return False, "Retained lrat_lean_verification_report.json is not dual-kernel certified"
    if dual.retained_artifact_dir != SECOND_KERNEL_LRAT_DIR:
        return (
            False,
            f"dual_kernel_receipt.retained_artifact_dir must be {SECOND_KERNEL_LRAT_DIR!r}, "
            f"got {dual.retained_artifact_dir!r}",
        )
    for field_name, val in (
        ("config_json_sha256", dual.config_json_sha256),
        ("export_ndjson_sha256", dual.export_ndjson_sha256),
        ("kernel_stdout_sha256", dual.kernel_stdout_sha256),
    ):
        if val is None or not val.strip():
            return False, f"dual_kernel_receipt missing required field {field_name!r}"

    assert dual.config_json_sha256 is not None
    assert dual.export_ndjson_sha256 is not None
    assert dual.kernel_stdout_sha256 is not None

    ret_dir = work_dir / SECOND_KERNEL_LRAT_DIR
    if ret_dir.is_symlink() or not ret_dir.is_dir():
        return (
            False,
            f"Retained second-kernel directory {SECOND_KERNEL_LRAT_DIR!r} missing or symlink",
        )
    cfg_path = ret_dir / "nanoda_config.json"
    ok_cfg, cfg_msg = _check_regular_digest(cfg_path, dual.config_json_sha256, "nanoda_config.json")
    if not ok_cfg:
        return False, cfg_msg

    try:
        cfg_obj = json.loads(cfg_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        return False, f"Retained nanoda_config.json invalid JSON: {exc}"
    exp_raw = cfg_obj.get("export_file_path") if isinstance(cfg_obj, dict) else None
    exp_name = Path(exp_raw).name if isinstance(exp_raw, str) and exp_raw.strip() else ""
    if not exp_name or exp_name in {".", ".."}:
        return False, f"Retained nanoda_config.json has invalid export_file_path {exp_raw!r}"

    ok_exp, exp_msg = _check_regular_digest(
        ret_dir / exp_name, dual.export_ndjson_sha256, exp_name
    )
    if not ok_exp:
        return False, exp_msg
    ok_out, out_msg = _check_regular_digest(
        ret_dir / "nanoda.stdout.txt", dual.kernel_stdout_sha256, "nanoda.stdout.txt"
    )
    if not ok_out:
        return False, out_msg
    return True, "ok"
