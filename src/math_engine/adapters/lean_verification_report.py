"""Typed results from the shared Lean and dual-kernel verification boundary."""

from __future__ import annotations

from pydantic import BaseModel, Field

from erdos_verifier.lean_frontend_models import (
    BudgetLimitKind,
    format_budget_limit_detail,
)
from erdos_verifier.models import AxiomCheckResult, LeanAuditFinding, StatementLock
from math_engine.brain.state import DualKernelReceipt
from math_engine.exec_core.contracts import STRICT_CONFIG


class SharedLeanVerificationReport(BaseModel):
    """Complete clean-room verification report including all-owned Expr audit and replay."""

    model_config = STRICT_CONFIG

    problem_id: str = Field(min_length=1)
    proof_module: str = Field(min_length=1)
    proof_declaration: str = Field(min_length=1)
    canonical_prop: str = Field(min_length=1)
    lock_verified: bool
    lock_error: str | None = None
    static_findings: tuple[LeanAuditFinding, ...]
    all_owned_expr_passed: bool
    stock_replay_passed: bool
    axiom_check: AxiomCheckResult | None = None
    dual_kernel_receipt: DualKernelReceipt | None = None
    forbidden_constants_checked: tuple[str, ...] = Field(default=(), exclude_if=lambda v: not v)
    failure_reason: str | None = None
    budget_limit_kind: BudgetLimitKind | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    budget_limit_seconds: float | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    budget_limit_heartbeats: int | None = Field(
        default=None, exclude_if=lambda v: v is None
    )
    passed: bool
    stdout: str
    stderr: str

    def failure_summary(self) -> str:
        """Render failure_reason plus the named budget limit when a budget ended the run."""
        base = self.failure_reason or "unknown"
        limit = format_budget_limit_detail(
            kind=self.budget_limit_kind,
            seconds=self.budget_limit_seconds,
            heartbeats=self.budget_limit_heartbeats,
        )
        return f"{base} ({limit})" if limit is not None else base


def failed_lean_report(
    *,
    lock: StatementLock,
    proof_module: str,
    proof_declaration: str,
    lock_verified: bool,
    failure_reason: str,
    budget_limit_kind: BudgetLimitKind | None = None,
    budget_limit_seconds: float | None = None,
    budget_limit_heartbeats: int | None = None,
    lock_error: str | None = None,
    static_findings: tuple[LeanAuditFinding, ...] = (),
    all_owned_expr_passed: bool = False,
    stock_replay_passed: bool = False,
    axiom_check: AxiomCheckResult | None = None,
    forbidden_constants_checked: tuple[str, ...] = (),
    stdout: str = "",
    stderr: str = "",
) -> SharedLeanVerificationReport:
    """Build the failure result used by every shared-verifier exit."""
    return SharedLeanVerificationReport(
        problem_id=lock.problem_id,
        proof_module=proof_module,
        proof_declaration=proof_declaration,
        canonical_prop=lock.canonical_prop,
        lock_verified=lock_verified,
        lock_error=lock_error,
        static_findings=static_findings,
        all_owned_expr_passed=all_owned_expr_passed,
        stock_replay_passed=stock_replay_passed,
        axiom_check=axiom_check,
        forbidden_constants_checked=forbidden_constants_checked,
        failure_reason=failure_reason,
        budget_limit_kind=budget_limit_kind,
        budget_limit_seconds=budget_limit_seconds,
        budget_limit_heartbeats=budget_limit_heartbeats,
        passed=False,
        stdout=stdout,
        stderr=stderr,
    )
