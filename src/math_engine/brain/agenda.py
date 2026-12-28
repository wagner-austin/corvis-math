"""Layered CampaignAgenda and pluggable Activity catalog for persistent math campaigns."""

from __future__ import annotations

from dataclasses import dataclass
from enum import StrEnum

from pydantic import BaseModel, Field

from math_engine.brain.reflexes import evaluate_global_reflexes
from math_engine.brain.state import CampaignState, CampaignView
from math_engine.exec_core.contracts import STRICT_CONFIG, Mode, StepStop, StopCode


class ActivityName(StrEnum):
    """Pluggable top-level campaign activities arbitrated by CampaignAgenda."""

    INTAKE_NOVELTY = "INTAKE_NOVELTY"
    COUNTEREXAMPLE_SEARCH = "COUNTEREXAMPLE_SEARCH"
    PROOF_CAMPAIGN = "PROOF_CAMPAIGN"
    LEAN_FORMALIZE = "LEAN_FORMALIZE"
    ADVERSARIAL_AUDIT = "ADVERSARIAL_AUDIT"


class ReleaseReason(StrEnum):
    """Closed vocabulary of activity release reasons returned to CampaignAgenda."""

    STAGE_COMPLETE = "STAGE_COMPLETE"
    BRANCH_EXHAUSTED = "BRANCH_EXHAUSTED"
    EXACT_COUNTEREXAMPLE_FOUND = "EXACT_COUNTEREXAMPLE_FOUND"
    READY_FOR_FORMALIZATION = "READY_FOR_FORMALIZATION"
    READY_FOR_FINAL_AUDIT = "READY_FOR_FINAL_AUDIT"
    AUDIT_REJECTED_NEEDS_REVISION = "AUDIT_REJECTED_NEEDS_REVISION"
    AWAITING_PROPOSAL = "AWAITING_PROPOSAL"


class ActivityRelease(BaseModel):
    """Typed release emitted when an activity finishes, pivots, or requests a proposal."""

    model_config = STRICT_CONFIG

    from_activity: ActivityName
    reason: ReleaseReason
    detail: str = Field(min_length=1)
    target_node_id: str | None = None


@dataclass(frozen=True)
class ActivitySpec:
    """Declarative specification of a pluggable campaign activity and its substates."""

    name: ActivityName
    substates: tuple[str, ...]
    description: str


def default_activity_catalog() -> tuple[ActivitySpec, ...]:
    """Return the canonical ordered registry of pluggable math campaign activities."""
    return (
        ActivitySpec(
            name=ActivityName.INTAKE_NOVELTY,
            substates=(
                "FETCH_SOURCE",
                "SCREEN_PRIOR_ART",
                "RECON_MATHLIB",
                "LOCK_STATEMENT_AND_READBACK",
                "READY",
            ),
            description="Multi-venue prior-art sweep, Mathlib recon, statement lock, and readback.",
        ),
        ActivitySpec(
            name=ActivityName.COUNTEREXAMPLE_SEARCH,
            substates=(
                "DESIGN_ENCODING",
                "RUN_UNTRUSTED_PRODUCER",
                "VERIFY_AND_PRESERVE_WITNESS",
                "DONE",
            ),
            description="Bounded SAT/SMT/FLINT falsification with witness preservation.",
        ),
        ActivitySpec(
            name=ActivityName.PROOF_CAMPAIGN,
            substates=(
                "MAP_BARRIER",
                "PROPOSE_SUBLEMMA",
                "STRESS_TEST",
                "PROVE_SUBLEMMA",
                "COMPOSE_ROOT",
                "DONE",
            ),
            description="Persistent multi-branch GoalDAG decomposition and lemma proving.",
        ),
        ActivitySpec(
            name=ActivityName.LEAN_FORMALIZE,
            substates=(
                "SCAFFOLD_MODULE",
                "BUILD_MODULE",
                "RUN_PROOF_AUDIT",
                "KERNEL_REPLAY",
                "SEALED",
            ),
            description="Clean-room Lean 4.33.1 formalization, ProofAudit, and kernel replay.",
        ),
        ActivitySpec(
            name=ActivityName.ADVERSARIAL_AUDIT,
            substates=(
                "PACKAGE_SEALED_BUNDLE",
                "REQUEST_CODEX_REVIEW",
                "RESOLVE_FINDINGS",
                "CERTIFIED",
            ),
            description="Post-finalization independent Codex audit on the exact sealed artifact.",
        ),
    )


@dataclass(frozen=True)
class AgendaDecision:
    """Next ownership or terminal/suspension decision produced by CampaignAgenda."""

    mode: Mode
    activity: ActivityName | None
    substate: str | None
    active_node_id: str | None
    stop: StepStop | None
    release: ActivityRelease | None


class CampaignAgenda:
    """Deterministic strategic arbitrator enforcing zero-trust ordering and anti-early-quit.

    Ordering invariants:
    1. Global integrity reflexes run FIRST even when unowned or in intake.
    2. Budget exhaustion suspends cleanly as PAUSED_BUDGET (cumulative ledger preserved).
    3. Intake -> CounterexampleSearch -> ProofCampaign -> LeanFormalize -> AdversarialAudit.
       LeanFormalize ALWAYS precedes final AdversarialAudit so Codex inspects the exact
       immutable sealed artifact, never an editable pre-formalization draft.
    4. Exhausted proposed branches suspend as PAUSED_AWAITING_PROPOSAL; never silently quit.
    """

    def __init__(self, activities: tuple[ActivitySpec, ...] | None = None) -> None:
        self._activities = activities if activities is not None else default_activity_catalog()

    @property
    def activities(self) -> tuple[ActivitySpec, ...]:
        return self._activities

    def decide(self, state: CampaignState, view: CampaignView) -> AgendaDecision:
        """Select the next Activity/substate or emit a terminal/quarantine/suspension stop."""
        if state.quarantine_reason is not None:
            return AgendaDecision(
                mode=Mode.QUARANTINED,
                activity=None,
                substate=None,
                active_node_id=None,
                stop=StepStop(code=StopCode.HASH_MISMATCH, detail=state.quarantine_reason),
                release=None,
            )

        # 1. Outer-precedence global reflexes run unconditionally first.
        reflex = evaluate_global_reflexes(state, view)
        if reflex.triggered:
            assert reflex.stop is not None and reflex.target_mode is not None
            return AgendaDecision(
                mode=reflex.target_mode,
                activity=None,
                substate=None,
                active_node_id=None,
                stop=reflex.stop,
                release=None,
            )

        # 2. Cumulative budget check (resumable suspension, never terminal quit).
        budget_reason = state.budget_ledger.exceeded_reason()
        if budget_reason is not None:
            return AgendaDecision(
                mode=Mode.PAUSED,
                activity=None,
                substate=None,
                active_node_id=None,
                stop=StepStop(
                    code=StopCode.PAUSED_BUDGET,
                    detail=f"Cumulative campaign budget reached: {budget_reason}",
                ),
                release=None,
            )

        # 3. Intake, prior-art sweep, Mathlib recon, statement lock, and hash-bound readback.
        intake_substate = self._intake_substate(state)
        if intake_substate is not None:
            return AgendaDecision(
                mode=Mode.ACTIVE,
                activity=ActivityName.INTAKE_NOVELTY,
                substate=intake_substate,
                active_node_id=state.goal_dag.root_id,
                stop=None,
                release=None,
            )

        # 4. Check if root is already legally discharged by formalization or exact counterexample.
        discharged, discharge_reason = state.goal_dag.can_discharge_root()

        # 5. Bounded exact/SAT counterexample search precedes deep proof campaign (unless root
        #    is already discharged, e.g., calibration known theorem).
        if not discharged and not state.finite_probe_completed:
            return AgendaDecision(
                mode=Mode.ACTIVE,
                activity=ActivityName.COUNTEREXAMPLE_SEARCH,
                substate="RUN_UNTRUSTED_PRODUCER",
                active_node_id=state.goal_dag.root_id,
                stop=None,
                release=None,
            )

        # 6. Persistent multi-branch proof campaign while root is not yet discharged.
        if not discharged:
            open_nodes = state.goal_dag.open_attackable_nodes()
            if not open_nodes:
                return AgendaDecision(
                    mode=Mode.PAUSED,
                    activity=ActivityName.PROOF_CAMPAIGN,
                    substate="PROPOSE_SUBLEMMA",
                    active_node_id=state.goal_dag.root_id,
                    stop=StepStop(
                        code=StopCode.PAUSED_AWAITING_PROPOSAL,
                        detail=(
                            "All currently proposed GoalDAG branches are exhausted or "
                            "invalidated; awaiting new proposer sublemma/reduction branch"
                        ),
                    ),
                    release=ActivityRelease(
                        from_activity=ActivityName.PROOF_CAMPAIGN,
                        reason=ReleaseReason.AWAITING_PROPOSAL,
                        detail="No open sublemma/reduction nodes remain; requesting new branch",
                        target_node_id=state.goal_dag.root_id,
                    ),
                )
            chosen = open_nodes[0]
            substate = "PROVE_SUBLEMMA" if chosen.status == "active" else "STRESS_TEST"
            return AgendaDecision(
                mode=Mode.ACTIVE,
                activity=ActivityName.PROOF_CAMPAIGN,
                substate=substate,
                active_node_id=chosen.node_id,
                stop=None,
                release=None,
            )

        # 7. Final formalization & artifact sealing ALWAYS precede final AdversarialAudit.
        if state.sealed_artifact_sha256 is None:
            return AgendaDecision(
                mode=Mode.ACTIVE,
                activity=ActivityName.LEAN_FORMALIZE,
                substate="BUILD_MODULE",
                active_node_id=state.goal_dag.root_id,
                stop=None,
                release=ActivityRelease(
                    from_activity=ActivityName.PROOF_CAMPAIGN,
                    reason=ReleaseReason.READY_FOR_FORMALIZATION,
                    detail=discharge_reason,
                    target_node_id=state.goal_dag.root_id,
                ),
            )

        # 7b. Fail-closed DualKernelReceipt validation (final_audit_passed can NEVER override a
        #     rejected/failed/drifted kernel receipt or timeout).
        kernel_gate = self._check_kernel_gate(state)
        if kernel_gate is not None:
            return kernel_gate

        # 8. Post-finalization independent Codex AdversarialAudit on exact sealed artifact.
        if not state.final_audit_passed:
            return AgendaDecision(
                mode=Mode.ACTIVE,
                activity=ActivityName.ADVERSARIAL_AUDIT,
                substate="REQUEST_CODEX_REVIEW",
                active_node_id=state.goal_dag.root_id,
                stop=None,
                release=ActivityRelease(
                    from_activity=ActivityName.LEAN_FORMALIZE,
                    reason=ReleaseReason.READY_FOR_FINAL_AUDIT,
                    detail=(
                        f"Artifact {state.sealed_artifact_sha256[:12]} sealed; "
                        "awaiting post-finalization independent Codex audit"
                    ),
                    target_node_id=state.goal_dag.root_id,
                ),
            )

        # 9. Terminal GOAL_VERIFIED only after sealed artifact + final independent audit pass!
        return AgendaDecision(
            mode=Mode.COMPLETE,
            activity=None,
            substate="CERTIFIED",
            active_node_id=state.goal_dag.root_id,
            stop=StepStop(
                code=StopCode.GOAL_VERIFIED,
                detail=(
                    f"{discharge_reason}; sealed artifact {state.sealed_artifact_sha256[:12]} "
                    "passed final independent audit"
                ),
                trigger_target=state.goal_dag.root_id,
            ),
            release=None,
        )

    @staticmethod
    def _check_kernel_gate(state: CampaignState) -> AgendaDecision | None:
        receipt = state.dual_kernel_receipt
        if receipt is None:
            return None
        locked_sha = state.primary_statement_sha256()
        closure_sha = state.current_lock_closure_sha256()
        if (
            (locked_sha is not None and receipt.statement_sha256 != locked_sha)
            or (
                receipt.lock_closure_sha256 is not None
                and closure_sha is not None
                and receipt.lock_closure_sha256 != closure_sha
            )
            or receipt.proof_artifact_sha256 != state.sealed_artifact_sha256
        ):
            return AgendaDecision(
                mode=Mode.QUARANTINED,
                activity=None,
                substate=None,
                active_node_id=state.goal_dag.root_id,
                stop=StepStop(
                    code=StopCode.HASH_MISMATCH,
                    detail=(
                        "DualKernelReceipt digest does not match locked statement or sealed "
                        "artifact"
                    ),
                    trigger_target=state.goal_dag.root_id,
                ),
                release=None,
            )
        if (
            not receipt.primary_lean_passed
            or not receipt.stock_replay_passed
            or not receipt.all_owned_expr_passed
            or receipt.second_kernel_status == "REJECT"
        ):
            return AgendaDecision(
                mode=Mode.QUARANTINED,
                activity=None,
                substate=None,
                active_node_id=state.goal_dag.root_id,
                stop=StepStop(
                    code=StopCode.AXIOM_VIOLATION,
                    detail=(
                        f"Kernel verification failed/rejected: second_kernel="
                        f"{receipt.second_kernel_status} ({receipt.second_kernel_detail})"
                    ),
                    trigger_target=state.goal_dag.root_id,
                ),
                release=None,
            )
        if receipt.second_kernel_status in {"TIMEOUT", "UNSUPPORTED", "INFRA_ERROR"} or (
            not receipt.dual_kernel_certified
        ):
            return AgendaDecision(
                mode=Mode.PAUSED,
                activity=ActivityName.LEAN_FORMALIZE,
                substate="KERNEL_REPLAY",
                active_node_id=state.goal_dag.root_id,
                stop=StepStop(
                    code=StopCode.PAUSED_INFRA_UNAVAILABLE,
                    detail=(
                        f"Second kernel non-pass status {receipt.second_kernel_status}: "
                        f"{receipt.second_kernel_detail}"
                    ),
                    trigger_target=state.goal_dag.root_id,
                ),
                release=None,
            )
        return None

    @staticmethod
    def _intake_substate(state: CampaignState) -> str | None:
        if not state.prior_art_screened:
            return "SCREEN_PRIOR_ART"
        if not state.mathlib_recon_passed:
            return "RECON_MATHLIB"
        locked_sha = state.primary_statement_sha256()
        if locked_sha is None:
            return "LOCK_STATEMENT_AND_READBACK"
        closure_sha = state.current_lock_closure_sha256()
        readback = state.readback_receipt
        if (
            readback is None
            or readback.verdict != "GO"
            or readback.statement_sha256 != locked_sha
            or readback.readback_sha256 != locked_sha
            or (
                readback.lock_closure_sha256 is not None
                and closure_sha is not None
                and readback.lock_closure_sha256 != closure_sha
            )
        ):
            return "LOCK_STATEMENT_AND_READBACK"
        return None
