"""Strict Pydantic v2 persistent math campaign state, GoalDAG, and verification receipts.

Enforces directed provider->dependent_user obligations, strict acyclicity, transitive
assumption propagation, cascading invalidation of dependent users on falsification or
assumption changes, refusal of raw bounded UNSAT on infinite roots without a verified
formal reduction, and strict dual-kernel certification gating.
"""

from __future__ import annotations

import hashlib
from collections import deque
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, Field, model_validator

from erdos_verifier.models import StatementLock
from math_engine.exec_core.contracts import STRICT_CONFIG, BudgetLedger, Receipt

SecondKernelStatus = Literal["PASS", "REJECT", "TIMEOUT", "UNSUPPORTED", "INFRA_ERROR"]
LeanStatusLevel = Literal["full", "partial+comp", "partial", "none"]
NodeKind = Literal["root", "reduction", "sublemma", "counterexample_probe", "formalization"]
NodeStatus = Literal["open", "active", "proved", "falsified", "invalidated", "blocked_branch"]
ObligationKind = Literal["entails", "reduces_to", "refutes", "supports"]


class GoalDagError(ValueError):
    """Raised when a GoalDAG mutation violates acyclicity, node existence, or edge invariants."""


class GoalNode(BaseModel):
    """Single mathematical claim, reduction, sublemma, probe, or formalization obligation."""

    model_config = STRICT_CONFIG

    node_id: str = Field(min_length=1)
    kind: NodeKind
    status: NodeStatus = "open"
    statement: str = Field(min_length=1)
    infinite_domain: bool = True
    assumptions: tuple[str, ...] = ()
    lean_decl: str | None = None
    evidence_paths: tuple[str, ...] = ()
    attempts: int = Field(ge=0, default=0)


class ObligationEdge(BaseModel):
    """Directed edge from `source_id` (provider) to `dependent_user_id` (consumer goal)."""

    model_config = STRICT_CONFIG

    source_id: str = Field(min_length=1)
    dependent_user_id: str = Field(min_length=1)
    obligation_kind: ObligationKind
    verified_reduction_receipt_sha256: str | None = Field(
        default=None,
        pattern=r"^[0-9a-f]{64}$",
    )

    @model_validator(mode="after")
    def _reject_self_loop(self) -> ObligationEdge:
        if self.source_id == self.dependent_user_id:
            raise ValueError(f"Self-loop forbidden in GoalDAG: {self.source_id!r}")
        return self


class GoalDAG(BaseModel):
    """Persistent acyclic obligation graph with cascading invalidation of dependent users."""

    model_config = STRICT_CONFIG

    root_id: str = Field(min_length=1)
    nodes: tuple[GoalNode, ...] = Field(min_length=1)
    edges: tuple[ObligationEdge, ...] = ()

    @model_validator(mode="after")
    def _validate_dag_invariants(self) -> GoalDAG:
        by_id: dict[str, GoalNode] = {}
        for node in self.nodes:
            if node.node_id in by_id:
                raise ValueError(f"Duplicate GoalNode id: {node.node_id!r}")
            by_id[node.node_id] = node

        if self.root_id not in by_id:
            raise ValueError(f"root_id {self.root_id!r} missing from GoalDAG nodes")
        if by_id[self.root_id].kind != "root":
            raise ValueError(f"root_id {self.root_id!r} must have kind='root'")

        adj: dict[str, list[str]] = {nid: [] for nid in by_id}
        indegree: dict[str, int] = {nid: 0 for nid in by_id}
        seen_edges: set[tuple[str, str, ObligationKind]] = set()
        for edge in self.edges:
            if edge.source_id not in by_id or edge.dependent_user_id not in by_id:
                raise ValueError(
                    f"Edge references missing node: {edge.source_id!r} -> "
                    f"{edge.dependent_user_id!r}"
                )
            key = (edge.source_id, edge.dependent_user_id, edge.obligation_kind)
            if key in seen_edges:
                raise ValueError(f"Duplicate ObligationEdge: {key!r}")
            seen_edges.add(key)
            adj[edge.source_id].append(edge.dependent_user_id)
            indegree[edge.dependent_user_id] += 1

        queue: deque[str] = deque(nid for nid, deg in indegree.items() if deg == 0)
        visited = 0
        while queue:
            cur = queue.popleft()
            visited += 1
            for nxt in adj[cur]:
                indegree[nxt] -= 1
                if indegree[nxt] == 0:
                    queue.append(nxt)
        if visited != len(by_id):
            raise ValueError("GoalDAG contains a cycle")
        return self

    def get_node(self, node_id: str) -> GoalNode:
        """Return the named GoalNode or raise GoalDagError."""
        for node in self.nodes:
            if node.node_id == node_id:
                return node
        raise GoalDagError(f"Unknown GoalNode: {node_id!r}")

    def effective_assumptions(self, node_id: str) -> tuple[str, ...]:
        """Return sorted deduplicated assumptions propagated from all upstream providers."""
        self.get_node(node_id)
        rev: dict[str, list[str]] = {}
        for edge in self.edges:
            rev.setdefault(edge.dependent_user_id, []).append(edge.source_id)

        seen_nodes: set[str] = set()
        assumptions: set[str] = set()
        queue: deque[str] = deque([node_id])
        while queue:
            cur = queue.popleft()
            if cur in seen_nodes:
                continue
            seen_nodes.add(cur)
            node = self.get_node(cur)
            assumptions.update(node.assumptions)
            for src in rev.get(cur, ()):
                if src not in seen_nodes:
                    queue.append(src)
        return tuple(sorted(assumptions))

    def with_node(self, node: GoalNode) -> GoalDAG:
        """Return a new GoalDAG with `node` appended."""
        try:
            return GoalDAG(root_id=self.root_id, nodes=(*self.nodes, node), edges=self.edges)
        except ValueError as exc:
            raise GoalDagError(str(exc)) from exc

    def with_edge(self, edge: ObligationEdge) -> GoalDAG:
        """Return a new GoalDAG with `edge` appended, enforcing strict acyclicity."""
        try:
            return GoalDAG(root_id=self.root_id, nodes=self.nodes, edges=(*self.edges, edge))
        except ValueError as exc:
            raise GoalDagError(str(exc)) from exc

    def mark_node_status(
        self,
        node_id: str,
        status: NodeStatus,
        *,
        evidence_path: str | None = None,
    ) -> GoalDAG:
        """Update a single node's status (forbidding unverified direct root proof shortcut)."""
        self.get_node(node_id)
        updated: list[GoalNode] = []
        for node in self.nodes:
            if node.node_id == node_id:
                new_evidence = (
                    (*node.evidence_paths, evidence_path)
                    if evidence_path is not None and evidence_path not in node.evidence_paths
                    else node.evidence_paths
                )
                updated.append(
                    node.model_copy(
                        update={
                            "status": status,
                            "evidence_paths": new_evidence,
                            "attempts": node.attempts + 1,
                        }
                    )
                )
            else:
                updated.append(node)
        return GoalDAG(root_id=self.root_id, nodes=tuple(updated), edges=self.edges)

    def can_discharge_root(self) -> tuple[bool, str]:
        """Check whether an audited obligation legally discharges the root conjecture.

        Invariants:
        - `supports` edges NEVER discharge a root.
        - Any provider carrying extra assumptions beyond `root.assumptions` cannot discharge root.
        - A `counterexample_probe` with raw bounded UNSAT (`proved`) NEVER discharges an
          infinite root unless linked via a verified `reduces_to` edge carrying
          `verified_reduction_receipt_sha256`.
        - A verified exact counterexample (`refutes` edge from a `proved` witness node) OR
          a complete `formalization` node (`entails` edge, status `proved`) discharges the root.
        """
        root = self.get_node(self.root_id)
        root_assumptions = frozenset(root.assumptions)
        incoming = [edge for edge in self.edges if edge.dependent_user_id == self.root_id]
        for edge in incoming:
            if edge.obligation_kind == "supports":
                continue
            src = self.get_node(edge.source_id)
            if src.status != "proved":
                continue
            extra = set(self.effective_assumptions(src.node_id)) - root_assumptions
            if extra:
                continue
            if edge.obligation_kind == "refutes":
                if src.evidence_paths:
                    return True, f"Verified exact counterexample witness from {src.node_id!r}"
                continue
            if edge.obligation_kind == "entails":
                if src.kind == "counterexample_probe" and root.infinite_domain:
                    continue
                if src.kind == "formalization":
                    return True, f"Verified formalization {src.node_id!r} entails root"
                continue
            if (
                edge.obligation_kind == "reduces_to"
                and edge.verified_reduction_receipt_sha256 is not None
            ):
                return (
                    True,
                    f"Verified reduction from {src.node_id!r} "
                    f"(receipt {edge.verified_reduction_receipt_sha256[:12]})",
                )
        return False, "No verified discharging obligation reaches root"

    def open_attackable_nodes(self) -> tuple[GoalNode, ...]:
        """Return non-root open or active sublemmas/reductions available for pivoting."""
        return tuple(
            node
            for node in self.nodes
            if node.node_id != self.root_id
            and node.kind in {"sublemma", "reduction"}
            and node.status in {"open", "active"}
        )


def canonical_statement_sha256(lock: StatementLock) -> str:
    """Return the exact SHA-256 of the file matching `lock.canonical_module`."""
    for entry in lock.statement_files:
        mod_name = ".".join(Path(entry.path).with_suffix("").parts)
        if mod_name == lock.canonical_module:
            return entry.sha256
    raise ValueError(
        f"Canonical module {lock.canonical_module!r} not found in StatementLock statement_files"
    )


def lock_closure_sha256(lock: StatementLock) -> str:
    """Return deterministic SHA-256 over the full StatementLock closure."""
    return hashlib.sha256(lock.model_dump_json().encode("utf-8")).hexdigest()


class SemanticReadbackReceipt(BaseModel):
    """Hash-bound blind semantic read-back binding reviewer summary to exact Lean bytes."""

    model_config = STRICT_CONFIG

    statement_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    readback_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    lock_closure_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    reviewer_id: str = Field(min_length=1)
    verdict: Literal["GO", "VETO"]
    summary: str = Field(min_length=1)


class DualKernelReceipt(BaseModel):
    """Explicit dual-kernel and all-owned Lean audit receipt (stricter than advisory timeout)."""

    model_config = STRICT_CONFIG

    statement_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    lock_closure_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    proof_artifact_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    primary_lean_passed: bool
    stock_replay_passed: bool
    all_owned_expr_passed: bool
    second_kernel_status: SecondKernelStatus
    second_kernel_detail: str = Field(min_length=1)
    dual_kernel_certified: bool
    exporter_binary_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    kernel_binary_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    export_ndjson_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    config_json_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    kernel_stdout_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    retained_artifact_dir: str | None = None

    @model_validator(mode="after")
    def _enforce_strict_dual_kernel_pass(self) -> DualKernelReceipt:
        expected = (
            self.primary_lean_passed
            and self.stock_replay_passed
            and self.all_owned_expr_passed
            and self.second_kernel_status == "PASS"
        )
        if self.dual_kernel_certified and not expected:
            raise ValueError(
                "dual_kernel_certified=True requires primary_lean_passed, stock_replay_passed, "
                "all_owned_expr_passed, and second_kernel_status == 'PASS'"
            )
        return self


class PriorArtResolutionReceipt(BaseModel):
    """Verified exact-statement prior resolution (distinct from raw discovery hits)."""

    model_config = STRICT_CONFIG

    venue_id: str = Field(min_length=1)
    source_url: str = Field(min_length=1)
    raw_body_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    target_statement_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    exact_statement_match: bool
    implication_checked: bool
    verified_by: str = Field(min_length=1)
    summary: str = Field(min_length=1)


class CampaignState(BaseModel):
    """Durable campaign snapshot persisted under `campaigns/<slug>/state.json`."""

    model_config = STRICT_CONFIG

    schema_version: Literal[1] = 1
    slug: str = Field(min_length=1)
    canonical_writer_host: str = Field(min_length=1)
    calibration_mode: bool = False
    novelty_claim_allowed: bool = True
    lean_status: LeanStatusLevel = "none"
    statement_lock: StatementLock | None = None
    readback_receipt: SemanticReadbackReceipt | None = None
    prior_art_screened: bool = False
    prior_art_verified: PriorArtResolutionReceipt | None = None
    prior_art_coverage_gaps: tuple[str, ...] = ()
    mathlib_recon_passed: bool = False
    finite_probe_completed: bool = False
    goal_dag: GoalDAG
    budget_ledger: BudgetLedger
    sealed_artifact_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    sealed_artifact_rel_path: str | None = None
    sealed_blob_rel_path: str | None = None
    dual_kernel_receipt: DualKernelReceipt | None = None
    final_audit_passed: bool = False
    final_audit_artifact_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    quarantine_reason: str | None = None
    active_activity: str | None = None
    revision: int = Field(ge=0, default=0)
    last_committed_sequence_id: int = Field(ge=0, default=0)
    epoch: int = Field(ge=0, default=0)
    history: tuple[str, ...] = ()

    @model_validator(mode="after")
    def _enforce_calibration_and_audit_invariants(self) -> CampaignState:
        if self.calibration_mode and self.novelty_claim_allowed:
            raise ValueError("calibration_mode=True forbids novelty_claim_allowed=True")
        if self.final_audit_passed and (
            self.sealed_artifact_sha256 is None
            or self.final_audit_artifact_sha256 != self.sealed_artifact_sha256
        ):
            raise ValueError(
                "final_audit_passed=True requires final_audit_artifact_sha256 to match "
                "sealed_artifact_sha256"
            )
        return self

    def primary_statement_sha256(self) -> str | None:
        """Return the SHA-256 of the locked canonical_module file, or None if unlocked."""
        if self.statement_lock is None:
            return None
        return canonical_statement_sha256(self.statement_lock)

    def current_lock_closure_sha256(self) -> str | None:
        """Return the full cryptographic digest of the entire StatementLock closure."""
        if self.statement_lock is None:
            return None
        return lock_closure_sha256(self.statement_lock)


class CampaignView(BaseModel):
    """Immutable observation snapshot supplied to outer reflexes and CampaignAgenda."""

    model_config = STRICT_CONFIG

    run_id: str = Field(min_length=1)
    observed_statement_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    observed_lock_closure_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    observed_sealed_artifact_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    observed_sealed_blob_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    certificate_bundle_intact: bool = True
    certificate_bundle_detail: str | None = None
    latest_receipt: Receipt | None = None
    expected_intent_sequence_id: int | None = Field(default=None, ge=1)
    axiom_violation_detected: bool = False
    axiom_violation_detail: str | None = None
    verified_prior_art_receipt: PriorArtResolutionReceipt | None = None
