"""Symmetry-breaking SAT+DRAT/LRAT falsifier backed by CaDiCaL, drat-trim, nauty, Lean, nanoda."""

from __future__ import annotations

import hashlib
import json
import shutil
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import ClassVar, Literal

from pydantic import BaseModel, Field, model_validator

from erdos_verifier.lock import compute_sha256
from erdos_verifier.sat_verify import CommandRunner
from math_engine.adapters.second_kernel import WhichFn
from math_engine.adapters.verifiers import (
    preserve_sat_witness_receipt,
    preserve_unsat_drat_receipt,
)
from math_engine.catalog.models import SolverFamily
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.solvers.atomic_publish import ReplaceFn, atomic_publish_bundle
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverCapability,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    SolverSpec,
    compute_payload_sha256,
    make_deadline_command_runner,
    resolve_budget,
)
from math_engine.solvers.image_digest import resolve_runtime_image_digest
from math_engine.solvers.sat_lrat_models import SatLratKernelConfig
from math_engine.solvers.sat_lrat_parse import MeasuredRunner, build_cadical_drat_cmd
from math_engine.solvers.sat_lrat_producer import stage_unsat_lrat_kernel_bundle
from math_engine.telemetry import TraceCollector


class SatProblemSpec(BaseModel):
    """Typed CNF + explicit symmetry-breaking clauses and domain-bridge metadata."""

    model_config = STRICT_CONFIG

    num_vars: int = Field(ge=1)
    base_clauses: tuple[tuple[int, ...], ...] = Field(min_length=1)
    symmetry_clauses: tuple[tuple[int, ...], ...] = ()
    symmetry_justification: str = Field(min_length=1)
    encoding_bridge_note: str = Field(min_length=1)
    expected_mode: Literal["sat_witness", "unsat_drat", "unsat_lrat_kernel", "auto"] = "auto"
    lrat_kernel: SatLratKernelConfig | None = None
    nauty_graph_order: int | None = Field(default=None, ge=2, le=10)
    expected_image_digest: str | None = Field(default=None, pattern=r"^sha256:[0-9a-f]{64}$")
    require_image_digest: bool = False

    @model_validator(mode="after")
    def _validate_lrat_kernel_mode(self) -> SatProblemSpec:
        if self.lrat_kernel is not None and self.expected_mode != "unsat_lrat_kernel":
            raise ValueError("lrat_kernel is only permitted when expected_mode='unsat_lrat_kernel'")
        return self


def format_dimacs_cnf(num_vars: int, clauses: tuple[tuple[int, ...], ...]) -> str:
    """Serialize clauses to canonical DIMACS CNF text."""
    lines = [f"p cnf {num_vars} {len(clauses)}"]
    for clause in clauses:
        lines.append(" ".join(str(lit) for lit in clause) + " 0")
    return "\n".join(lines) + "\n"


def encode_ramsey_r33_cnf(n_vertices: int) -> SatProblemSpec:
    """Encode 2-edge-coloring of K_n avoiding monochromatic K_3 with lex symmetry breaking."""
    edge_var: dict[tuple[int, int], int] = {}
    vid = 1
    for i in range(n_vertices):
        for j in range(i + 1, n_vertices):
            edge_var[(i, j)] = vid
            vid += 1
    base: list[tuple[int, ...]] = []
    for i in range(n_vertices):
        for j in range(i + 1, n_vertices):
            for k in range(j + 1, n_vertices):
                e1, e2, e3 = edge_var[(i, j)], edge_var[(j, k)], edge_var[(i, k)]
                base.append((e1, e2, e3))
                base.append((-e1, -e2, -e3))
    sym: tuple[tuple[int, ...], ...] = ((edge_var[(0, 1)],),) if n_vertices >= 2 else ()
    return SatProblemSpec(
        num_vars=vid - 1,
        base_clauses=tuple(base),
        symmetry_clauses=sym,
        symmetry_justification=(
            "Global 2-color swap is an automorphism of monochromatic-triangle avoidance; "
            "fixing edge (0,1)=True preserves equisatisfiability."
        ),
        encoding_bridge_note=(
            f"Each variable x_{{i,j}} encodes color of edge (i,j) in K_{n_vertices}; "
            "clauses forbid monochromatic triangles (R(3,3) finite instance)."
        ),
        expected_mode="auto",
    )


def verify_symmetry_clauses_equisatisfiable(
    num_vars: int,
    base_clauses: tuple[tuple[int, ...], ...],
    symmetry_clauses: tuple[tuple[int, ...], ...],
) -> tuple[bool, str]:
    """Check mathematical equisatisfiability of symmetry-breaking clauses before UNSAT/SAT use."""
    if not symmetry_clauses:
        return True, "No symmetry clauses added; base CNF certified directly"
    if len(symmetry_clauses) == 1 and len(symmetry_clauses[0]) == 1:
        lit = symmetry_clauses[0][0]
        if 1 <= abs(lit) <= num_vars:
            base_set = {frozenset(cl) for cl in base_clauses}
            if all(frozenset(-x for x in cl) in base_set for cl in base_clauses):
                return (
                    True,
                    "Verified global negation-swap automorphism for single unit symmetry clause",
                )
    return (
        False,
        "Unverified symmetry clauses refused: UNSAT on base+symmetry does not certify base UNSAT",
    )


def run_nauty_geng_count(
    order: int,
    *,
    run_cmd: CommandRunner,
    geng_bin: str = "nauty-geng",
) -> tuple[bool, int, str]:
    """Enumerate canonical non-isomorphic graphs of `order` via nauty-geng."""
    res = run_cmd([geng_bin, "-q", str(order)])
    if res.exit_code != 0:
        return False, 0, f"{geng_bin} failed (exit {res.exit_code}): {res.stderr.strip()[:120]}"
    lines = [ln for ln in res.stdout.splitlines() if ln.strip()]
    return True, len(lines), f"nauty-geng enumerated {len(lines)} canonical graphs on {order} verts"


def _default_domain_checker(spec: SatProblemSpec) -> Callable[[dict[int, bool]], str]:
    def _check(assignment: dict[int, bool]) -> str:
        for idx, clause in enumerate(spec.base_clauses, start=1):
            if not any(
                (lit > 0 and assignment.get(abs(lit), False))
                or (lit < 0 and not assignment.get(abs(lit), True))
                for lit in clause
            ):
                raise ValueError(f"Base problem clause {idx} violated by SAT model")
        return (
            f"Verified original-domain model across {len(spec.base_clauses)} base clauses "
            f"({spec.encoding_bridge_note[:100]})"
        )

    return _check


class SatDratSolverPlugin:
    """Symmetry-breaking CaDiCaL + drat-trim + LRAT kernel + nauty solver with verified receipts."""

    payload_model: ClassVar[type[BaseModel]] = SatProblemSpec

    def __init__(
        self,
        *,
        run_cmd: CommandRunner | None = None,
        domain_checker_factory: Callable[[SatProblemSpec], Callable[[dict[int, bool]], str]]
        | None = None,
        publish_replace_fn: ReplaceFn | None = None,
        which_fn: WhichFn = shutil.which,
        measured_runner: MeasuredRunner | None = None,
    ) -> None:
        self._run_cmd = run_cmd
        self._domain_checker_factory = domain_checker_factory
        self._publish_replace_fn = publish_replace_fn
        self._which_fn = which_fn
        self._measured_runner = measured_runner

    def _fail(
        self,
        req: SolverInput,
        payload_sha: str,
        outcome: SolverOutcomeStatus,
        hashes: dict[str, str],
        detail: str,
        tracer: TraceCollector,
        *,
        claimed: bool = False,
        exhausted: bool = False,
    ) -> SolverResult:
        return SolverResult(
            solver_id=self.spec.solver_id,
            family=self.spec.family,
            capability=self.spec.capability,
            problem_key=req.problem_key,
            run_id=req.run_id,
            head_sha=req.head_sha,
            payload_sha256=payload_sha,
            outcome=outcome,
            claim_scope=ClaimScope.DISCOVERY,
            producer_claimed_hit=claimed,
            independently_verified=False,
            artifact_hashes=hashes,
            detail=detail,
            trace=tracer.summarize(budget_exhausted=exhausted),
        )

    @property
    def spec(self) -> SolverSpec:
        return SolverSpec(
            solver_id="sat_drat_symmetry",
            family=SolverFamily.SAT_DRAT_SYMMETRY,
            capability=SolverCapability.CERTIFIER,
            native_tools=("cadical", "drat-trim", "lrat-check", "nauty-geng"),
            description=(
                "Symmetry-breaking CaDiCaL SAT/UNSAT solver verified via original-domain check, "
                "drat-trim, or Lean 4.33.1 + nanoda_bin kernel LRAT replay under shared budgets."
            ),
        )

    def solve(
        self,
        req: SolverInput,
        *,
        budget: MonotonicBudget | None = None,
    ) -> SolverResult:
        active_budget = resolve_budget(req, budget)
        tracer = TraceCollector(
            f"solve:{self.spec.solver_id}", budget_seconds=active_budget.budget_seconds
        )
        work = Path(req.work_dir)
        payload_sha = compute_payload_sha256(req.payload_json)
        runner = (
            self._run_cmd
            if self._run_cmd is not None
            else make_deadline_command_runner(
                active_budget.deadline_monotonic, max_memory_mb=req.max_memory_mb
            )
        )

        with tempfile.TemporaryDirectory(prefix="sat-drat-stage-") as stage_tmp:
            stage = Path(stage_tmp)
            (stage / "solver_input_payload.json").write_text(req.payload_json, encoding="utf-8")

            with tracer.span("parse_and_encode"):
                sat_spec = SatProblemSpec.model_validate_json(req.payload_json)
                runtime_digest, digest_ok, digest_msg = resolve_runtime_image_digest(
                    expected_image_digest=sat_spec.expected_image_digest,
                    require_image_digest=sat_spec.require_image_digest,
                )
                sym_ok, sym_msg = verify_symmetry_clauses_equisatisfiable(
                    sat_spec.num_vars, sat_spec.base_clauses, sat_spec.symmetry_clauses
                )
                base_cnf_text = format_dimacs_cnf(sat_spec.num_vars, sat_spec.base_clauses)
                sym_text = "\n".join(
                    " ".join(str(lit) for lit in cl) + " 0" for cl in sat_spec.symmetry_clauses
                )
                combined_clauses = sat_spec.base_clauses + sat_spec.symmetry_clauses
                combined_cnf_text = format_dimacs_cnf(sat_spec.num_vars, combined_clauses)
                cnf_path = stage / "problem.cnf"
                cnf_path.write_text(combined_cnf_text, encoding="utf-8")
                combined_cnf_sha = compute_sha256(cnf_path)

                hashes: dict[str, str] = {
                    "payload_sha256": payload_sha,
                    "base_cnf_sha256": hashlib.sha256(base_cnf_text.encode("utf-8")).hexdigest(),
                    "symmetry_clauses_sha256": hashlib.sha256(sym_text.encode("utf-8")).hexdigest(),
                    "combined_cnf_sha256": combined_cnf_sha,
                    "symmetry_check": sym_msg,
                }
                if runtime_digest is not None:
                    hashes["image_digest"] = runtime_digest

            if not digest_ok or not sym_ok:
                return self._fail(
                    req, payload_sha, SolverOutcomeStatus.REJECTED, hashes,
                    digest_msg if not digest_ok else sym_msg, tracer,
                )

            nauty_note = ""
            if sat_spec.nauty_graph_order is not None:
                with tracer.span("nauty_symmetry_orbits"):
                    ok_n, count_n, msg_n = run_nauty_geng_count(
                        sat_spec.nauty_graph_order, run_cmd=runner
                    )
                    nauty_note = f"; {msg_n}"
                    if not ok_n:
                        is_to = active_budget.exhausted() or "exit 124" in msg_n
                        return self._fail(
                            req, payload_sha,
                            SolverOutcomeStatus.TIMEOUT if is_to else SolverOutcomeStatus.ERROR,
                            hashes, msg_n, tracer, exhausted=is_to,
                        )
                    hashes["nauty_orbit_count"] = str(count_n)

            receipt_stage = stage / "sat_verified_receipt.json"
            proof_stage = stage / "unsat.drat"
            checker = (
                self._domain_checker_factory(sat_spec)
                if self._domain_checker_factory is not None
                else _default_domain_checker(sat_spec)
            )
            sk_subdir: str | None = None
            sk_files: tuple[str, ...] = ()

            target_mode = sat_spec.expected_mode
            if target_mode == "auto":
                with tracer.span("cadical_probe"):
                    probe = runner(build_cadical_drat_cmd(cnf_path, proof_stage))
                if probe.exit_code == 124 or active_budget.exhausted():
                    return self._fail(
                        req, payload_sha, SolverOutcomeStatus.TIMEOUT, hashes,
                        f"CaDiCaL timed out after {active_budget.budget_seconds}s{nauty_note}",
                        tracer, exhausted=True,
                    )
                if probe.exit_code == 10:
                    target_mode = "sat_witness"
                elif probe.exit_code == 20:
                    target_mode = "unsat_drat"
                else:
                    return self._fail(
                        req, payload_sha, SolverOutcomeStatus.DISPATCHED_INCONCLUSIVE, hashes,
                        f"CaDiCaL inconclusive exit={probe.exit_code}{nauty_note}", tracer,
                    )

            if target_mode == "sat_witness":
                captured_model: dict[int, bool] = {}

                def _capturing_checker(assignment: dict[int, bool]) -> str:
                    detail_msg = checker(assignment)
                    captured_model.clear()
                    captured_model.update(assignment)
                    return detail_msg

                with tracer.span("verify_sat_witness"):
                    preserved, sat_rep = preserve_sat_witness_receipt(
                        run_id=req.run_id, head_sha=req.head_sha, problem_id=req.problem_key,
                        cnf_path=cnf_path, run_cmd=runner, domain_checker=_capturing_checker,
                        out_receipt_path=receipt_stage, image_digest=runtime_digest,
                    )
                if sat_rep.solver_exit_code == 124 or active_budget.exhausted():
                    return self._fail(
                        req, payload_sha, SolverOutcomeStatus.TIMEOUT, hashes,
                        f"SAT witness verification exceeded wall budget "
                        f"{active_budget.budget_seconds}s{nauty_note}",
                        tracer, exhausted=True,
                    )
                if not preserved.verified:
                    return self._fail(
                        req, payload_sha, SolverOutcomeStatus.REJECTED, hashes,
                        f"SAT witness rejected: {preserved.detail}{nauty_note}",
                        tracer, claimed=sat_rep.solver_exit_code == 10,
                    )
                model_path = stage / "sat_model.json"
                model_payload = {
                    "assignment": {str(k): v for k, v in sorted(captured_model.items())}
                }
                model_path.write_text(
                    json.dumps(model_payload, indent=2, sort_keys=True) + "\n", encoding="utf-8"
                )
                hashes["sat_model_sha256"] = compute_sha256(model_path)
                publish_names: tuple[str, ...] = (
                    "solver_input_payload.json", "problem.cnf",
                    "sat_model.json", "sat_verified_receipt.json",
                )
                claim_scope = ClaimScope.FINITE_WITNESS
                detail = f"{preserved.detail}{nauty_note}"
            elif target_mode == "unsat_lrat_kernel":
                prod = stage_unsat_lrat_kernel_bundle(
                    req=req, stage=stage, cnf_path=cnf_path, combined_cnf_sha=combined_cnf_sha,
                    num_vars=sat_spec.num_vars, combined_clauses=combined_clauses,
                    config=sat_spec.lrat_kernel or SatLratKernelConfig(),
                    runtime_digest=runtime_digest, budget=active_budget, runner=runner,
                    tracer=tracer, nauty_note=nauty_note,
                    which_fn=self._which_fn, measured_runner=self._measured_runner,
                )
                hashes.update(prod.extra_hashes)
                if not prod.ok:
                    return self._fail(
                        req, payload_sha, prod.outcome_status, hashes, prod.detail,
                        tracer, claimed=prod.claimed, exhausted=prod.exhausted,
                    )
                publish_names = prod.publish_names
                sk_subdir = prod.second_kernel_dir_name
                sk_files = prod.second_kernel_files
                claim_scope = ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
                detail = prod.detail
            else:
                with tracer.span("verify_unsat_drat"):
                    preserved, drat_rep = preserve_unsat_drat_receipt(
                        run_id=req.run_id, head_sha=req.head_sha, problem_id=req.problem_key,
                        cnf_path=cnf_path, proof_path=proof_stage, run_cmd=runner,
                        out_receipt_path=receipt_stage, image_digest=runtime_digest,
                    )
                if drat_rep.proof_sha256 is not None:
                    hashes["drat_proof_sha256"] = drat_rep.proof_sha256
                if preserved.checker_stdout_sha256 is not None:
                    hashes["drat_trim_stdout_sha256"] = preserved.checker_stdout_sha256
                if (
                    drat_rep.solver_exit_code == 124
                    or drat_rep.proof_checker_exit_code == 124
                    or active_budget.exhausted()
                ):
                    return self._fail(
                        req, payload_sha, SolverOutcomeStatus.TIMEOUT, hashes,
                        f"UNSAT DRAT verification exceeded wall budget "
                        f"{active_budget.budget_seconds}s{nauty_note}",
                        tracer, claimed=drat_rep.solver_exit_code == 20, exhausted=True,
                    )
                if not preserved.verified:
                    return self._fail(
                        req, payload_sha, SolverOutcomeStatus.REJECTED, hashes,
                        f"UNSAT DRAT rejected: {preserved.detail}{nauty_note}",
                        tracer, claimed=drat_rep.solver_exit_code == 20,
                    )
                publish_names = (
                    "solver_input_payload.json", "problem.cnf", "unsat.drat",
                    "drat_trim.stdout.txt", "sat_verified_receipt.json",
                )
                claim_scope = ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
                detail = (
                    f"{preserved.detail}; symmetry={sat_spec.symmetry_justification[:80]}"
                    f"{nauty_note}"
                )

            publish_subdirs: tuple[tuple[str, tuple[str, ...]], ...] = (
                ((sk_subdir, sk_files),) if sk_subdir is not None and sk_files else ()
            )
            with tracer.span("atomic_publish"):
                try:
                    if self._publish_replace_fn is not None:
                        atomic_publish_bundle(
                            stage,
                            work,
                            publish_names,
                            subdirs=publish_subdirs,
                            replace_fn=self._publish_replace_fn,
                        )
                    else:
                        atomic_publish_bundle(stage, work, publish_names, subdirs=publish_subdirs)
                except OSError as exc:
                    return self._fail(
                        req, payload_sha, SolverOutcomeStatus.ERROR, hashes,
                        f"Atomic publication rolled back cleanly after write error: {exc}",
                        tracer, claimed=True,
                    )

        receipt_path = work / "sat_verified_receipt.json"
        return SolverResult(
            solver_id=self.spec.solver_id,
            family=self.spec.family,
            capability=self.spec.capability,
            problem_key=req.problem_key,
            run_id=req.run_id,
            head_sha=req.head_sha,
            payload_sha256=payload_sha,
            outcome=SolverOutcomeStatus.VERIFIED,
            claim_scope=claim_scope,
            producer_claimed_hit=True,
            independently_verified=True,
            verified_receipt_path=str(receipt_path),
            receipt_sha256=compute_sha256(receipt_path),
            artifact_hashes=hashes,
            detail=detail,
            trace=tracer.summarize(),
        )
