"""Pinned SMS (SAT Modulo Symmetries v2.2.0) solver plugin with zero-trust certification.

Orchestrates `smsg` (`v2.2.0`) under one unified `MonotonicBudget`:
- Encodes `SmsGraphSpec` deterministically into an S_n-invariant `base.cnf`.
- Runs `smsg` with `--graph-format 2` and `--sym-break-clauses sym_clauses.json`.
- On SAT (`rc == 10`): parses graph6 witness, independently verifies every predicate
  (degree/edge bounds + `nauty-planarg`), and canonicalizes via `nauty-labelg`.
- On UNSAT (`rc == 20`): certifies pure-CNF specs via independent lex-minimality checks
  on `sym_clauses.json` + Kissat DRAT + `drat-trim`; certifies non-CNF propagator specs
  ONLY with small-n `oracle_cross_check=True` (`n <= 8`), otherwise failing closed.
- Stages and independently verifies all files BEFORE atomic publication into `req.work_dir`.
"""

from __future__ import annotations

import shutil
import tempfile
from pathlib import Path
from typing import ClassVar

from pydantic import BaseModel

from erdos_verifier.lock import compute_sha256
from math_engine.adapters.verifiers import preserve_exact_witness_receipt
from math_engine.catalog.models import SolverFamily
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
    resolve_budget,
    run_process_group_bounded,
)
from math_engine.solvers.graph_nauty_verify import decode_graph6_python
from math_engine.solvers.graph_path_decomp import encode_per_graph_property_cnf
from math_engine.solvers.graph_sms_drat import (
    canonicalize_witness_g6,
    prove_pure_cnf_sms_unsat,
)
from math_engine.solvers.graph_sms_encoding import (
    SmsArtifact,
    SmsGraphSpec,
    SmsOracleCheckResult,
    SmsOutcomeKind,
    build_smsg_cmd,
    encode_sms_spec_to_cnf,
    is_pure_cnf_certifiable,
    parse_smsg_graph6_output,
)
from math_engine.solvers.graph_sms_lean_bridge import (
    LEAN_DISPROOF_PROOF_FILENAME,
    LEAN_DISPROOF_RECEIPT_FILENAME,
    LEAN_DISPROOF_REPORT_FILENAME,
    LEAN_DISPROOF_SECOND_KERNEL_SUBDIR,
    WITNESS_LRAT_FILENAME,
    PerGraphCnfEncoder,
    certify_path_decomp_lean_disproof,
)
from math_engine.solvers.graph_sms_lean_render import encode_graph6_python
from math_engine.solvers.graph_sms_qbf import (
    certify_universal_witness_if_needed,
    collect_sms_artifact_hashes,
    prepare_universal_property_qcir,
)
from math_engine.solvers.graph_sms_verify import (
    WhichFn,
    run_sms_nauty_oracle,
    verify_sms_artifact,
)
from math_engine.solvers.sat_drat import format_dimacs_cnf
from math_engine.telemetry import TraceCollector


class GraphSmsSolverPlugin:
    """Zero-trust SAT Modulo Symmetries (SMS v2.2.0) graph solver & certifier."""

    payload_model: ClassVar[type[BaseModel]] = SmsGraphSpec

    def __init__(
        self,
        *,
        which_fn: WhichFn = shutil.which,
        publish_replace_fn: ReplaceFn | None = None,
        per_graph_cnf_encoder: PerGraphCnfEncoder = encode_per_graph_property_cnf,
        repo_root: Path | None = None,
    ) -> None:
        self._which = which_fn
        self._publish_replace_fn = publish_replace_fn
        self._per_graph_cnf_encoder = per_graph_cnf_encoder
        self._repo_root = repo_root

    @property
    def spec(self) -> SolverSpec:
        return SolverSpec(
            solver_id="graph_sms_isomorph_free",
            family=SolverFamily.FINITE_COUNTEREXAMPLE,
            capability=SolverCapability.CERTIFIER,
            native_tools=(
                "smsg",
                "kissat",
                "drat-trim",
                "nauty-geng",
                "nauty-labelg",
                "nauty-planarg",
            ),
            description=(
                "SAT Modulo Symmetries (smsg v2.2.0) isomorphism-free graph solver certified via "
                "independent graph6/planarity verification, lex-minimality symmetry-clause proofs "
                "+ drat-trim, and small-n nauty ground-truth oracle cross-checks."
            ),
        )

    def _fail(
        self,
        req: SolverInput,
        payload_sha: str,
        outcome: SolverOutcomeStatus,
        detail: str,
        tracer: TraceCollector,
        *,
        claimed: bool = False,
        exhausted: bool = False,
        artifact_hashes: dict[str, str] | None = None,
    ) -> SolverResult:
        return SolverResult(
            run_id=req.run_id,
            problem_key=req.problem_key,
            solver_id=self.spec.solver_id,
            family=self.spec.family,
            capability=self.spec.capability,
            head_sha=req.head_sha,
            payload_sha256=payload_sha,
            outcome=outcome,
            claim_scope=ClaimScope.DISCOVERY,
            independently_verified=False,
            producer_claimed_hit=claimed,
            artifact_hashes=artifact_hashes if artifact_hashes is not None else {},
            detail=detail,
            trace=tracer.summarize(budget_exhausted=exhausted),
        )

    def solve(
        self, req: SolverInput, *, budget: MonotonicBudget | None = None
    ) -> SolverResult:
        payload_sha = compute_payload_sha256(req.payload_json)
        active_budget = resolve_budget(req, budget)
        tracer = TraceCollector(
            f"graph_sms:{req.problem_key}", budget_seconds=active_budget.budget_seconds
        )
        try:
            sms_spec = SmsGraphSpec.model_validate_json(req.payload_json)
        except ValueError as exc:
            return self._fail(
                req, payload_sha, SolverOutcomeStatus.ERROR, f"Invalid SmsGraphSpec: {exc}", tracer
            )

        smsg_bin = self._which("smsg")
        labelg_bin = self._which("nauty-labelg")
        if smsg_bin is None or labelg_bin is None:
            return self._fail(
                req,
                payload_sha,
                SolverOutcomeStatus.UNSUPPORTED,
                f"Required SMS binaries missing (smsg={smsg_bin is not None}, "
                f"nauty-labelg={labelg_bin is not None})",
                tracer,
            )

        work_dir = Path(req.work_dir)
        work_dir.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix=".stage-sms-", dir=str(work_dir)) as stage_str:
            return self._solve_staged(
                req=req,
                sms_spec=sms_spec,
                payload_sha=payload_sha,
                smsg_bin=smsg_bin,
                labelg_bin=labelg_bin,
                stage_dir=Path(stage_str),
                work_dir=work_dir,
                budget=active_budget,
                tracer=tracer,
            )

    def _solve_staged(
        self,
        *,
        req: SolverInput,
        sms_spec: SmsGraphSpec,
        payload_sha: str,
        smsg_bin: str,
        labelg_bin: str,
        stage_dir: Path,
        work_dir: Path,
        budget: MonotonicBudget,
        tracer: TraceCollector,
    ) -> SolverResult:
        (stage_dir / "solver_input_payload.json").write_text(req.payload_json, encoding="utf-8")
        with tracer.span("encode_sms_cnf"):
            num_vars, base_clauses = encode_sms_spec_to_cnf(sms_spec)
            base_cnf_path = stage_dir / "base.cnf"
            base_cnf_path.write_text(format_dimacs_cnf(num_vars, base_clauses), encoding="utf-8")
            base_cnf_sha = compute_sha256(base_cnf_path)

        qcir_path_str, qcir_sha = prepare_universal_property_qcir(
            sms_spec, base_num_vars=num_vars, stage_dir=stage_dir, tracer=tracer
        )
        rem = budget.remaining()
        if rem <= 0.0:
            return self._fail(
                req, payload_sha, SolverOutcomeStatus.TIMEOUT,
                "Combined wall-time budget exhausted before smsg", tracer, exhausted=True,
            )

        sym_json_path = stage_dir / "sym_clauses.json"
        if sms_spec.witness_edges is not None:
            rc = 10
            out_b = (encode_graph6_python(sms_spec.vertices, sms_spec.witness_edges) + "\n").encode(
                "utf-8"
            )
            err_b = b""
        else:
            smsg_cmd = build_smsg_cmd(
                smsg_bin, sms_spec, str(base_cnf_path), str(sym_json_path), qcir_path=qcir_path_str
            )
            with tracer.span("smsg_search", detail=sms_spec.mode):
                rc, out_b, err_b = run_process_group_bounded(
                    smsg_cmd, timeout_seconds=rem, max_memory_mb=req.max_memory_mb
                )
            if rc == 124 or budget.exhausted():
                return self._fail(
                    req, payload_sha, SolverOutcomeStatus.TIMEOUT,
                    "smsg search exceeded combined wall-time budget", tracer, exhausted=True,
                )
            if rc not in {10, 20}:
                err_s = err_b.decode("utf-8", errors="replace").strip()[:160]
                out_st = (
                    SolverOutcomeStatus.DISPATCHED_INCONCLUSIVE
                    if rc == 0
                    else SolverOutcomeStatus.ERROR
                )
                return self._fail(req, payload_sha, out_st, f"smsg exited rc={rc}: {err_s}", tracer)

        smsg_sha = compute_sha256(Path(smsg_bin))
        publish_names = ["solver_input_payload.json", "base.cnf"]
        publish_subdirs: list[tuple[str, tuple[str, ...]]] = []
        if qcir_sha is not None:
            publish_names.append("property.qcir")
        outcome_kind: SmsOutcomeKind
        witness_g6: str | None = None
        canon_g6: str | None = None
        witness_edges: tuple[tuple[int, int], ...] = ()
        witness_cnf_sha: str | None = None
        witness_drat_sha: str | None = None
        witness_lrat_sha: str | None = None
        lean_proof_sha: str | None = None
        lean_report_sha: str | None = None
        lean_receipt_sha: str | None = None
        sym_sha: str | None = None
        sym_count = 0
        aug_sha: str | None = None
        drat_sha: str | None = None
        oracle_res: SmsOracleCheckResult | None = None

        if rc == 10:
            outcome_kind = "sat_witness"
            witness_g6 = parse_smsg_graph6_output(
                out_b.decode("utf-8", errors="replace"), sms_spec.vertices
            )
            if witness_g6 is None:
                return self._fail(
                    req, payload_sha, SolverOutcomeStatus.REJECTED,
                    "smsg exited 10 (SAT) without a valid graph6 witness", tracer, claimed=True,
                )
            _n, _adj, witness_edges = decode_graph6_python(witness_g6)
            with tracer.span("canonicalize_witness"):
                canon_g6, c_msg = canonicalize_witness_g6(
                    witness_g6, labelg_bin, budget=budget, max_memory_mb=req.max_memory_mb
                )
            if canon_g6 is None:
                is_to = budget.exhausted()
                st = SolverOutcomeStatus.TIMEOUT if is_to else SolverOutcomeStatus.ERROR
                return self._fail(
                    req, payload_sha, st, c_msg, tracer, claimed=True, exhausted=is_to
                )
            if sms_spec.lean_disproof_target is not None:
                cert = certify_path_decomp_lean_disproof(
                    problem_key=req.problem_key,
                    sms_spec=sms_spec,
                    witness_edges=witness_edges,
                    stage_dir=stage_dir,
                    which_fn=self._which,
                    budget=budget,
                    max_memory_mb=req.max_memory_mb,
                    tracer=tracer,
                    per_graph_cnf_encoder=self._per_graph_cnf_encoder,
                    repo_root=self._repo_root,
                )
                if cert.error_status is not None:
                    return self._fail(
                        req, payload_sha, cert.error_status, cert.detail, tracer,
                        claimed=True, exhausted=cert.error_status is SolverOutcomeStatus.TIMEOUT,
                    )
                witness_cnf_sha = cert.cnf_sha256
                witness_drat_sha = cert.drat_sha256
                witness_lrat_sha = cert.lrat_sha256
                lean_proof_sha = cert.proof_sha256
                lean_report_sha = cert.report_sha256
                lean_receipt_sha = cert.receipt_sha256
                publish_names.extend([
                    "witness_refutation.cnf",
                    "witness_refutation.drat",
                    WITNESS_LRAT_FILENAME,
                    LEAN_DISPROOF_PROOF_FILENAME,
                    LEAN_DISPROOF_REPORT_FILENAME,
                    LEAN_DISPROOF_RECEIPT_FILENAME,
                ])
                assert cert.second_kernel_files
                publish_subdirs.append(
                    (LEAN_DISPROOF_SECOND_KERNEL_SUBDIR, cert.second_kernel_files)
                )
            else:
                (
                    p_err,
                    p_msg,
                    witness_cnf_sha,
                    witness_drat_sha,
                ) = certify_universal_witness_if_needed(
                    sms_spec=sms_spec, witness_edges=witness_edges, stage_dir=stage_dir,
                    which_fn=self._which, budget=budget, max_memory_mb=req.max_memory_mb,
                    tracer=tracer, publish_names=publish_names,
                )
                if p_err is not None:
                    return self._fail(
                        req, payload_sha, p_err, p_msg, tracer,
                        claimed=True, exhausted=p_err is SolverOutcomeStatus.TIMEOUT,
                    )
        elif is_pure_cnf_certifiable(sms_spec):
            err_out, err_msg, sym_sha, sym_count, aug_sha, drat_sha = prove_pure_cnf_sms_unsat(
                sms_spec=sms_spec, num_vars=num_vars, base_clauses=base_clauses,
                stage_dir=stage_dir, sym_json_path=sym_json_path, which_fn=self._which,
                budget=budget, max_memory_mb=req.max_memory_mb, tracer=tracer,
            )
            if err_out is not None:
                return self._fail(
                    req, payload_sha, err_out, err_msg, tracer,
                    claimed=True, exhausted=err_out is SolverOutcomeStatus.TIMEOUT,
                )
            outcome_kind = "unsat_sms_drat"
            publish_names.extend(["sym_clauses.json", "augmented.cnf", "unsat.drat"])
        elif sms_spec.oracle_cross_check:
            outcome_kind = "unsat_sms_oracle"
        else:
            disc_hashes = {"base.cnf": base_cnf_sha, "smsg": smsg_sha} | (
                {"property.qcir": qcir_sha} if qcir_sha is not None else {}
            )
            return self._fail(
                req, payload_sha, SolverOutcomeStatus.DISPATCHED_INCONCLUSIVE,
                "smsg reported UNSAT with non-CNF/2QBF propagators without small-n "
                "oracle_cross_check; labelled discovery (uncertified)",
                tracer, claimed=True, artifact_hashes=disc_hashes,
            )

        if sms_spec.oracle_cross_check:
            with tracer.span("nauty_small_n_oracle"):
                oracle_res, o_msg = run_sms_nauty_oracle(
                    sms_spec, which_fn=self._which,
                    timeout_seconds=budget.remaining(), max_memory_mb=req.max_memory_mb,
                )
            if oracle_res is None:
                is_to = budget.exhausted()
                st = SolverOutcomeStatus.TIMEOUT if is_to else SolverOutcomeStatus.ERROR
                return self._fail(
                    req, payload_sha, st, o_msg, tracer, claimed=True, exhausted=is_to
                )

        artifact = SmsArtifact(
            problem_key=req.problem_key, spec=sms_spec, outcome_kind=outcome_kind,
            base_cnf_sha256=base_cnf_sha, qcir_sha256=qcir_sha, witness_graph6=witness_g6,
            canonical_graph6=canon_g6, witness_edges=witness_edges,
            witness_refutation_cnf_sha256=witness_cnf_sha,
            witness_refutation_drat_sha256=witness_drat_sha,
            witness_refutation_lrat_sha256=witness_lrat_sha,
            lean_disproof_target=sms_spec.lean_disproof_target if rc == 10 else None,
            lean_disproof_proof_sha256=lean_proof_sha,
            lean_disproof_report_sha256=lean_report_sha,
            lean_disproof_receipt_sha256=lean_receipt_sha,
            sym_clauses_sha256=sym_sha, sym_clause_count=sym_count,
            augmented_cnf_sha256=aug_sha, drat_proof_sha256=drat_sha,
            oracle_check=oracle_res, smsg_binary_sha256=smsg_sha,
        )
        art_stage = stage_dir / "graph_sms_artifact.json"
        art_stage.write_text(artifact.model_dump_json(indent=2) + "\n", encoding="utf-8")
        rec_stage = stage_dir / "graph_sms_verified_receipt.json"

        with tracer.span("verify_sms_artifact"):
            preserved = preserve_exact_witness_receipt(
                run_id=req.run_id,
                head_sha=req.head_sha,
                problem_id=req.problem_key,
                artifact_path=art_stage,
                independent_verifier=lambda p: verify_sms_artifact(
                    SmsArtifact.model_validate_json(p.read_text(encoding="utf-8")),
                    sms_spec,
                    p.parent,
                    which_fn=self._which,
                    timeout_seconds=budget.remaining(),
                    max_memory_mb=req.max_memory_mb,
                    repo_root=self._repo_root,
                    replay_lean=False,
                ),
                out_receipt_path=rec_stage,
            )
        if not preserved.verified:
            is_to = budget.exhausted()
            st = SolverOutcomeStatus.TIMEOUT if is_to else SolverOutcomeStatus.REJECTED
            return self._fail(
                req, payload_sha, st, preserved.detail, tracer, claimed=True, exhausted=is_to
            )

        publish_names.extend(["graph_sms_artifact.json", "graph_sms_verified_receipt.json"])
        with tracer.span("atomic_publish"):
            try:
                rfn = self._publish_replace_fn
                if rfn is not None:
                    atomic_publish_bundle(
                        stage_dir,
                        work_dir,
                        tuple(publish_names),
                        subdirs=tuple(publish_subdirs),
                        replace_fn=rfn,
                    )
                else:
                    atomic_publish_bundle(
                        stage_dir,
                        work_dir,
                        tuple(publish_names),
                        subdirs=tuple(publish_subdirs),
                    )
            except OSError as exc:
                return self._fail(
                    req, payload_sha, SolverOutcomeStatus.ERROR,
                    f"Atomic publication rolled back cleanly after write error: {exc}",
                    tracer, claimed=True,
                )

        rec_live = work_dir / "graph_sms_verified_receipt.json"
        if outcome_kind == "sat_witness" and sms_spec.lean_disproof_target is not None:
            scope = ClaimScope.COMPLETE_THEOREM
        elif outcome_kind == "sat_witness":
            scope = ClaimScope.FINITE_WITNESS
        else:
            scope = ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
        hashes = collect_sms_artifact_hashes(
            artifact_sha=preserved.artifact_sha256, base_cnf_sha=base_cnf_sha, smsg_sha=smsg_sha,
            qcir_sha=qcir_sha, witness_cnf_sha=witness_cnf_sha,
            witness_drat_sha=witness_drat_sha, drat_sha=drat_sha,
            witness_lrat_sha=witness_lrat_sha, lean_proof_sha=lean_proof_sha,
            lean_report_sha=lean_report_sha, lean_receipt_sha=lean_receipt_sha,
        )
        return SolverResult(
            run_id=req.run_id, problem_key=req.problem_key, solver_id=self.spec.solver_id,
            family=self.spec.family, capability=self.spec.capability, head_sha=req.head_sha,
            payload_sha256=payload_sha, outcome=SolverOutcomeStatus.VERIFIED, claim_scope=scope,
            independently_verified=True, producer_claimed_hit=True,
            verified_receipt_path=str(rec_live), receipt_sha256=compute_sha256(rec_live),
            artifact_hashes=hashes, detail=preserved.detail, trace=tracer.summarize(),
        )
