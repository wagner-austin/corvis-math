"""Isomorphism-free graph enumeration plugin wrapping nauty (`geng`/`planarg`/`labelg`) + C++20.

Uses the already-installed `nauty` binaries (`nauty-geng`, `nauty-planarg`, `nauty-labelg`,
`nauty-countg`) paired with compiled C++20 `native/graph6_checker.cpp` under one unified
`MonotonicBudget` (zero new Docker image bloat, zero pure-Python search loops).
"""

from __future__ import annotations

import hashlib
import os
import platform
import re
import secrets
import shlex
import shutil
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import ClassVar

from pydantic import BaseModel

from erdos_verifier.lock import compute_sha256
from math_engine.adapters.verifiers import preserve_exact_witness_receipt
from math_engine.catalog.models import SolverFamily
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
from math_engine.solvers.graph_nauty_verify import (
    GraphNautyArtifact,
    GraphNautyRawOutput,
    GraphNautySpec,
    verify_graph_nauty_artifact,
    verify_graph_witness_against_spec,
)
from math_engine.solvers.graph_nauty_verify import (
    build_nauty_geng_args as build_nauty_geng_args,
)
from math_engine.telemetry import TraceCollector

DEFAULT_GRAPH6_CPP = Path(__file__).resolve().parents[3] / "native" / "graph6_checker.cpp"
PINNED_CXX_FLAGS: tuple[str, ...] = ("-O3", "-std=c++20", "-Wall", "-Wextra", "-Werror")
_GENG_COUNT_RE = re.compile(r">Z\s+(\d+)\s+graphs\s+generated")
WhichFn = Callable[[str], str | None]


def _checker_cli_args(spec: GraphNautySpec) -> tuple[str, str, str, str]:
    if spec.mode == "ramsey_avoid":
        assert spec.clique_size is not None and spec.indep_size is not None
        return spec.mode, str(spec.clique_size), str(spec.indep_size), str(spec.max_graphs)
    if spec.mode == "extremal_forbid":
        assert spec.forbidden_subgraph is not None and spec.target_min_edges is not None
        return spec.mode, spec.forbidden_subgraph, str(spec.target_min_edges), str(spec.max_graphs)
    if spec.mode == "path_decomposition_gt":
        assert spec.max_paths is not None
        return spec.mode, str(spec.max_paths), "0", str(spec.max_graphs)
    assert spec.min_girth is not None and spec.min_chromatic is not None
    return spec.mode, str(spec.min_girth), str(spec.min_chromatic), str(spec.max_graphs)


def _compile_graph6_checker(
    cpp_source: Path,
    cache_dir: Path,
    *,
    budget: MonotonicBudget,
    max_memory_mb: int,
) -> tuple[Path | None, str]:
    """Compile `graph6_checker.cpp` into a digest-keyed cache under `budget`."""
    if not cpp_source.is_file():
        return None, f"graph6_checker source missing: {cpp_source}"
    src_sha = compute_sha256(cpp_source)
    key = hashlib.sha256(
        f"{src_sha}|{' '.join(PINNED_CXX_FLAGS)}|{platform.machine()}".encode()
    ).hexdigest()[:16]
    cache_dir.mkdir(parents=True, exist_ok=True)
    bin_path = cache_dir / f"graph6_checker_{key}"
    if bin_path.is_file() and os.access(bin_path, os.X_OK):
        return bin_path, "cached"
    rem = budget.remaining()
    if rem <= 0.0:
        return None, "Combined wall-time budget exhausted before compiling graph6_checker.cpp"
    tmp_bin = cache_dir / f".tmp_graph6_checker_{key}_{secrets.token_hex(4)}"
    rc, _out, err = run_process_group_bounded(
        ["g++", *PINNED_CXX_FLAGS, str(cpp_source), "-o", str(tmp_bin)],
        timeout_seconds=rem,
        max_memory_mb=max_memory_mb,
    )
    if rc != 0:
        tmp_bin.unlink(missing_ok=True)
        return None, f"g++ compile failed (rc={rc}): {err.decode('utf-8', 'replace')[:180]}"
    os.replace(tmp_bin, bin_path)
    return bin_path, "compiled"


def _canonicalize_graph6(
    witness_g6: str,
    labelg_bin: str,
    *,
    budget: MonotonicBudget,
    max_memory_mb: int,
) -> tuple[str | None, str]:
    rem = budget.remaining()
    if rem <= 0.0:
        return None, "Combined wall-time budget exhausted before nauty-labelg"
    cmd = ["sh", "-c", f"printf '%s\\n' {shlex.quote(witness_g6)} | {shlex.quote(labelg_bin)} -q"]
    rc, out, err = run_process_group_bounded(
        cmd, timeout_seconds=rem, max_memory_mb=max_memory_mb
    )
    if rc != 0:
        return None, f"nauty-labelg failed (rc={rc}): {err.decode('utf-8', 'replace')[:140]}"
    canon = out.decode("utf-8", "replace").strip()
    return (canon, "ok") if canon else (None, "nauty-labelg returned empty output")


def _count_exhaustive_class(
    geng_bin: str,
    geng_args: tuple[str, ...],
    *,
    planar: bool,
    planarg_bin: str | None,
    budget: MonotonicBudget,
    max_memory_mb: int,
) -> tuple[int | None, str]:
    """Independently count all non-isomorphic graphs in the specified nauty class."""
    rem = budget.remaining()
    if rem <= 0.0:
        return None, "Combined wall-time budget exhausted before exhaustive class count"
    if not planar:
        count_args = [a for a in geng_args if a != "-q"]
        rc, _out, err = run_process_group_bounded(
            [geng_bin, "-u", *count_args],
            timeout_seconds=rem,
            max_memory_mb=max_memory_mb,
        )
        if rc != 0:
            return None, f"nauty-geng -u count failed (rc={rc})"
        match = _GENG_COUNT_RE.search(err.decode("utf-8", "replace"))
        if match is None:
            return None, "Could not parse >Z graph count from nauty-geng -u"
        return int(match.group(1)), "ok"

    assert planarg_bin is not None
    geng_cmd = " ".join(shlex.quote(x) for x in (geng_bin, *geng_args))
    shell_cmd = f"{geng_cmd} | {shlex.quote(planarg_bin)} -q | wc -l"
    rc, out, err = run_process_group_bounded(
        ["bash", "-o", "pipefail", "-c", shell_cmd],
        timeout_seconds=rem,
        max_memory_mb=max_memory_mb,
    )
    if rc != 0:
        err_s = err.decode("utf-8", "replace")[:120]
        return None, f"planar count pipeline failed (rc={rc}): {err_s}"
    raw_txt = out.decode("utf-8", "replace").strip()
    if not raw_txt.isdigit():
        return None, f"Non-integer planar count output: {raw_txt!r}"
    return int(raw_txt), "ok"


class GraphNautySolverPlugin:
    """Isomorphism-free graph enumeration & exact certification plugin via nauty + C++20."""

    payload_model: ClassVar[type[BaseModel]] = GraphNautySpec

    def __init__(
        self,
        *,
        cpp_source: Path | None = None,
        cache_dir: Path | None = None,
        which_fn: WhichFn = shutil.which,
    ) -> None:
        self._cpp_source = cpp_source if cpp_source is not None else DEFAULT_GRAPH6_CPP
        self._cache_dir = (
            cache_dir
            if cache_dir is not None
            else Path(tempfile.gettempdir()) / "corvis_math_graph6_cache"
        )
        self._which = which_fn

    @property
    def spec(self) -> SolverSpec:
        return SolverSpec(
            solver_id="graph_nauty_isomorph_free",
            family=SolverFamily.FINITE_COUNTEREXAMPLE,
            capability=SolverCapability.CERTIFIER,
            native_tools=("nauty-geng", "nauty-planarg", "nauty-labelg", "g++"),
            description=(
                "Isomorphism-free nauty-geng/planarg/labelg enumeration paired with compiled "
                "C++20 bitmask property checker and independent Python witness/count verification."
            ),
        )

    def _error_result(
        self,
        req: SolverInput,
        *,
        payload_sha: str,
        outcome: SolverOutcomeStatus,
        detail: str,
        tracer: TraceCollector,
        budget_exhausted: bool = False,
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
            producer_claimed_hit=False,
            detail=detail,
            trace=tracer.summarize(budget_exhausted=budget_exhausted),
        )

    def solve(
        self, req: SolverInput, *, budget: MonotonicBudget | None = None
    ) -> SolverResult:
        payload_sha = compute_payload_sha256(req.payload_json)
        active_budget = resolve_budget(req, budget)
        tracer = TraceCollector(
            f"graph_nauty:{req.problem_key}", budget_seconds=active_budget.budget_seconds
        )
        try:
            g_spec = GraphNautySpec.model_validate_json(req.payload_json)
        except ValueError as exc:
            return self._error_result(
                req,
                payload_sha=payload_sha,
                outcome=SolverOutcomeStatus.ERROR,
                detail=f"Invalid GraphNautySpec payload: {exc}",
                tracer=tracer,
            )

        geng_bin = self._which("nauty-geng")
        labelg_bin = self._which("nauty-labelg")
        planarg_bin = self._which("nauty-planarg") if g_spec.planar else None
        if geng_bin is None or labelg_bin is None or (g_spec.planar and planarg_bin is None):
            return self._error_result(
                req,
                payload_sha=payload_sha,
                outcome=SolverOutcomeStatus.UNSUPPORTED,
                detail=(
                    f"Required nauty binaries missing (geng={geng_bin is not None}, "
                    f"labelg={labelg_bin is not None}, planarg={planarg_bin is not None})"
                ),
                tracer=tracer,
            )

        with tracer.span("compile_graph6_checker"):
            checker_bin, comp_msg = _compile_graph6_checker(
                self._cpp_source,
                self._cache_dir,
                budget=active_budget,
                max_memory_mb=req.max_memory_mb,
            )
        if checker_bin is None:
            is_to = active_budget.exhausted()
            return self._error_result(
                req,
                payload_sha=payload_sha,
                outcome=SolverOutcomeStatus.TIMEOUT if is_to else SolverOutcomeStatus.ERROR,
                detail=comp_msg,
                tracer=tracer,
                budget_exhausted=is_to,
            )

        geng_args = build_nauty_geng_args(g_spec)
        cli_args = _checker_cli_args(g_spec)
        geng_part = " ".join(shlex.quote(x) for x in (geng_bin, *geng_args))
        checker_part = " ".join(shlex.quote(x) for x in (str(checker_bin), *cli_args))
        if g_spec.planar:
            assert planarg_bin is not None
            pipe_cmd = f"{geng_part} | {shlex.quote(planarg_bin)} -q | {checker_part}"
        else:
            pipe_cmd = f"{geng_part} | {checker_part}"

        rem = active_budget.remaining()
        if rem <= 0.0:
            return self._error_result(
                req,
                payload_sha=payload_sha,
                outcome=SolverOutcomeStatus.TIMEOUT,
                detail="Combined wall-time budget exhausted before nauty search",
                tracer=tracer,
                budget_exhausted=True,
            )

        with tracer.span("nauty_cpp_search", detail=g_spec.mode):
            rc, out_b, err_b = run_process_group_bounded(
                ["bash", "-c", pipe_cmd],
                timeout_seconds=rem,
                max_memory_mb=req.max_memory_mb,
            )
        if rc == 124 or active_budget.exhausted():
            return self._error_result(
                req,
                payload_sha=payload_sha,
                outcome=SolverOutcomeStatus.TIMEOUT,
                detail="nauty + graph6_checker exceeded combined wall-time budget",
                tracer=tracer,
                budget_exhausted=True,
            )
        if rc != 0:
            return self._error_result(
                req,
                payload_sha=payload_sha,
                outcome=SolverOutcomeStatus.ERROR,
                detail=(
                    f"nauty pipeline failed (rc={rc}): "
                    f"{err_b.decode('utf-8', 'replace')[:180]}"
                ),
                tracer=tracer,
            )

        try:
            raw = GraphNautyRawOutput.model_validate_json(out_b.decode("utf-8"))
        except ValueError as exc:
            return self._error_result(
                req,
                payload_sha=payload_sha,
                outcome=SolverOutcomeStatus.REJECTED,
                detail=f"Malformed graph6_checker JSON output: {exc}",
                tracer=tracer,
            )

        work_dir = Path(req.work_dir)
        work_dir.mkdir(parents=True, exist_ok=True)
        (work_dir / "solver_input_payload.json").write_text(req.payload_json, encoding="utf-8")
        checker_sha = compute_sha256(checker_bin)

        canon_g6: str | None = None
        class_count: int | None = None
        scope = ClaimScope.FINITE_WITNESS
        extra_detail = ""
        if raw.found:
            assert raw.witness_graph6 is not None
            with tracer.span("verify_graph_witness"):
                ok_w, msg_w = verify_graph_witness_against_spec(
                    raw,
                    g_spec,
                    which_fn=self._which,
                    timeout_seconds=active_budget.remaining(),
                    max_memory_mb=req.max_memory_mb,
                )
                if ok_w:
                    canon_g6, msg_c = _canonicalize_graph6(
                        raw.witness_graph6,
                        labelg_bin,
                        budget=active_budget,
                        max_memory_mb=req.max_memory_mb,
                    )
                    if canon_g6 is None:
                        ok_w, msg_w = False, msg_c
            if not ok_w:
                is_to = active_budget.exhausted()
                return self._error_result(
                    req,
                    payload_sha=payload_sha,
                    outcome=SolverOutcomeStatus.TIMEOUT if is_to else SolverOutcomeStatus.REJECTED,
                    detail=msg_w,
                    tracer=tracer,
                    budget_exhausted=is_to,
                )
            extra_detail = f"; canonical={canon_g6}; checked={raw.checked_graphs}"
        else:
            if g_spec.max_graphs > 0:
                return self._error_result(
                    req,
                    payload_sha=payload_sha,
                    outcome=SolverOutcomeStatus.DISPATCHED_INCONCLUSIVE,
                    detail=(
                        f"Capped search checked {raw.checked_graphs} graphs (max_graphs="
                        f"{g_spec.max_graphs}); no witness found (certification disabled)."
                    ),
                    tracer=tracer,
                )
            with tracer.span("verify_exhaustive_count"):
                class_count, cnt_msg = _count_exhaustive_class(
                    geng_bin,
                    geng_args,
                    planar=g_spec.planar,
                    planarg_bin=planarg_bin,
                    budget=active_budget,
                    max_memory_mb=req.max_memory_mb,
                )
            if class_count is None:
                is_to = active_budget.exhausted()
                return self._error_result(
                    req,
                    payload_sha=payload_sha,
                    outcome=SolverOutcomeStatus.TIMEOUT if is_to else SolverOutcomeStatus.ERROR,
                    detail=cnt_msg,
                    tracer=tracer,
                    budget_exhausted=is_to,
                )
            scope = ClaimScope.CERTIFIED_FINITE_OBSTRUCTION

        artifact = GraphNautyArtifact(
            problem_key=req.problem_key,
            spec=g_spec,
            raw_output=raw,
            canonical_graph6=canon_g6,
            exhaustive_class_count=class_count,
            nauty_geng_args=geng_args,
            checker_binary_sha256=checker_sha,
        )
        art_path = work_dir / "graph_nauty_artifact.json"
        art_path.write_text(artifact.model_dump_json(indent=2) + "\n", encoding="utf-8")
        rec_path = work_dir / "graph_nauty_verified_receipt.json"
        preserved = preserve_exact_witness_receipt(
            run_id=req.run_id,
            head_sha=req.head_sha,
            problem_id=req.problem_key,
            artifact_path=art_path,
            independent_verifier=lambda p: verify_graph_nauty_artifact(
                GraphNautyArtifact.model_validate_json(p.read_text(encoding="utf-8")),
                g_spec,
                which_fn=self._which,
                timeout_seconds=active_budget.remaining(),
                max_memory_mb=req.max_memory_mb,
            ),
            out_receipt_path=rec_path,
        )
        if not preserved.verified:
            is_to = active_budget.exhausted()
            return self._error_result(
                req,
                payload_sha=payload_sha,
                outcome=SolverOutcomeStatus.TIMEOUT if is_to else SolverOutcomeStatus.REJECTED,
                detail=preserved.detail,
                tracer=tracer,
                budget_exhausted=is_to,
            )
        return SolverResult(
            run_id=req.run_id,
            problem_key=req.problem_key,
            solver_id=self.spec.solver_id,
            family=self.spec.family,
            capability=self.spec.capability,
            head_sha=req.head_sha,
            payload_sha256=payload_sha,
            outcome=SolverOutcomeStatus.VERIFIED,
            claim_scope=scope,
            independently_verified=True,
            producer_claimed_hit=True,
            verified_receipt_path=str(rec_path),
            receipt_sha256=compute_sha256(rec_path),
            artifact_hashes={
                "graph_nauty_artifact.json": preserved.artifact_sha256,
                "graph6_checker": checker_sha,
            },
            detail=f"{preserved.detail}{extra_detail}",
            trace=tracer.summarize(),
        )
