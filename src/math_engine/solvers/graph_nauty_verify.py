"""Independent verifier and typed schemas for the `graph_nauty` isomorphism-free graph solver.

Never trusts the compiled C++20 producer (`graph6_checker.cpp`) or shell pipeline:
- Independently decodes `witness_graph6` from raw graph6 bytes and re-verifies `n`, `edges`,
  adjacency list, connectivity/bipartite/triangle-free/planarity (`nauty-planarg`) flags,
  and exact target predicate (`ramsey_avoid`, `extremal_forbid`, `chromatic_girth`).
- For exhaustive obstructions (`found=False`, `max_graphs=0`, unsharded class), independently
  re-enumerates the entire justified isomorphism class via `nauty-geng` (+ `nauty-planarg`),
  re-evaluates the exact target predicate on every graph under bounded wall/memory limits,
  and rejects immediately if any counterexample exists or the count mismatches.
"""

from __future__ import annotations

import os
import shlex
import shutil
import time
from collections.abc import Callable
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, Field, model_validator

from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.solvers.contracts import run_process_group_bounded
from math_engine.solvers.graph_path_decomp import find_path_decomposition_exact
from math_engine.solvers.graph_predicates import (
    _girth_py,
    _has_clique_py,
    _has_common_neighbors_at_least,
    _has_indep_py,
    _is_bipartite,
    _is_connected,
    _is_k_colorable_py,
)

GraphNautyMode = Literal[
    "ramsey_avoid",
    "extremal_forbid",
    "chromatic_girth",
    "path_decomposition_gt",
]
ForbiddenSubgraph = Literal["C3", "C4", "K4", "C3_C4", "K23"]
WhichFn = Callable[[str], str | None]


def _is_none(value: object) -> bool:
    return value is None


class GraphNautySpec(BaseModel):
    """Typed parameters for `nauty-geng`/`nauty-planarg` + C++20 `graph6_checker` search."""

    model_config = STRICT_CONFIG

    mode: GraphNautyMode
    vertices: int = Field(ge=3, le=62)
    min_edges: int = Field(default=0, ge=0)
    max_edges: int | None = Field(default=None, ge=0)
    connected: bool = False
    planar: bool = False
    triangle_free_gen: bool = False
    bipartite_gen: bool = False
    clique_size: int | None = Field(default=None, ge=2, le=16)
    indep_size: int | None = Field(default=None, ge=2, le=16)
    forbidden_subgraph: ForbiddenSubgraph | None = None
    target_min_edges: int | None = Field(default=None, ge=0)
    min_girth: int | None = Field(default=None, ge=3, le=16)
    min_chromatic: int | None = Field(default=None, ge=2, le=12)
    max_paths: int | None = Field(default=None, ge=1, le=31, exclude_if=_is_none)
    max_graphs: int = Field(default=0, ge=0)
    class_coverage_justification: str = Field(min_length=20)

    @model_validator(mode="after")
    def _validate_mode_params(self) -> GraphNautySpec:
        max_possible = self.vertices * (self.vertices - 1) // 2
        if self.min_edges > max_possible:
            raise ValueError(f"min_edges={self.min_edges} exceeds K_{self.vertices} edge count")
        if self.max_edges is not None and self.max_edges < self.min_edges:
            raise ValueError(f"max_edges={self.max_edges} < min_edges={self.min_edges}")
        if self.mode == "ramsey_avoid":
            if self.clique_size is None or self.indep_size is None:
                raise ValueError("ramsey_avoid requires clique_size and indep_size")
        elif self.mode == "extremal_forbid":
            if self.forbidden_subgraph is None or self.target_min_edges is None:
                raise ValueError("extremal_forbid requires forbidden_subgraph and target_min_edges")
        elif self.mode == "path_decomposition_gt":
            if self.max_paths is None:
                raise ValueError("path_decomposition_gt requires max_paths")
        elif self.min_girth is None or self.min_chromatic is None:
            raise ValueError("chromatic_girth requires min_girth and min_chromatic")
        return self


class GraphNautyRawOutput(BaseModel):
    """Strictly parsed JSON emitted by the untrusted C++20 `graph6_checker` binary."""

    model_config = STRICT_CONFIG

    mode: GraphNautyMode
    checked_graphs: int = Field(ge=0)
    found: bool
    witness_graph6: str | None = None
    n: int = Field(ge=0)
    edges: int = Field(ge=0)
    adjacency_edges: tuple[tuple[int, int], ...] = ()


class GraphNautyArtifact(BaseModel):
    """Immutable receipt artifact recording witness or exhaustive isomorphism-class count."""

    model_config = STRICT_CONFIG

    problem_key: str = Field(min_length=1)
    spec: GraphNautySpec
    raw_output: GraphNautyRawOutput
    canonical_graph6: str | None = None
    exhaustive_class_count: int | None = Field(default=None, ge=0)
    nauty_geng_args: tuple[str, ...]
    checker_binary_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")


def build_nauty_geng_args(spec: GraphNautySpec) -> tuple[str, ...]:
    """Build deterministic `nauty-geng` arguments matching `GraphNautySpec`."""
    args: list[str] = ["-q"]
    if spec.connected:
        args.append("-c")
    if spec.triangle_free_gen:
        args.append("-t")
    if spec.bipartite_gen:
        args.append("-b")
    args.append(str(spec.vertices))
    max_e = (
        spec.max_edges
        if spec.max_edges is not None
        else spec.vertices * (spec.vertices - 1) // 2
    )
    args.append(f"{spec.min_edges}:{max_e}")
    return tuple(args)


def decode_graph6_python(g6: str) -> tuple[int, list[set[int]], tuple[tuple[int, int], ...]]:
    """Independently decode a graph6 string (n <= 62) into adjacency sets and sorted edges."""
    if not g6:
        raise ValueError("Empty graph6 string")
    first = ord(g6[0])
    if first < 63 or first > 125:
        raise ValueError(f"Unsupported graph6 header byte: {first}")
    n = first - 63
    if n < 1:
        raise ValueError(f"Invalid graph6 vertex count: {n}")
    bits: list[int] = []
    for ch in g6[1:]:
        val = ord(ch) - 63
        if val < 0 or val > 63:
            raise ValueError(f"Invalid graph6 payload character: {ch!r}")
        for shift in range(5, -1, -1):
            bits.append((val >> shift) & 1)
    needed = n * (n - 1) // 2
    if len(bits) < needed:
        raise ValueError(f"Truncated graph6 payload: got {len(bits)} bits, need {needed}")
    adj: list[set[int]] = [set() for _ in range(n)]
    edges: list[tuple[int, int]] = []
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i].add(j)
                adj[j].add(i)
                edges.append((i, j))
            idx += 1
    edges.sort()
    return n, adj, tuple(edges)


def verify_graph6_planar(
    witness_g6: str,
    *,
    which_fn: WhichFn = shutil.which,
    timeout_seconds: float = 10.0,
    max_memory_mb: int = 1024,
) -> tuple[bool, str]:
    """Independently verify planarity of `witness_g6` via `nauty-planarg` (fail closed)."""
    if timeout_seconds <= 0.0:
        return False, "Verification budget exhausted before planarity check"
    planarg_bin = which_fn("nauty-planarg")
    if planarg_bin is None:
        return False, "nauty-planarg binary unavailable for independent planarity verification"
    cmd = ["sh", "-c", f"printf '%s\\n' {shlex.quote(witness_g6)} | {shlex.quote(planarg_bin)} -q"]
    rc, out, err = run_process_group_bounded(
        cmd, timeout_seconds=timeout_seconds, max_memory_mb=max_memory_mb
    )
    if rc == 124:
        return False, "nauty-planarg witness check exceeded verification budget"
    if rc != 0:
        err_s = err.decode("utf-8", "replace")[:120]
        return False, f"nauty-planarg witness check failed (rc={rc}): {err_s}"
    if out.decode("utf-8", "replace").strip() != witness_g6:
        return False, "nauty-planarg rejected candidate witness as non-planar"
    return True, "planar verified by nauty-planarg"


def _check_graph_predicate(
    n: int,
    adj: list[set[int]],
    edges: tuple[tuple[int, int], ...],
    spec: GraphNautySpec,
) -> tuple[bool, str]:
    """Check non-planarity class flags and target predicate on a decoded graph."""
    if len(edges) < spec.min_edges:
        return False, f"Edge count {len(edges)} < spec.min_edges={spec.min_edges}"
    if spec.max_edges is not None and len(edges) > spec.max_edges:
        return False, f"Edge count {len(edges)} > spec.max_edges={spec.max_edges}"
    if spec.connected and not _is_connected(n, adj):
        return False, "Witness graph is not connected"
    if spec.bipartite_gen and not _is_bipartite(n, adj):
        return False, "Witness graph is not bipartite"
    if spec.triangle_free_gen and _has_clique_py(n, adj, 3):
        return False, "Witness graph contains a triangle despite triangle_free_gen=True"

    if spec.mode == "ramsey_avoid":
        assert spec.clique_size is not None and spec.indep_size is not None
        if _has_clique_py(n, adj, spec.clique_size):
            return False, f"Witness contains forbidden clique K_{spec.clique_size}"
        if _has_indep_py(n, adj, spec.indep_size):
            return False, f"Witness contains forbidden independent set I_{spec.indep_size}"
        return True, f"Verified Ramsey({spec.clique_size},{spec.indep_size}) witness on n={n}"

    if spec.mode == "extremal_forbid":
        assert spec.forbidden_subgraph is not None and spec.target_min_edges is not None
        if len(edges) < spec.target_min_edges:
            return False, f"Edge count {len(edges)} < target_min_edges={spec.target_min_edges}"
        forb = spec.forbidden_subgraph
        if forb == "C3" and _has_clique_py(n, adj, 3):
            return False, "Witness contains forbidden C3"
        if forb == "C4" and _has_common_neighbors_at_least(n, adj, 2):
            return False, "Witness contains forbidden C4"
        if forb == "K4" and _has_clique_py(n, adj, 4):
            return False, "Witness contains forbidden K4"
        if forb == "C3_C4" and (
            _has_clique_py(n, adj, 3) or _has_common_neighbors_at_least(n, adj, 2)
        ):
            return False, "Witness contains forbidden C3 or C4"
        if forb == "K23" and _has_common_neighbors_at_least(n, adj, 3):
            return False, "Witness contains forbidden K2,3"
        return True, f"Verified {forb}-free witness on n={n} with {len(edges)} edges"

    if spec.mode == "path_decomposition_gt":
        assert spec.max_paths is not None
        decomp = find_path_decomposition_exact(n, adj, spec.max_paths)
        if decomp is not None:
            return (
                False,
                f"Witness admits a valid {len(decomp)}-path decomposition (<= {spec.max_paths})",
            )
        return True, f"Verified path number > {spec.max_paths} on n={n} ({len(edges)} edges)"

    assert spec.min_girth is not None and spec.min_chromatic is not None
    girth = _girth_py(n, adj)
    if girth is not None and girth < spec.min_girth:
        return False, f"Witness girth={girth} < min_girth={spec.min_girth}"
    if _is_k_colorable_py(n, adj, spec.min_chromatic - 1):
        return False, f"Witness is ({spec.min_chromatic - 1})-colorable"
    return True, (
        f"Verified girth>={spec.min_girth} chi>={spec.min_chromatic} witness on n={n}"
    )


def verify_graph_witness_against_spec(
    raw: GraphNautyRawOutput,
    spec: GraphNautySpec,
    *,
    which_fn: WhichFn = shutil.which,
    timeout_seconds: float = 10.0,
    max_memory_mb: int = 1024,
) -> tuple[bool, str]:
    """Independently verify a single candidate graph6 witness against `GraphNautySpec`."""
    if not raw.found or raw.witness_graph6 is None:
        return False, "No witness_graph6 present in GraphNautyRawOutput"
    if raw.mode != spec.mode:
        return False, f"Mode mismatch: output={raw.mode!r} spec={spec.mode!r}"
    try:
        n, adj, edges = decode_graph6_python(raw.witness_graph6)
    except ValueError as exc:
        return False, f"Invalid witness_graph6: {exc}"
    if n != spec.vertices or n != raw.n:
        return False, f"Vertex count mismatch: decoded={n}, raw={raw.n}, spec={spec.vertices}"
    if len(edges) != raw.edges or edges != raw.adjacency_edges:
        return False, "Decoded graph6 edges do not match raw adjacency_edges"
    if spec.planar:
        if len(edges) > 3 * n - 6:
            return False, f"Non-planar witness: {len(edges)} edges exceeds Euler bound 3n-6"
        ok_p, msg_p = verify_graph6_planar(
            raw.witness_graph6,
            which_fn=which_fn,
            timeout_seconds=timeout_seconds,
            max_memory_mb=max_memory_mb,
        )
        if not ok_p:
            return False, msg_p
    return _check_graph_predicate(n, adj, edges, spec)


def _replay_exhaustive_obstruction(
    artifact: GraphNautyArtifact,
    spec: GraphNautySpec,
    *,
    which_fn: WhichFn,
    timeout_seconds: float,
    max_memory_mb: int,
) -> tuple[bool, str]:
    """Independently re-enumerate the justified class and verify NO member satisfies `spec`."""
    expected_args = build_nauty_geng_args(spec)
    if artifact.nauty_geng_args != expected_args:
        return (
            False,
            f"nauty_geng_args mismatch: artifact={artifact.nauty_geng_args!r} != {expected_args!r}",
        )
    if timeout_seconds <= 0.0:
        return False, "Verification budget exhausted before exhaustive obstruction replay"
    geng_bin = which_fn("nauty-geng")
    planarg_bin = which_fn("nauty-planarg") if spec.planar else None
    if geng_bin is None or (spec.planar and planarg_bin is None):
        return False, "Required nauty binaries missing for exhaustive obstruction replay"

    deadline = time.monotonic() + timeout_seconds
    geng_cmd = " ".join(shlex.quote(x) for x in (geng_bin, *expected_args))
    if spec.planar:
        assert planarg_bin is not None
        pipe_cmd = f"{geng_cmd} | {shlex.quote(planarg_bin)} -q"
        cmd: list[str] = ["bash", "-o", "pipefail", "-c", pipe_cmd]
    else:
        cmd = [geng_bin, *expected_args]

    rc, out_b, err_b = run_process_group_bounded(
        cmd, timeout_seconds=timeout_seconds, max_memory_mb=max_memory_mb
    )
    if rc == 124:
        return False, "Independent exhaustive obstruction replay exceeded verification budget"
    if rc != 0:
        err_s = err_b.decode("utf-8", "replace")[:120]
        return False, f"Independent exhaustive class enumeration failed (rc={rc}): {err_s}"

    replayed = 0
    for line in out_b.decode("utf-8", "replace").splitlines():
        g6 = line.strip()
        if not g6:
            continue
        if time.monotonic() >= deadline:
            return False, "Independent exhaustive predicate replay exceeded verification budget"
        replayed += 1
        n, adj, edges = decode_graph6_python(g6)
        ok_pred, _pred_msg = _check_graph_predicate(n, adj, edges, spec)
        if ok_pred:
            return (
                False,
                f"False exhaustive obstruction: counterexample witness {g6!r} satisfies spec",
            )

    if (
        replayed != artifact.exhaustive_class_count
        or replayed != artifact.raw_output.checked_graphs
    ):
        return (
            False,
            f"Independent exhaustive class count mismatch: replayed={replayed}, "
            f"checked={artifact.raw_output.checked_graphs}, "
            f"claimed={artifact.exhaustive_class_count}",
        )
    return (
        True,
        f"Independently replayed and verified exhaustive non-existence across {replayed} "
        f"non-isomorphic graphs (n={spec.vertices})",
    )


def verify_graph_nauty_artifact(
    artifact: GraphNautyArtifact,
    spec: GraphNautySpec,
    *,
    which_fn: WhichFn = shutil.which,
    timeout_seconds: float = 10.0,
    max_memory_mb: int = 1024,
) -> tuple[bool, str]:
    """Verify a GraphNautyArtifact (finite witness or independently replayed obstruction)."""
    if artifact.spec != spec:
        return False, "GraphNautyArtifact.spec does not match requested GraphNautySpec"
    if artifact.raw_output.found:
        return verify_graph_witness_against_spec(
            artifact.raw_output,
            spec,
            which_fn=which_fn,
            timeout_seconds=timeout_seconds,
            max_memory_mb=max_memory_mb,
        )
    if spec.max_graphs != 0:
        return False, "Capped max_graphs search cannot certify an exhaustive obstruction"
    if artifact.exhaustive_class_count is None:
        return False, "Exhaustive obstruction requires verified exhaustive_class_count"
    if artifact.raw_output.checked_graphs != artifact.exhaustive_class_count:
        return (
            False,
            f"Checked graph count {artifact.raw_output.checked_graphs} != "
            f"independent class count {artifact.exhaustive_class_count}",
        )
    return _replay_exhaustive_obstruction(
        artifact,
        spec,
        which_fn=which_fn,
        timeout_seconds=timeout_seconds,
        max_memory_mb=max_memory_mb,
    )


def verify_graph_nauty_receipt_on_disk(
    artifact_path_str: str,
    payload_path_str: str,
    *,
    timeout_seconds: float | None = None,
    max_memory_mb: int | None = None,
) -> tuple[bool, str]:
    """Replay-verify a sealed GraphNautyArtifact file against a sealed GraphNautySpec file."""
    art = GraphNautyArtifact.model_validate_json(Path(artifact_path_str).read_text("utf-8"))
    spec = GraphNautySpec.model_validate_json(Path(payload_path_str).read_text("utf-8"))
    eff_timeout = (
        timeout_seconds
        if timeout_seconds is not None
        else float(os.environ.get("CORVIS_REPLAY_TIMEOUT_SECONDS", "10.0"))
    )
    eff_mem = (
        max_memory_mb
        if max_memory_mb is not None
        else int(os.environ.get("CORVIS_REPLAY_MAX_MEMORY_MB", "1024"))
    )
    return verify_graph_nauty_artifact(
        art, spec, timeout_seconds=eff_timeout, max_memory_mb=eff_mem
    )
