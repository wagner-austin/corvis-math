"""Pure-stdlib single source of truth for fleet host policy, lifecycle cleanup & encodings.

Imported by `math_engine.encoders`, `math_engine.cli`, and `scripts.run_in_container` so
allowlists, remote launcher lifecycle ownership, verified absence cleanup, and mathematical
encodings stay unified under one canonical owner.
"""

from __future__ import annotations

import contextlib
import os
import shlex
import signal
import subprocess
from dataclasses import dataclass

DOCKER_HOSTS_ENV = "CORVIS_MATH_DOCKER_HOSTS"
FLEET_DOCKER_HOSTS: frozenset[str] = frozenset()


def configured_docker_hosts() -> frozenset[str]:
    raw = os.environ.get(DOCKER_HOSTS_ENV, "")
    extra = frozenset(h.strip().lower() for h in raw.split(",") if h.strip())
    return FLEET_DOCKER_HOSTS | extra

# Canonical Higman-Neumann single axiom E_HN (Equation #42323216) characterizing Ward quasigroups.
HIGMAN_NEUMANN_LAW = "x = y * ((((y * y) * x) * z) * (((y * y) * y) * z))"

_CLEANUP_VERIFIED_MARKER = "CLEANUP_VERIFIED_ABSENT"


@dataclass(frozen=True)
class FiniteCnfEncoding:
    """Pure-stdlib exact CNF payload emitted for finite-instance SAT+DRAT verification."""

    num_vars: int
    base_clauses: tuple[tuple[int, ...], ...]
    symmetry_clauses: tuple[tuple[int, ...], ...]
    symmetry_justification: str
    encoding_bridge_note: str


def c5_blowup_graph(blowup_factor: int = 1) -> tuple[int, tuple[tuple[int, int], ...]]:
    """Return `(num_vertices, sorted_edges)` for `C_5[t]`, matching `Erdos149.c5Blowup t`."""
    if blowup_factor < 1:
        raise ValueError(f"blowup_factor must be >= 1, got {blowup_factor}")
    vertices = 5 * blowup_factor
    edges: list[tuple[int, int]] = []
    for part in range(5):
        nxt = (part + 1) % 5
        for a in range(blowup_factor):
            u = part * blowup_factor + a
            for b in range(blowup_factor):
                v = nxt * blowup_factor + b
                edges.append((u, v) if u < v else (v, u))
    edges.sort()
    return vertices, tuple(edges)


def encode_strong_edge_coloring_cnf(
    vertices: int,
    edges: tuple[tuple[int, int], ...],
    num_colors: int,
    *,
    graph_label: str = "graph",
) -> FiniteCnfEncoding:
    """Encode exact strong `num_colors`-edge-coloring of a finite simple graph into CNF.

    Two distinct edges are forbidden from sharing a color iff they share a vertex or have
    endpoints joined by an edge of the graph (exact negation of `SimpleGraph.StronglyIndependent`).
    """
    if vertices < 2:
        raise ValueError(f"vertices must be >= 2, got {vertices}")
    if num_colors < 1:
        raise ValueError(f"num_colors must be >= 1, got {num_colors}")
    if not edges:
        raise ValueError("edges must be non-empty")
    normalized: list[tuple[int, int]] = []
    edge_set: set[tuple[int, int]] = set()
    for u, v in edges:
        if not (0 <= u < v < vertices):
            raise ValueError(f"Invalid simple-graph edge ({u}, {v}) for vertices={vertices}")
        if (u, v) in edge_set:
            raise ValueError(f"Duplicate edge ({u}, {v})")
        edge_set.add((u, v))
        normalized.append((u, v))

    m = len(normalized)
    clauses: list[tuple[int, ...]] = []

    def _var(edge_idx: int, color_idx: int) -> int:
        return edge_idx * num_colors + color_idx + 1

    for e_idx in range(m):
        clauses.append(tuple(_var(e_idx, c) for c in range(num_colors)))
        for c1 in range(num_colors):
            for c2 in range(c1 + 1, num_colors):
                clauses.append((-_var(e_idx, c1), -_var(e_idx, c2)))

    for e1 in range(m):
        u1, v1 = normalized[e1]
        for e2 in range(e1 + 1, m):
            u2, v2 = normalized[e2]
            shares_vertex = u1 in (u2, v2) or v1 in (u2, v2)
            joined_by_edge = any(
                ((a, b) if a < b else (b, a)) in edge_set for a in (u1, v1) for b in (u2, v2)
            )
            if shares_vertex or joined_by_edge:
                for c in range(num_colors):
                    clauses.append((-_var(e1, c), -_var(e2, c)))

    return FiniteCnfEncoding(
        num_vars=m * num_colors,
        base_clauses=tuple(clauses),
        symmetry_clauses=(),
        symmetry_justification=(
            "No symmetry clauses added; base strong-edge-coloring CNF certified."
        ),
        encoding_bridge_note=(
            f"Exact strong {num_colors}-edge-coloring CNF for {graph_label} "
            f"(|V|={vertices}, |E|={m}): variable x_{{e,c}} assigns color c to edge e; "
            "clauses enforce exactly one color per edge and distinct colors for every pair of "
            "edges at line-graph distance <= 2 (not StronglyIndependent)."
        ),
    )


def encode_dissociated_positive_box_cnf(u_max: int, n_min: int) -> FiniteCnfEncoding:
    """Encode #963 positive-integer k=3 bounded finite-box counterexample search in O(U^3) CNF.

    Checks whether there exists A <= {1..u_max} with |A| >= n_min containing NO `AddDissociated`
    3-subset {a, b, c} (1 <= a < b < c <= u_max). For positive integers, {a, b, c} is
    `AddDissociated` iff a + b != c; forbidding every such triple and enforcing
    sum_{i=1}^{u_max} (not x_i) <= u_max - n_min via Sinz (2005) sequential counters yields an
    exact polynomial-size CNF certified by CaDiCaL + drat-trim (positive-integer k=3 finite-box
    bounded partial milestone only; does not cover negative/non-integer reals or k >= 4).
    """
    if n_min < 3:
        raise ValueError(f"n_min must be >= 3, got {n_min}")
    if u_max < n_min:
        raise ValueError(f"u_max ({u_max}) must be >= n_min ({n_min})")

    clauses: list[tuple[int, ...]] = []
    for a in range(1, u_max + 1):
        for b in range(a + 1, u_max + 1):
            for c in range(b + 1, u_max + 1):
                if a + b != c:
                    clauses.append((-a, -b, -c))

    k_max = u_max - n_min
    if k_max == 0:
        for i in range(1, u_max + 1):
            clauses.append((i,))
        num_vars = u_max
    else:
        next_var = u_max + 1
        s_var: dict[tuple[int, int], int] = {}
        for i in range(1, u_max):
            for j in range(1, k_max + 1):
                s_var[(i, j)] = next_var
                next_var += 1
        clauses.append((1, s_var[(1, 1)]))
        for j in range(2, k_max + 1):
            clauses.append((-s_var[(1, j)],))
        for i in range(2, u_max):
            clauses.append((i, s_var[(i, 1)]))
            clauses.append((-s_var[(i - 1, 1)], s_var[(i, 1)]))
            for j in range(2, k_max + 1):
                clauses.append((i, -s_var[(i - 1, j - 1)], s_var[(i, j)]))
                clauses.append((-s_var[(i - 1, j)], s_var[(i, j)]))
            clauses.append((i, -s_var[(i - 1, k_max)]))
        clauses.append((u_max, -s_var[(u_max - 1, k_max)]))
        num_vars = next_var - 1

    return FiniteCnfEncoding(
        num_vars=num_vars,
        base_clauses=tuple(clauses),
        symmetry_clauses=(),
        symmetry_justification=(
            "No symmetry clauses added; base positive-integer k=3 finite-box CNF certified."
        ),
        encoding_bridge_note=(
            f"Bounded partial milestone (positive-integer k=3 finite box A <= {{1..{u_max}}}, "
            f"|A| >= {n_min}; NOT a complete open problem solve): variables 1..{u_max} select A; "
            "O(U^3) clauses forbid every dissociated positive triple (a+b != c) and Sinz "
            f"sequential-counter clauses enforce |A| >= {n_min} (omitted <= {k_max})."
        ),
    )


def validate_docker_host(host: str) -> str:
    lowered = host.strip().lower()
    allowed_docker = configured_docker_hosts() | {"local"}
    if lowered not in allowed_docker:
        raise ValueError(
            f"Host {host!r} is not an allowed execution host "
            f"(allowed: {sorted(allowed_docker)}; "
            f"set {DOCKER_HOSTS_ENV} for remote SSH Docker hosts)."
        )
    return lowered


def problem_work_slug(rank: int, problem_key: str) -> str:
    """Return canonical deterministic relative directory slug for a ranked problem."""
    safe = "".join(ch if ch.isalnum() or ch in {"_", "-"} else "_" for ch in problem_key)[:64]
    return f"r{rank:03d}_{safe}"


def verify_remote_container_cleaned(
    host: str,
    job_run_id: str,
    *,
    cleanup_timeout_seconds: float = 15.0,
) -> tuple[bool, str]:
    """Remove job container + run/input dirs and explicitly verify absence (fail-loud)."""
    clean_host = validate_docker_host(host)
    cid = f"erdos-pilot-{job_run_id}"
    if clean_host == "local":
        try:
            subprocess.run(
                ["docker", "rm", "-f", cid],
                capture_output=True,
                text=True,
                check=False,
                timeout=cleanup_timeout_seconds,
            )
            ps_proc = subprocess.run(
                ["docker", "ps", "-a", "-q", "--filter", f"name=^/{cid}$"],
                capture_output=True,
                text=True,
                check=False,
                timeout=cleanup_timeout_seconds,
            )
        except subprocess.TimeoutExpired:
            return False, f"local cleanup verification timed out for {cid}"
        if ps_proc.returncode != 0:
            return (
                False,
                f"local docker ps failed (rc={ps_proc.returncode}): {ps_proc.stderr.strip()[:120]}",
            )
        if ps_proc.stdout.strip():
            return False, f"local container {cid} still present after cleanup"
        return True, f"verified local container {cid} absent"

    q_cid = shlex.quote(cid)
    q_run = shlex.quote(job_run_id)
    remote_cmd = (
        f"docker rm -f {q_cid} >/dev/null 2>&1 || true; "
        f"rm -rf ~/erdos-pilot-runs/{q_run} ~/erdos-pilot-runs/{q_run}-input; "
        f'rem=$(docker ps -a -q --filter "name=^/{cid}$") || exit 4; '
        'if [ -n "$rem" ]; then echo "CONTAINER_PRESENT:$rem" >&2; exit 2; fi; '
        f"if [ -e ~/erdos-pilot-runs/{q_run} ] || [ -e ~/erdos-pilot-runs/{q_run}-input ]; "
        'then echo "RUN_DIR_PRESENT" >&2; exit 3; fi; '
        f"echo {_CLEANUP_VERIFIED_MARKER}"
    )
    try:
        proc = subprocess.run(
            ["ssh", clean_host, remote_cmd],
            capture_output=True,
            text=True,
            check=False,
            timeout=cleanup_timeout_seconds,
        )
    except subprocess.TimeoutExpired:
        return False, f"remote cleanup verification timed out on {clean_host} for {cid}"
    if proc.returncode != 0 or _CLEANUP_VERIFIED_MARKER not in proc.stdout:
        err = (proc.stderr or proc.stdout).strip()[:160]
        return (
            False,
            f"remote cleanup verification failed on {clean_host} (rc={proc.returncode}): {err}",
        )
    return True, f"verified {cid} and run/input dirs absent on {clean_host}"


def run_remote_launcher_bounded(
    cmd: list[str],
    *,
    host: str,
    job_run_id: str,
    timeout_seconds: float,
    cleanup_timeout_seconds: float = 15.0,
) -> tuple[int, str, str, bool, bool, str]:
    """Own the launcher process group and verify remote container/dir absence on timeout.

    Returns `(returncode, stdout, stderr, timed_out, cleanup_verified, cleanup_detail)`.
    """
    proc = subprocess.Popen(
        cmd,
        start_new_session=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    try:
        stdout, stderr = proc.communicate(timeout=timeout_seconds)
        return proc.returncode, stdout, stderr, False, True, "completed within deadline"
    except subprocess.TimeoutExpired:
        with contextlib.suppress(ProcessLookupError):
            os.killpg(proc.pid, signal.SIGKILL)
        proc.communicate()
        ok_clean, detail = verify_remote_container_cleaned(
            host,
            job_run_id,
            cleanup_timeout_seconds=cleanup_timeout_seconds,
        )
        return (124 if ok_clean else 125), "", "", True, ok_clean, detail
