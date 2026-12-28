"""Sandboxed C++20 (-O3) search runner with digest-keyed binary cache & independent check."""

from __future__ import annotations

import hashlib
import os
import platform
import secrets
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import ClassVar, Literal

from pydantic import BaseModel, Field

from erdos_verifier.lock import compute_sha256
from math_engine.adapters.verifiers import preserve_exact_witness_receipt
from math_engine.catalog.models import SolverFamily
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.solvers.contracts import (
    MAX_CHILD_STREAM_BYTES,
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
from math_engine.telemetry import TraceCollector

DEFAULT_NATIVE_CPP = Path(__file__).resolve().parents[3] / "native" / "comb_search.cpp"
PINNED_CXX_FLAGS: tuple[str, ...] = ("-O3", "-std=c++20", "-Wall", "-Wextra", "-Werror")
MAX_STDOUT_BYTES = MAX_CHILD_STREAM_BYTES


class NativeSearchSpec(BaseModel):
    """Typed parameters for the sandboxed C++20 combinatorial search kernel."""

    model_config = STRICT_CONFIG

    mode: Literal["monotone_ap_perm", "magma_search", "magma_ast"]
    arg1: int = Field(ge=2, le=64)
    arg2: str = Field(min_length=1)
    arg3: str | None = None
    max_nodes: int = Field(ge=1, default=2_000_000)


class NativeWitnessPayload(BaseModel):
    """Strictly parsed JSON emitted by the untrusted C++20 binary."""

    model_config = STRICT_CONFIG

    mode: Literal["monotone_ap_perm", "magma_search", "magma_ast"]
    n: int = Field(ge=2)
    found: bool
    nodes: int = Field(ge=0)
    k: int | None = None
    law_mode: str | None = None
    lhs_expr: str | None = None
    rhs_expr: str | None = None
    permutation: tuple[int, ...] = ()
    table: tuple[int, ...] = ()


@dataclass(frozen=True)
class _MagmaNode:
    var_idx: int | None
    left: _MagmaNode | None = None
    right: _MagmaNode | None = None


def _eval_magma_node(
    node: _MagmaNode, table: tuple[int, ...], n: int, vals: tuple[int, ...]
) -> int:
    if node.var_idx is not None:
        return vals[node.var_idx]
    assert node.left is not None and node.right is not None
    a = _eval_magma_node(node.left, table, n, vals)
    b = _eval_magma_node(node.right, table, n, vals)
    return table[a * n + b]


def _parse_magma_term(expr: str) -> _MagmaNode:
    tokens = [ch for ch in expr if not ch.isspace()]
    pos = 0

    def _parse_expr() -> _MagmaNode:
        nonlocal pos
        lhs = _parse_atom()
        while pos < len(tokens) and tokens[pos] == "*":
            pos += 1
            rhs = _parse_atom()
            lhs = _MagmaNode(var_idx=None, left=lhs, right=rhs)
        return lhs

    def _parse_atom() -> _MagmaNode:
        nonlocal pos
        if pos >= len(tokens):
            raise ValueError(f"Unexpected end of magma expression: {expr!r}")
        ch = tokens[pos]
        pos += 1
        if ch == "(":
            inner = _parse_expr()
            if pos >= len(tokens) or tokens[pos] != ")":
                raise ValueError(f"Missing ')' in magma expression: {expr!r}")
            pos += 1
            return inner
        var_map = {"x": 0, "y": 1, "z": 2, "w": 3}
        if ch not in var_map:
            raise ValueError(f"Unexpected symbol {ch!r} in magma expression: {expr!r}")
        return _MagmaNode(var_idx=var_map[ch])

    root = _parse_expr()
    if pos != len(tokens):
        raise ValueError(f"Trailing tokens in magma expression: {expr!r}")
    return root


def _term_max_var(node: _MagmaNode) -> int:
    if node.var_idx is not None:
        return node.var_idx + 1
    assert node.left is not None and node.right is not None
    return max(_term_max_var(node.left), _term_max_var(node.right))


def _holds_magma_equation(table: tuple[int, ...], n: int, eq_str: str) -> bool:
    parts = eq_str.split("=")
    if len(parts) != 2:
        raise ValueError(f"Magma equation must have exactly one '=': {eq_str!r}")
    lhs = _parse_magma_term(parts[0])
    rhs = _parse_magma_term(parts[1])
    max_var = max(_term_max_var(lhs), _term_max_var(rhs))
    lim_y = n if max_var >= 2 else 1
    lim_z = n if max_var >= 3 else 1
    lim_w = n if max_var >= 4 else 1
    for x in range(n):
        for y in range(lim_y):
            for z in range(lim_z):
                for w in range(lim_w):
                    vals = (x, y, z, w)
                    if _eval_magma_node(lhs, table, n, vals) != _eval_magma_node(
                        rhs, table, n, vals
                    ):
                        return False
    return True


def verify_magma_ast_witness(
    table: tuple[int, ...], n: int, lhs_expr: str, rhs_expr: str
) -> tuple[bool, str]:
    """Independently verify a finite magma table satisfies `lhs_expr` and falsifies `rhs_expr`."""
    if len(table) != n * n or any(v < 0 or v >= n for v in table):
        return False, f"Invalid {n}x{n} magma table"
    if not _holds_magma_equation(table, n, lhs_expr):
        return False, f"Magma fails LHS law {lhs_expr!r}"
    if _holds_magma_equation(table, n, rhs_expr):
        return False, f"Magma also satisfies RHS law {rhs_expr!r} (no separation witness)"
    return True, f"Independently verified {n}x{n} magma separating {lhs_expr!r} from {rhs_expr!r}"


def verify_ap_free_permutation(perm: tuple[int, ...], n: int, k: int) -> tuple[bool, str]:
    """Independently verify `perm` is a bijection on {0..n-1} avoiding monotone k-APs."""
    if len(perm) != n or set(perm) != set(range(n)):
        return False, f"Invalid permutation of {{0..{n - 1}}}: len={len(perm)}"
    pos = {val: idx for idx, val in enumerate(perm)}
    for start in range(n):
        max_step = (n - 1 - start) // (k - 1)
        for step in range(1, max_step + 1):
            seq_pos = [pos[start + t * step] for t in range(k)]
            if all(seq_pos[i] < seq_pos[i + 1] for i in range(k - 1)) or all(
                seq_pos[i] > seq_pos[i + 1] for i in range(k - 1)
            ):
                return False, f"Monotone {k}-AP found starting at {start} step {step}"
    return True, f"Independently verified monotone-{k}-AP-free permutation of length {n}"


def _check_magma_lhs_and_rhs(
    table: tuple[int, ...], n: int, law_mode: str
) -> tuple[bool, str]:
    def op(a: int, b: int) -> int:
        return table[a * n + b]

    if law_mode == "non_assoc_comm":
        lhs_ok = all(op(x, x) == x for x in range(n)) and all(
            op(x, y) == op(y, x) for x in range(n) for y in range(x + 1, n)
        )
        rhs_viol = next(
            (
                f"triple ({x},{y},{z})"
                for x in range(n)
                for y in range(n)
                for z in range(n)
                if op(op(x, y), z) != op(x, op(y, z))
            ),
            None,
        )
    elif law_mode == "eq65_not_eq359":
        lhs_ok = all(op(y, op(x, op(y, x))) == x for x in range(n) for y in range(n))
        rhs_viol = next(
            (f"x={x}" for x in range(n) if op(op(x, x), x) != op(x, x)),
            None,
        )
    else:
        return False, f"Unknown magma law_mode {law_mode!r}"

    if not lhs_ok:
        return False, f"LHS law failed for {law_mode}"
    if rhs_viol is not None:
        return True, f"Verified {n}x{n} magma separating {law_mode} at {rhs_viol}"
    return False, f"Magma satisfies RHS law for {law_mode} (no separation witness)"


def verify_magma_table_witness(
    table: tuple[int, ...], n: int, law_mode: str
) -> tuple[bool, str]:
    """Independently verify a finite magma Cayley table separates the target equational laws."""
    if len(table) != n * n or any(v < 0 or v >= n for v in table):
        return False, f"Invalid {n}x{n} magma table"
    return _check_magma_lhs_and_rhs(table, n, law_mode)


def verify_witness_matches_spec(
    loaded: NativeWitnessPayload,
    spec: NativeSearchSpec,
) -> tuple[bool, str]:
    """Bind producer witness parameters strictly to the requested NativeSearchSpec before verify."""
    if loaded.mode != spec.mode or loaded.n != spec.arg1:
        return (
            False,
            f"Producer witness (mode={loaded.mode}, n={loaded.n}) does not match requested "
            f"(mode={spec.mode}, n={spec.arg1})",
        )
    if loaded.mode == "monotone_ap_perm":
        req_k = int(spec.arg2)
        if loaded.k != req_k:
            return False, f"Producer witness k={loaded.k} does not match requested k={req_k}"
        return verify_ap_free_permutation(loaded.permutation, loaded.n, req_k)
    if loaded.mode == "magma_search":
        if loaded.law_mode != spec.arg2:
            return (
                False,
                f"Producer witness law_mode={loaded.law_mode!r} != requested {spec.arg2!r}",
            )
        return verify_magma_table_witness(loaded.table, loaded.n, spec.arg2)
    if loaded.lhs_expr != spec.arg2 or loaded.rhs_expr != spec.arg3 or spec.arg3 is None:
        return (
            False,
            f"Producer witness equations ({loaded.lhs_expr!r}, {loaded.rhs_expr!r}) "
            f"do not match requested ({spec.arg2!r}, {spec.arg3!r})",
        )
    return verify_magma_ast_witness(loaded.table, loaded.n, spec.arg2, spec.arg3)


def _compute_compile_cache_key(
    source_sha256: str, cxx_bin: str, image_digest: str | None
) -> str:
    raw = "|".join(
        [
            source_sha256,
            cxx_bin,
            " ".join(PINNED_CXX_FLAGS),
            image_digest or "no-image-digest",
            platform.machine(),
        ]
    )
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()[:32]


def _default_binary_cache_dir() -> Path:
    env_dir = os.environ.get("ERDOS_CPP_CACHE_DIR")
    if env_dir:
        return Path(env_dir)
    return Path(tempfile.gettempdir()) / "erdos-cpp-cache"


class NativeCppSolverPlugin:
    """Sandboxed C++20 -O3 search runner with digest-verified binary cache & spec-bound check."""

    payload_model: ClassVar[type[BaseModel]] = NativeSearchSpec

    def __init__(
        self,
        *,
        source_path: Path = DEFAULT_NATIVE_CPP,
        cxx_bin: str = "g++",
        cache_dir: Path | None = None,
    ) -> None:
        self._source_path, self._cxx_bin, self._cache_dir = source_path, cxx_bin, cache_dir

    @property
    def spec(self) -> SolverSpec:
        return SolverSpec(
            solver_id="native_cpp_combinatorial",
            family=SolverFamily.FINITE_COUNTEREXAMPLE,
            capability=SolverCapability.SCREENER,
            native_tools=("g++",),
            description=(
                "Compiles (with digest-keyed binary cache) and runs pinned C++20 -O3 search "
                "kernels under shared wall/RLIMIT_AS/killpg caps with spec-bound verification."
            ),
        )

    def _get_or_compile_binary(
        self,
        *,
        source_sha256: str,
        image_digest: str | None,
        budget: MonotonicBudget,
        max_memory_mb: int,
    ) -> tuple[int, Path | None, str, bool, bytes]:
        cache_root = self._cache_dir if self._cache_dir is not None else _default_binary_cache_dir()
        key = _compute_compile_cache_key(source_sha256, self._cxx_bin, image_digest)
        entry_dir = cache_root / key
        bin_path = entry_dir / "comb_search"
        sha_path = entry_dir / "comb_search.sha256"
        if bin_path.is_file() and sha_path.is_file():
            expected_sha = sha_path.read_text(encoding="utf-8").strip()
            actual_sha = compute_sha256(bin_path)
            if expected_sha == actual_sha:
                return 0, bin_path, actual_sha, True, b""

        entry_dir.mkdir(parents=True, exist_ok=True)
        tmp_bin = entry_dir / f".comb_search.{secrets.token_hex(6)}.tmp"
        comp_rc, _comp_out, comp_err = run_process_group_bounded(
            [
                self._cxx_bin,
                *PINNED_CXX_FLAGS,
                str(self._source_path),
                "-o",
                str(tmp_bin),
            ],
            timeout_seconds=budget.remaining(),
            max_memory_mb=max_memory_mb,
        )
        if comp_rc != 0 or not tmp_bin.is_file():
            tmp_bin.unlink(missing_ok=True)
            return comp_rc, None, "", False, comp_err
        bin_sha = compute_sha256(tmp_bin)
        tmp_sha = entry_dir / f".comb_search.{secrets.token_hex(6)}.sha"
        tmp_sha.write_text(bin_sha + "\n", encoding="utf-8")
        os.replace(tmp_bin, bin_path)
        os.replace(tmp_sha, sha_path)
        return 0, bin_path, bin_sha, False, b""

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
        work.mkdir(parents=True, exist_ok=True)
        payload_sha = compute_payload_sha256(req.payload_json)
        (work / "solver_input_payload.json").write_text(req.payload_json, encoding="utf-8")
        with tracer.span("parse_native_spec"):
            search_spec = NativeSearchSpec.model_validate_json(req.payload_json)

        if not self._source_path.is_file():
            return SolverResult(
                solver_id=self.spec.solver_id,
                family=self.spec.family,
                capability=self.spec.capability,
                problem_key=req.problem_key,
                run_id=req.run_id,
                head_sha=req.head_sha,
                payload_sha256=payload_sha,
                outcome=SolverOutcomeStatus.ERROR,
                claim_scope=ClaimScope.DISCOVERY,
                producer_claimed_hit=False,
                independently_verified=False,
                artifact_hashes={"payload_sha256": payload_sha},
                detail=f"Native C++20 source missing: {self._source_path}",
                trace=tracer.summarize(),
            )

        src_sha = compute_sha256(self._source_path)
        hashes: dict[str, str] = {
            "payload_sha256": payload_sha,
            "cpp_source_sha256": src_sha,
            "cxx_flags": " ".join(PINNED_CXX_FLAGS),
        }
        img_digest = os.environ.get("ERDOS_IMAGE_DIGEST")
        if img_digest is not None:
            hashes["image_digest"] = img_digest

        with tracer.span("compile_cpp20"):
            comp_rc, bin_path, bin_sha, cache_hit, comp_err = self._get_or_compile_binary(
                source_sha256=src_sha,
                image_digest=img_digest,
                budget=active_budget,
                max_memory_mb=req.max_memory_mb,
            )
        hashes["compile_cache_hit"] = "true" if cache_hit else "false"
        if comp_rc == 124:
            return SolverResult(
                solver_id=self.spec.solver_id,
                family=self.spec.family,
                capability=self.spec.capability,
                problem_key=req.problem_key,
                run_id=req.run_id,
                head_sha=req.head_sha,
                payload_sha256=payload_sha,
                outcome=SolverOutcomeStatus.TIMEOUT,
                claim_scope=ClaimScope.DISCOVERY,
                producer_claimed_hit=False,
                independently_verified=False,
                artifact_hashes=hashes,
                detail=f"C++20 compile timed out within {active_budget.budget_seconds}s budget",
                trace=tracer.summarize(budget_exhausted=True),
            )
        if comp_rc != 0 or bin_path is None:
            return SolverResult(
                solver_id=self.spec.solver_id,
                family=self.spec.family,
                capability=self.spec.capability,
                problem_key=req.problem_key,
                run_id=req.run_id,
                head_sha=req.head_sha,
                payload_sha256=payload_sha,
                outcome=SolverOutcomeStatus.ERROR,
                claim_scope=ClaimScope.DISCOVERY,
                producer_claimed_hit=False,
                independently_verified=False,
                artifact_hashes=hashes,
                detail=f"C++20 compile failed (exit {comp_rc}): "
                f"{comp_err.decode('utf-8', errors='replace')[:200]}",
                trace=tracer.summarize(),
            )
        hashes["cpp_binary_sha256"] = bin_sha

        run_argv = [str(bin_path), search_spec.mode, str(search_spec.arg1), search_spec.arg2]
        if search_spec.arg3 is not None:
            run_argv.append(search_spec.arg3)
        run_argv.append(str(search_spec.max_nodes))
        with tracer.span("run_cpp20_search"):
            run_rc, run_out, run_err = run_process_group_bounded(
                run_argv,
                timeout_seconds=active_budget.remaining(),
                max_memory_mb=req.max_memory_mb,
            )

        if run_rc == 124:
            return SolverResult(
                solver_id=self.spec.solver_id,
                family=self.spec.family,
                capability=self.spec.capability,
                problem_key=req.problem_key,
                run_id=req.run_id,
                head_sha=req.head_sha,
                payload_sha256=payload_sha,
                outcome=SolverOutcomeStatus.TIMEOUT,
                claim_scope=ClaimScope.DISCOVERY,
                producer_claimed_hit=False,
                independently_verified=False,
                artifact_hashes=hashes,
                detail=f"Native C++20 kernel timed out after {active_budget.budget_seconds}s",
                trace=tracer.summarize(budget_exhausted=True),
            )
        if run_rc != 0:
            return SolverResult(
                solver_id=self.spec.solver_id,
                family=self.spec.family,
                capability=self.spec.capability,
                problem_key=req.problem_key,
                run_id=req.run_id,
                head_sha=req.head_sha,
                payload_sha256=payload_sha,
                outcome=SolverOutcomeStatus.ERROR,
                claim_scope=ClaimScope.DISCOVERY,
                producer_claimed_hit=False,
                independently_verified=False,
                artifact_hashes=hashes,
                detail=(
                    f"Native C++20 kernel failed (exit={run_rc}, bytes={len(run_out)}): "
                    f"{run_err.decode('utf-8', errors='replace')[:160]}"
                ),
                trace=tracer.summarize(),
            )

        witness = NativeWitnessPayload.model_validate_json(run_out.decode("utf-8"))
        if not witness.found:
            return SolverResult(
                solver_id=self.spec.solver_id,
                family=self.spec.family,
                capability=self.spec.capability,
                problem_key=req.problem_key,
                run_id=req.run_id,
                head_sha=req.head_sha,
                payload_sha256=payload_sha,
                outcome=SolverOutcomeStatus.DISPATCHED_INCONCLUSIVE,
                claim_scope=ClaimScope.DISCOVERY,
                producer_claimed_hit=False,
                independently_verified=False,
                artifact_hashes=hashes,
                detail=(
                    f"Native C++20 {witness.mode} found no witness within {witness.nodes} nodes"
                ),
                trace=tracer.summarize(),
            )

        witness_path = work / "native_witness.json"
        witness_path.write_text(witness.model_dump_json(indent=2) + "\n", encoding="utf-8")
        hashes["witness_sha256"] = compute_sha256(witness_path)
        receipt_path = work / "native_verified_receipt.json"

        def _independent_check(path: Path) -> tuple[bool, str]:
            loaded = NativeWitnessPayload.model_validate_json(path.read_text(encoding="utf-8"))
            return verify_witness_matches_spec(loaded, search_spec)

        with tracer.span("independent_witness_verify"):
            preserved = preserve_exact_witness_receipt(
                run_id=req.run_id,
                head_sha=req.head_sha,
                problem_id=req.problem_key,
                artifact_path=witness_path,
                independent_verifier=_independent_check,
                out_receipt_path=receipt_path,
            )

        if active_budget.exhausted():
            return SolverResult(
                solver_id=self.spec.solver_id,
                family=self.spec.family,
                capability=self.spec.capability,
                problem_key=req.problem_key,
                run_id=req.run_id,
                head_sha=req.head_sha,
                payload_sha256=payload_sha,
                outcome=SolverOutcomeStatus.TIMEOUT,
                claim_scope=ClaimScope.DISCOVERY,
                producer_claimed_hit=True,
                independently_verified=False,
                artifact_hashes=hashes,
                detail=(
                    f"Native witness verification exceeded outer budget "
                    f"{active_budget.budget_seconds}s"
                ),
                trace=tracer.summarize(budget_exhausted=True),
            )
        if not preserved.verified:
            return SolverResult(
                solver_id=self.spec.solver_id,
                family=self.spec.family,
                capability=self.spec.capability,
                problem_key=req.problem_key,
                run_id=req.run_id,
                head_sha=req.head_sha,
                payload_sha256=payload_sha,
                outcome=SolverOutcomeStatus.REJECTED,
                claim_scope=ClaimScope.DISCOVERY,
                producer_claimed_hit=True,
                independently_verified=False,
                artifact_hashes=hashes,
                detail=f"Native witness rejected by independent check: {preserved.detail}",
                trace=tracer.summarize(),
            )
        return SolverResult(
            solver_id=self.spec.solver_id,
            family=self.spec.family,
            capability=self.spec.capability,
            problem_key=req.problem_key,
            run_id=req.run_id,
            head_sha=req.head_sha,
            payload_sha256=payload_sha,
            outcome=SolverOutcomeStatus.VERIFIED,
            claim_scope=ClaimScope.FINITE_WITNESS,
            producer_claimed_hit=True,
            independently_verified=True,
            verified_receipt_path=str(receipt_path),
            receipt_sha256=compute_sha256(receipt_path),
            artifact_hashes=hashes,
            detail=f"{preserved.detail} (nodes={witness.nodes})",
            trace=tracer.summarize(),
        )
