"""Fail-closed compiler-verified StatementLock extractor for FormalConjectures `.lean` files.

Enforces a strict positive-whitelist prefix grammar while preserving verbatim upstream `module`
and `import` declarations (zero import substitution). Verifies standalone `Statement.lean`
compilation and a reproducible Lean 4.33.1 kernel `rfl` check (`OrigEquivCheck.lean`)
elaborated in the pinned upstream dependency environment (`/opt/formal-conjectures` for
`FormalConjecturesUtil` or `/opt/erdos-lean` for standalone Mathlib), retaining both
`OrigEquivCheck.lean` and a cryptographically bound `source_equivalence_receipt.json` beside
`lock.json` under an explicit bounded preparation `MonotonicBudget`.
"""

from __future__ import annotations

import hashlib
import re
import tempfile
from pathlib import Path

from erdos_verifier.lean_frontend_command import native_compile_command
from erdos_verifier.lock import compute_sha256, create_statement_lock
from erdos_verifier.runner import discover_lean_library_paths
from erdos_verifier.sat_verify import CommandRunner
from math_engine.brain.state import canonical_statement_sha256, lock_closure_sha256
from math_engine.catalog.models import CatalogId, PublicProblemProjection
from math_engine.encoders.env_closure import (
    DEFAULT_UPSTREAM_FC_ENV_DIR,
    compute_upstream_env_closure_sha256,
    discover_upstream_lean_library_paths,
    resolve_upstream_env_revision,
)
from math_engine.encoders.equiv_replay import run_structured_equiv_spec
from math_engine.encoders.fc_source import (
    StructuredEquivSpec,
    build_signature_equiv_spec,
    extract_statement_parts,
    mathlib_module_from_source_url,
)
from math_engine.encoders.models import (
    ENCODER_SCHEMA_VERSION,
    LeanLockBinding,
    SourceEquivalenceReceipt,
)
from math_engine.solvers.contracts import MonotonicBudget, make_deadline_command_runner

_FC_UPSTREAM_IMPORT_RE = re.compile(
    r"^(?:public\s+)?import\s+(?:FormalConjecturesUtil|FormalConjecturesForMathlib)\b"
)


def _resolve_upstream_env_dir(
    *,
    upstream_imports: tuple[str, ...],
    lean_base_dir: Path,
    upstream_env_dir: Path | None,
) -> tuple[Path | None, str]:
    needs_fc = any(_FC_UPSTREAM_IMPORT_RE.match(imp) is not None for imp in upstream_imports)
    if needs_fc:
        target = upstream_env_dir if upstream_env_dir is not None else DEFAULT_UPSTREAM_FC_ENV_DIR
        if not (target / ".lake" / "build" / "lib" / "lean").is_dir() or not (
            target / "lake-manifest.json"
        ).is_file():
            return (
                None,
                f"Pinned upstream FormalConjectures environment unavailable at {target}; "
                "refusing import substitution for EXACT_EQUIVALENT lock",
            )
        return target, "ok"
    return lean_base_dir, "ok"


def build_verified_formal_conjecture_lock(
    *,
    problem: PublicProblemProjection,
    lean_text: str,
    lock_dir: Path,
    lean_base_dir: Path = Path("/opt/erdos-lean"),
    upstream_env_dir: Path | None = None,
    max_iterations: int = 3,
    timeout_seconds: float = 30.0,
    budget: MonotonicBudget | None = None,
    run_cmd: CommandRunner | None = None,
    workspace_prefix_dir: Path | None = None,
    require_research_open: bool = True,
) -> tuple[LeanLockBinding | None, str]:
    """Compile-verify, kernel-equiv-check in verbatim upstream env, and retain full evidence.

    Runs under an explicit bounded preparation `MonotonicBudget` (separate from solve/replay
    budgets). Preserves verbatim upstream `module` and `import` declarations when checking kernel
    `rfl` equality between the original elaborated type and `_root_.canonicalProp`, and persists
    `Statement.lean`, `lock.json`, `OrigEquivCheck.lean`, and `source_equivalence_receipt.json`.
    """
    prep_budget = budget if budget is not None else MonotonicBudget.start(timeout_seconds)
    if problem.catalog_id is not CatalogId.FORMAL_CONJECTURES:
        return None, f"Unsupported catalog_id {problem.catalog_id.value!r} for FC lock builder"
    if not problem.lean_declaration:
        return None, "Missing lean_declaration on FormalConjectures record"
    actual_sha = hashlib.sha256(lean_text.encode("utf-8")).hexdigest()
    if actual_sha != problem.raw_body_sha256:
        return (
            None,
            f"Upstream raw_body_sha256 mismatch: expected {problem.raw_body_sha256[:16]} "
            f"got {actual_sha[:16]}",
        )

    extracted = extract_statement_parts(
        lean_text=lean_text,
        declaration=problem.lean_declaration,
        require_research_open=require_research_open,
    )
    if extracted.statement_source is None:
        return None, extracted.message
    stmt_src = extracted.statement_source
    verbatim_sig = extracted.verbatim_sig
    orig_lexical_lines = extracted.orig_lexical_lines
    upstream_imports = extracted.upstream_imports
    has_module = extracted.has_module
    universe_params = extracted.universe_params

    toolchain_path = lean_base_dir / "lean-toolchain"
    manifest_path = lean_base_dir / "lake-manifest.json"
    if not toolchain_path.is_file() or not manifest_path.is_file():
        return None, f"Lean base directory missing toolchain/manifest: {lean_base_dir}"

    resolved_up_env, env_msg = _resolve_upstream_env_dir(
        upstream_imports=upstream_imports,
        lean_base_dir=lean_base_dir,
        upstream_env_dir=upstream_env_dir,
    )
    if resolved_up_env is None:
        return None, env_msg

    # The downstream solver must use the same pinned imports as preparation.
    lean_base_dir = resolved_up_env
    toolchain_path = lean_base_dir / "lean-toolchain"
    manifest_path = lean_base_dir / "lake-manifest.json"
    if not toolchain_path.is_file():
        return None, f"Pinned upstream environment missing toolchain: {lean_base_dir}"

    if prep_budget.exhausted():
        return (
            None,
            f"Preparation wall budget {prep_budget.budget_seconds}s exhausted before compilation",
        )

    runner = (
        run_cmd
        if run_cmd is not None
        else make_deadline_command_runner(prep_budget.deadline_monotonic)
    )
    stmt_lib_dirs = discover_lean_library_paths(lean_base_dir)
    equiv_lib_dirs = discover_upstream_lean_library_paths(lean_base_dir, resolved_up_env)
    source_url = problem.lean_source_url or problem.source_url
    mathlib_mod = mathlib_module_from_source_url(source_url)
    if mathlib_mod is not None:
        equiv_spec = StructuredEquivSpec(
            kind="original_constant",
            upstream_module=mathlib_mod,
            declaration=problem.lean_declaration,
        )
        receipt_upstream_imports: tuple[str, ...] = (f"import {mathlib_mod}",)
    else:
        equiv_spec = StructuredEquivSpec(
            kind="signature_equiv",
            signature_spec=build_signature_equiv_spec(
                verbatim_sig=verbatim_sig,
                lexical_scope_lines=orig_lexical_lines,
                upstream_imports=upstream_imports,
                has_module_header=has_module,
                universe_params=universe_params,
            ),
        )
        receipt_upstream_imports = upstream_imports

    with tempfile.TemporaryDirectory(prefix="fc-lock-check-") as td:
        tmp_dir = Path(td)
        tmp_stmt = tmp_dir / "Statement.lean"
        tmp_stmt.write_text(stmt_src, encoding="utf-8")
        stmt_lp = ":".join(str(p) for p in (tmp_dir, *stmt_lib_dirs))
        res = runner(native_compile_command(
            tmp_stmt, module="Statement", role="statement", lean_path=stmt_lp,
            output=tmp_dir / "Statement.olean", core=True,
        ))
        if prep_budget.exhausted():
            return (
                None,
                f"Preparation wall budget {prep_budget.budget_seconds}s exhausted during "
                "Statement.lean compilation",
            )
        if res.exit_code != 0:
            err_tail = (res.stderr or res.stdout).strip().replace("\n", " ")[-500:]
            return None, f"Statement.lean failed Lean 4.33.1 elaboration: {err_tail}"

        equiv_lp = ":".join(str(p) for p in (tmp_dir, *equiv_lib_dirs))
        ok_eq, eq_detail = run_structured_equiv_spec(
            equiv_spec=equiv_spec,
            work_dir=tmp_dir,
            lean_path=equiv_lp,
            runner=runner,
        )
        if prep_budget.exhausted():
            return (
                None,
                f"Preparation wall budget {prep_budget.budget_seconds}s exhausted during "
                "original-environment equivalence check",
            )
        if not ok_eq:
            return None, f"Original-environment kernel equivalence check failed: {eq_detail}"

    lock_dir.mkdir(parents=True, exist_ok=True)
    retained_upstream = lock_dir / "UpstreamSource.lean"
    retained_upstream.write_text(lean_text, encoding="utf-8")
    stmt_file = lock_dir / "Statement.lean"
    stmt_file.write_text(stmt_src, encoding="utf-8")
    retained_spec = lock_dir / "OrigEquivSpec.json"
    retained_spec.write_text(equiv_spec.model_dump_json(indent=2) + "\n", encoding="utf-8")
    toolchain_str = toolchain_path.read_text(encoding="utf-8").strip()
    lock = create_statement_lock(
        root_dir=lock_dir,
        problem_id=problem.problem_key,
        variant=problem.lean_declaration,
        canonical_module="Statement",
        canonical_prop="canonicalProp",
        lean_toolchain=toolchain_str,
        lake_manifest_sha256=compute_sha256(manifest_path),
        relative_paths=("Statement.lean",),
        primary_source_url=source_url,
        primary_source_locator=problem.statement_locator or problem.source_id,
    )
    lock_path = lock_dir / "lock.json"
    lock_path.write_text(lock.model_dump_json(indent=2) + "\n", encoding="utf-8")
    lock_sha = compute_sha256(lock_path)
    prep_wall_ms = prep_budget.elapsed_ms()

    eq_receipt = SourceEquivalenceReceipt(
        schema_version=2,
        evidence_kind="kernel_upstream_env_rfl",
        problem_key=problem.problem_key,
        source_declaration=problem.lean_declaration,
        source_url=source_url,
        source_raw_body_sha256=problem.raw_body_sha256,
        encoder_id="formal_conjectures_encoder",
        encoder_version=ENCODER_SCHEMA_VERSION,
        upstream_has_module_header=has_module,
        upstream_imports=receipt_upstream_imports,
        upstream_env_dir=str(resolved_up_env),
        upstream_env_revision=resolve_upstream_env_revision(lean_base_dir, resolved_up_env),
        upstream_env_closure_sha256=compute_upstream_env_closure_sha256(
            lean_base_dir, resolved_up_env, upstream_imports=receipt_upstream_imports
        ),
        statement_lock_sha256=lock_sha,
        statement_file_sha256=canonical_statement_sha256(lock),
        lock_closure_sha256=lock_closure_sha256(lock),
        upstream_source_path=retained_upstream.name,
        equiv_check_spec_path=retained_spec.name,
        equiv_check_spec_sha256=compute_sha256(retained_spec),
        lean_toolchain=toolchain_str,
        prep_budget_seconds=prep_budget.budget_seconds,
        prep_wall_ms=prep_wall_ms,
    )
    receipt_path = lock_dir / "source_equivalence_receipt.json"
    receipt_path.write_text(eq_receipt.model_dump_json(indent=2) + "\n", encoding="utf-8")
    receipt_sha = compute_sha256(receipt_path)

    reported_root = workspace_prefix_dir if workspace_prefix_dir is not None else lock_dir
    reported_lock = reported_root / "lock.json"
    reported_receipt = reported_root / "source_equivalence_receipt.json"
    initial_proof = (
        "import Statement\n\n"
        "theorem target_proof : canonicalProp := by\n"
        "  rfl\n"
    )
    binding = LeanLockBinding(
        problem_key=problem.problem_key,
        lock_path=str(reported_lock),
        statement_root=str(reported_root),
        proof_module="RepairProof",
        proof_declaration="target_proof",
        initial_proof_source=initial_proof,
        source_raw_body_sha256=problem.raw_body_sha256,
        lock_sha256=lock_sha,
        source_declaration=problem.lean_declaration,
        source_equivalence_receipt_path=str(reported_receipt),
        source_equivalence_receipt_sha256=receipt_sha,
        prep_budget_seconds=prep_budget.budget_seconds,
        prep_wall_ms=prep_wall_ms,
        lean_base_dir=str(lean_base_dir),
        max_iterations=max_iterations,
    )
    return binding, "ok"
