"""Single canonical execution and replay boundary for structured source-equivalence checks."""

from __future__ import annotations

import secrets
import shutil
import tempfile
from pathlib import Path

from pydantic import ValidationError

from erdos_verifier.lean_frontend_command import (
    native_compile_command,
    native_signature_equiv_command,
)
from erdos_verifier.lean_frontend_models import SignatureEquivResult
from erdos_verifier.lean_owned_templates import (
    AST_BINDING_PASS_MARKER,
    EquivalenceTemplate,
    run_owned_lean_template,
)
from erdos_verifier.lock import compute_sha256
from erdos_verifier.models import StatementLock
from erdos_verifier.sat_verify import CommandRunner
from math_engine.encoders.env_closure import discover_upstream_lean_library_paths
from math_engine.encoders.fc_source import StructuredEquivSpec
from math_engine.solvers.contracts import MonotonicBudget, make_deadline_command_runner


def run_structured_equiv_spec(
    *,
    equiv_spec: StructuredEquivSpec,
    work_dir: Path,
    lean_path: str,
    runner: CommandRunner,
) -> tuple[bool, str]:
    """Execute one structured equivalence spec via the single native or owned-template owner."""
    if equiv_spec.kind == "original_constant":
        assert equiv_spec.upstream_module is not None
        assert equiv_spec.declaration is not None
        sentinel = f"EQUIV_SENTINEL_{secrets.token_hex(12)}"
        template = EquivalenceTemplate(
            imports=(equiv_spec.upstream_module, "Statement"),
            left=equiv_spec.declaration,
            right=f"_root_.{equiv_spec.canonical_name}",
            sentinel=sentinel,
            kind="original_type",
        )
        eq_res = run_owned_lean_template(
            template,
            module="OrigEquivCheck",
            directory=work_dir,
            lean_path=lean_path,
            runner=runner,
        )
        if (
            eq_res.exit_code != 0
            or AST_BINDING_PASS_MARKER not in eq_res.stdout
            or sentinel not in eq_res.stdout
        ):
            tail = (eq_res.stderr or eq_res.stdout).strip().replace("\n", " ")[-500:]
            return False, tail or f"exit_code={eq_res.exit_code}"
        return True, "ok"

    assert equiv_spec.signature_spec is not None
    spec_file = work_dir / "OrigEquivSpec.json"
    spec_file.write_text(
        equiv_spec.signature_spec.model_dump_json(indent=2) + "\n", encoding="utf-8"
    )
    eq_res = runner(
        native_signature_equiv_command(
            spec_file,
            module="OrigEquivCheck",
            lean_path=lean_path,
            local_imports=frozenset({"Statement"}),
        )
    )
    try:
        parsed = SignatureEquivResult.model_validate_json(eq_res.stdout.strip())
    except ValidationError:
        tail = (eq_res.stderr or eq_res.stdout).strip().replace("\n", " ")[-500:]
        return False, tail or f"Malformed signature equivalence output (exit={eq_res.exit_code})"
    if eq_res.exit_code != 0 or parsed.verdict != "equal":
        detail = "; ".join(
            [
                *parsed.errors,
                *(f"{rule}:{tok}" for rule, _, _, tok in parsed.findings),
                *(m.message for m in parsed.diagnostics if m.severity == "error"),
            ]
        )
        tail = detail or parsed.reason or (eq_res.stderr or eq_res.stdout).strip()
        return False, tail.replace("\n", " ")[-500:]
    return True, "ok"


def replay_source_equivalence_check(
    *,
    statement_root: Path,
    lock: StatementLock,
    equiv_spec: StructuredEquivSpec,
    lean_base_dir: Path,
    upstream_env_dir: Path,
    budget: MonotonicBudget,
    run_cmd: CommandRunner | None = None,
) -> tuple[bool, bool, str]:
    """Re-verify structured source equivalence in the pinned upstream Lean environment.

    Returns `(passed, timed_out, detail)` without resetting `budget`.
    """
    if budget.exhausted():
        return False, True, "Combined wall budget exhausted before source-equivalence replay"
    if not (lean_base_dir / "lean-toolchain").is_file() or not (
        upstream_env_dir / "lake-manifest.json"
    ).is_file():
        return False, False, f"Pinned upstream Lean environment unavailable ({upstream_env_dir})"
    runner = (
        run_cmd if run_cmd is not None else make_deadline_command_runner(budget.deadline_monotonic)
    )
    lib_dirs = discover_upstream_lean_library_paths(lean_base_dir, upstream_env_dir)
    with tempfile.TemporaryDirectory(prefix="fc-equiv-replay-") as td:
        tmp_dir = Path(td)
        lp = ":".join(str(p) for p in (tmp_dir, *lib_dirs))
        for entry in lock.statement_files:
            src = (statement_root / entry.path).resolve()
            dst = tmp_dir / entry.path
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
            mod_name = ".".join(Path(entry.path).with_suffix("").parts)
            olean = tmp_dir / Path(*mod_name.split(".")).with_suffix(".olean")
            if compute_sha256(dst) != entry.sha256:
                return False, False, f"Locked statement changed during copy: {entry.path}"
            res = runner(
                native_compile_command(
                    dst,
                    module=mod_name,
                    role="statement",
                    lean_path=lp,
                    output=olean,
                    core=True,
                    local_imports=frozenset(
                        ".".join(Path(item.path).with_suffix("").parts)
                        for item in lock.statement_files
                    ),
                )
            )
            if budget.exhausted():
                return False, True, "Wall budget exhausted compiling locked statement for equiv"
            if res.exit_code != 0:
                tail = (res.stderr or res.stdout).strip().replace("\n", " ")[:180]
                return False, False, f"Statement.lean failed during equivalence replay: {tail}"
        ok_eq, eq_detail = run_structured_equiv_spec(
            equiv_spec=equiv_spec,
            work_dir=tmp_dir,
            lean_path=lp,
            runner=runner,
        )
        if budget.exhausted():
            return False, True, "Wall budget exhausted during upstream equivalence replay"
        if not ok_eq:
            return False, False, f"Upstream equivalence replay failed: {eq_detail[:180]}"
    return True, False, "Upstream-environment Lean kernel equivalence check replayed cleanly"
