"""Independent second-kernel Lean 4 verifier adapter (`lean4export` + `nanoda_bin`)."""

from __future__ import annotations

import hashlib
import json
import shutil
from collections.abc import Callable
from pathlib import Path

from pydantic import BaseModel, Field

from erdos_verifier.lock import compute_sha256
from erdos_verifier.ndjson_cert import ALLOWED_EXPORT_AXIOMS
from erdos_verifier.runner import discover_lean_library_paths
from erdos_verifier.sat_verify import CommandRunner
from math_engine.brain.state import SecondKernelStatus
from math_engine.exec_core.contracts import STRICT_CONFIG

WhichFn = Callable[[str], str | None]


class SecondKernelOutcome(BaseModel):
    """Structured second-kernel verification result with retained artifact and binary hashes."""

    model_config = STRICT_CONFIG

    status: SecondKernelStatus
    detail: str = Field(min_length=1)
    exporter_binary_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    kernel_binary_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    export_ndjson_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    config_json_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    kernel_stdout_sha256: str | None = Field(default=None, pattern=r"^[0-9a-f]{64}$")
    retained_artifact_dir: str | None = None


def merge_lean_library_paths(
    lean_base_dir: Path, extra_lib_dirs: tuple[Path, ...] = ()
) -> tuple[Path, ...]:
    """Discover `.olean` library dirs for `lean_base_dir` plus optional pinned extra roots."""
    merged: list[Path] = list(discover_lean_library_paths(lean_base_dir))
    for extra_root in extra_lib_dirs:
        for path in discover_lean_library_paths(extra_root):
            if path not in merged:
                merged.append(path)
    return tuple(merged)


def _hash_binary(path_str: str | None) -> str | None:
    if path_str is None:
        return None
    p = Path(path_str)
    if p.is_file():
        return compute_sha256(p)
    return None


def run_nanoda_second_kernel(
    *,
    target_module: str,
    target_decl: str,
    lean_path_value: str,
    work_dir: Path,
    run_cmd: CommandRunner,
    which_fn: WhichFn = shutil.which,
    retain_dir: Path | None = None,
) -> SecondKernelOutcome:
    """Export `target_decl` via `lean4export` and independently type-check via `nanoda_bin`.

    When `retain_dir` is provided, retains `export.ndjson`, `nanoda_config.json`,
    `lean4export.stderr.txt`, `nanoda.stdout.txt`, and `nanoda.stderr.txt` on disk and
    records SHA-256 digests of the binaries, exported NDJSON, config JSON, and kernel stdout.
    """
    exporter = which_fn("lean4export")
    nanoda = which_fn("nanoda_bin")
    exporter_sha = _hash_binary(exporter)
    nanoda_sha = _hash_binary(nanoda)
    if exporter is None or nanoda is None:
        return SecondKernelOutcome(
            status="UNSUPPORTED",
            detail=(
                f"Second-kernel binaries unavailable (lean4export={exporter is not None}, "
                f"nanoda_bin={nanoda is not None})"
            ),
            exporter_binary_sha256=exporter_sha,
            kernel_binary_sha256=nanoda_sha,
        )

    out_dir = retain_dir if retain_dir is not None else work_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    retained_label = retain_dir.name if retain_dir is not None else None

    export_res = run_cmd(
        [
            "env",
            f"LEAN_PATH={lean_path_value}",
            exporter,
            target_module,
            "--",
            target_decl,
        ]
    )
    (out_dir / "lean4export.stderr.txt").write_text(export_res.stderr, encoding="utf-8")
    if export_res.exit_code == 124:
        return SecondKernelOutcome(
            status="TIMEOUT",
            detail=f"lean4export timed out exporting {target_module}.{target_decl}",
            exporter_binary_sha256=exporter_sha,
            kernel_binary_sha256=nanoda_sha,
            retained_artifact_dir=retained_label,
        )
    if export_res.exit_code != 0 or not export_res.stdout.strip():
        err = (export_res.stderr or export_res.stdout).strip()[:240]
        return SecondKernelOutcome(
            status="INFRA_ERROR",
            detail=f"lean4export failed (exit {export_res.exit_code}) for {target_decl}: {err}",
            exporter_binary_sha256=exporter_sha,
            kernel_binary_sha256=nanoda_sha,
            retained_artifact_dir=retained_label,
        )

    export_path = out_dir / f"{target_module}.ndjson"
    export_path.write_text(export_res.stdout, encoding="utf-8")
    return check_ndjson_with_nanoda(
        export_path=export_path,
        work_dir=out_dir,
        run_cmd=run_cmd,
        nanoda_bin=nanoda,
        target_label=target_decl,
        exporter_binary_sha256=exporter_sha,
        retained_artifact_dir=retained_label,
    )


def check_ndjson_with_nanoda(
    *,
    export_path: Path,
    work_dir: Path,
    run_cmd: CommandRunner,
    nanoda_bin: str = "nanoda_bin",
    target_label: str = "_erdos_verifier_target",
    exporter_binary_sha256: str | None = None,
    retained_artifact_dir: str | None = None,
) -> SecondKernelOutcome:
    """Run `nanoda_bin` on an NDJSON export file with strictly permitted standard axioms."""
    work_dir.mkdir(parents=True, exist_ok=True)
    config = {
        "export_file_path": str(export_path),
        "use_stdin": False,
        "permitted_axioms": list(ALLOWED_EXPORT_AXIOMS),
        "unpermitted_axiom_hard_error": False,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
    }
    config_path = work_dir / "nanoda_config.json"
    config_path.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")

    export_sha = compute_sha256(export_path) if export_path.is_file() else None
    config_sha = compute_sha256(config_path)
    kernel_sha = _hash_binary(nanoda_bin)

    check_res = run_cmd([nanoda_bin, str(config_path)])
    (work_dir / "nanoda.stdout.txt").write_text(check_res.stdout, encoding="utf-8")
    (work_dir / "nanoda.stderr.txt").write_text(check_res.stderr, encoding="utf-8")
    stdout_sha = hashlib.sha256(check_res.stdout.encode("utf-8")).hexdigest()

    if check_res.exit_code == 124:
        return SecondKernelOutcome(
            status="TIMEOUT",
            detail=f"nanoda_bin timed out checking {target_label}",
            exporter_binary_sha256=exporter_binary_sha256,
            kernel_binary_sha256=kernel_sha,
            export_ndjson_sha256=export_sha,
            config_json_sha256=config_sha,
            kernel_stdout_sha256=stdout_sha,
            retained_artifact_dir=retained_artifact_dir,
        )
    if check_res.exit_code == 0:
        size = export_path.stat().st_size
        return SecondKernelOutcome(
            status="PASS",
            detail=f"nanoda_bin independently verified {target_label} ({size} bytes NDJSON)",
            exporter_binary_sha256=exporter_binary_sha256,
            kernel_binary_sha256=kernel_sha,
            export_ndjson_sha256=export_sha,
            config_json_sha256=config_sha,
            kernel_stdout_sha256=stdout_sha,
            retained_artifact_dir=retained_artifact_dir,
        )
    err = (check_res.stderr or check_res.stdout).strip()[:240]
    return SecondKernelOutcome(
        status="REJECT",
        detail=f"nanoda_bin rejected {target_label} (exit {check_res.exit_code}): {err}",
        exporter_binary_sha256=exporter_binary_sha256,
        kernel_binary_sha256=kernel_sha,
        export_ndjson_sha256=export_sha,
        config_json_sha256=config_sha,
        kernel_stdout_sha256=stdout_sha,
        retained_artifact_dir=retained_artifact_dir,
    )
