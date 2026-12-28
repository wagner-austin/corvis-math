"""Host-side `nanoda_bin` execution over single-read NDJSON export bytes."""

from __future__ import annotations

import ast
import importlib.util
import json
import secrets
import shlex
import shutil
import subprocess
import tempfile
from pathlib import Path
from typing import Final

from scripts.host_lean_driver import ensure_src_on_path
from scripts.host_stmt_ref import (
    HostVerificationError,
    require_pinned_digest,
    resolve_expected_nanoda_sha256,
    resolve_pinned_local_binary,
)
from scripts.run_in_container import SSH_KEEPALIVE_ARGS

_ALLOWED_NANODA_AXIOMS: Final[list[str]] = ["propext", "Classical.choice", "Quot.sound"]
_REPO_ROOT: Final[Path] = Path(__file__).resolve().parent.parent

__all__ = ["load_claim_markers", "run_host_nanoda_check"]


def _read_enum_literal_from_source(py_path: Path, class_name: str, member_name: str) -> str:
    """Read a string enum value from its canonical source file via stdlib AST (zero fallback)."""
    if py_path.is_symlink() or not py_path.is_file():
        raise HostVerificationError(f"Canonical enum source missing: {py_path}")
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    for node in tree.body:
        if isinstance(node, ast.ClassDef) and node.name == class_name:
            for stmt in node.body:
                if (
                    isinstance(stmt, ast.Assign)
                    and len(stmt.targets) == 1
                    and isinstance(stmt.targets[0], ast.Name)
                    and stmt.targets[0].id == member_name
                    and isinstance(stmt.value, ast.Constant)
                    and isinstance(stmt.value.value, str)
                ):
                    return stmt.value.value
    raise HostVerificationError(
        f"Canonical enum member {class_name}.{member_name} not found in {py_path}"
    )


def load_claim_markers(repo_root: Path = _REPO_ROOT) -> tuple[str, str, str]:
    """Load exact Mode/StopCode/OutcomeClass markers from src (fails loud if missing)."""
    ensure_src_on_path(repo_root)
    if importlib.util.find_spec("pydantic") is not None:
        from math_engine.exec_core.contracts import Mode, StopCode
        from math_engine.scorecard_models import OutcomeClass

        return (
            Mode.COMPLETE.value,
            StopCode.GOAL_VERIFIED.value,
            OutcomeClass.COMPLETE_THEOREM.value,
        )
    contracts_py = repo_root / "src" / "math_engine" / "exec_core" / "contracts.py"
    scorecard_py = repo_root / "src" / "math_engine" / "scorecard_models.py"
    return (
        _read_enum_literal_from_source(contracts_py, "Mode", "COMPLETE"),
        _read_enum_literal_from_source(contracts_py, "StopCode", "GOAL_VERIFIED"),
        _read_enum_literal_from_source(scorecard_py, "OutcomeClass", "COMPLETE_THEOREM"),
    )


def _host_nanoda_config_json() -> str:
    return (
        json.dumps(
            {
                "use_stdin": True,
                "permitted_axioms": _ALLOWED_NANODA_AXIOMS,
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
                "print_success_message": True,
            },
            indent=2,
        )
        + "\n"
    )


def _check_nanoda_process_result(proc: subprocess.CompletedProcess[bytes], *, context: str) -> str:
    stdout = proc.stdout.decode("utf-8", errors="replace")
    stderr = proc.stderr.decode("utf-8", errors="replace")
    if proc.returncode != 0 or "no typechecker errors" not in stdout:
        detail = (stderr or stdout).strip()[:280]
        raise HostVerificationError(
            f"Host nanoda_bin rejected certificate ({context}, rc={proc.returncode}): {detail}"
        )
    return stdout.strip()


def run_host_nanoda_check(
    export_bytes: bytes, *, host: str, image_ref: str | None, timeout_seconds: int = 120
) -> str:
    """Run kernel-only `nanoda_bin` over single-read bytes locally (pinned) or in container."""
    if not export_bytes.strip():
        raise HostVerificationError("Empty export certificate passed to host nanoda_bin")
    cfg_text = _host_nanoda_config_json()

    local_nanoda = (
        resolve_pinned_local_binary("nanoda_bin", resolve_expected_nanoda_sha256(image_ref))
        if host == "local" and shutil.which("nanoda_bin") is not None
        else None
    )
    if local_nanoda is not None:
        with tempfile.TemporaryDirectory(prefix="corvis-host-nanoda-") as td:
            cfg_path = Path(td) / "nanoda_config.json"
            cfg_path.write_text(cfg_text, encoding="utf-8")
            proc = subprocess.run(
                [local_nanoda, str(cfg_path)],
                input=export_bytes,
                capture_output=True,
                timeout=timeout_seconds,
                check=False,
            )
        return _check_nanoda_process_result(proc, context="local-nanoda")

    pinned = require_pinned_digest(image_ref, purpose="Host nanoda container")
    if host == "local":
        with tempfile.TemporaryDirectory(prefix="corvis-host-nanoda-") as td:
            cfg_dir = Path(td)
            (cfg_dir / "nanoda_config.json").write_text(cfg_text, encoding="utf-8")
            cmd = [
                "docker", "run", "--rm", "-i", "--init", "--label", "io.corvis.fleet.probe=session",
                "--cap-drop=ALL", "--security-opt=no-new-privileges", "--network=none",
                "--read-only", "--pids-limit=64", "--cpus=2", "--memory=4g", "--memory-swap=4g",
                "-v", f"{cfg_dir}:/cert_cfg:ro", "--entrypoint", "/usr/local/bin/nanoda_bin",
                pinned, "/cert_cfg/nanoda_config.json",
            ]
            proc = subprocess.run(
                cmd, input=export_bytes, capture_output=True, timeout=timeout_seconds, check=False
            )
        return _check_nanoda_process_result(proc, context="local-docker-nanoda")

    remote_dir = f"$HOME/erdos-pilot-runs/host-nanoda-{secrets.token_hex(8)}"
    remote_script = (
        f'set -euo pipefail; _d="{remote_dir}"; trap \'rm -rf "$_d"\' EXIT; '
        f'_got="$(docker image inspect --format "{{{{.Id}}}}" {shlex.quote(pinned)})"; '
        f'if [ "$_got" != {shlex.quote(pinned)} ]; then '
        'echo "PINNED_IMAGE_MISMATCH" >&2; exit 3; fi; '
        f'mkdir -p "$_d"; printf %s {shlex.quote(cfg_text)} > "$_d/nanoda_config.json"; '
        'docker run --rm -i --init --label io.corvis.fleet.probe=session '
        '--cap-drop=ALL --security-opt=no-new-privileges --network=none --read-only '
        '--pids-limit=64 --cpus=2 --memory=4g --memory-swap=4g '
        '-v "$_d:/cert_cfg:ro" --entrypoint /usr/local/bin/nanoda_bin '
        f'{shlex.quote(pinned)} /cert_cfg/nanoda_config.json'
    )
    proc = subprocess.run(
        ["ssh", *SSH_KEEPALIVE_ARGS, host, remote_script],
        input=export_bytes, capture_output=True, timeout=timeout_seconds, check=False,
    )
    return _check_nanoda_process_result(proc, context=f"remote-nanoda:{host}")
