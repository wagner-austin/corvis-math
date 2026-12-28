"""Host-side exact-witness verification for campaigns using `exact_witness_verifier_cmd`.

Runs the campaign's pinned host `spec.json` verifier command inside an isolated offline
read-only container against the host-owned `:ro` witness file (never the untrusted scratch
copy), checks `sealed_artifact_sha256` and blob parity, refuses mixed Lean `_TargetExport.ndjson`
bundles, and writes host-owned `host_exact_witness_verification.json`.
"""

from __future__ import annotations

import io
import json
import os
import secrets
import shlex
import subprocess
import tarfile
from dataclasses import dataclass
from datetime import UTC, datetime
from pathlib import Path
from typing import Final, Protocol

from scripts.container_transport import build_remote_tar_cmd, push_tar
from scripts.host_lean_driver import read_spec_dict
from scripts.host_stmt_ref import (
    HostVerificationError,
    require_pinned_digest,
    sha256_regular_file,
)
from scripts.run_in_container import SSH_KEEPALIVE_ARGS

HOST_EXACT_WITNESS_RECEIPT_REL: Final[str] = "host_exact_witness_verification.json"
_WITNESS_RECEIPT_REL: Final[str] = "exact_witness_receipt.json"
_EXPORT_NDJSON_REL: Final[str] = "second_kernel_artifacts/_TargetExport.ndjson"
_MODE_COMPLETE: Final[str] = "COMPLETE"
_STOP_GOAL_VERIFIED: Final[str] = "GOAL_VERIFIED"
_AUDIT_ACTIVITY: Final[str] = "ADVERSARIAL_AUDIT"


@dataclass(frozen=True)
class HostWitnessVerdict:
    """Host-side exact-witness verification result for one campaign pass."""

    verified: bool
    claimed_witness: bool
    problem_id: str = ""
    witness_rel_path: str = ""
    witness_sha256: str = ""
    verifier_cmd: tuple[str, ...] = ()
    detail: str = ""


class WitnessVerifier(Protocol):
    """Host-side callable running `verifier_cmd` against a host-owned witness file."""

    def __call__(
        self,
        verifier_cmd: tuple[str, ...],
        witness_path: Path,
        *,
        live_campaign_dir: Path,
        repo_root: Path,
        host: str,
        image_ref: str | None,
    ) -> tuple[bool, str]: ...


def _safe_rel_path(raw: str) -> str:
    clean = raw.strip().replace("\\", "/")
    if not clean or clean.startswith("/") or clean.startswith("~"):
        raise HostVerificationError(f"Unsafe witness relative path: {raw!r}")
    parts = Path(clean).parts
    if any(p in ("", ".", "..") for p in parts):
        raise HostVerificationError(f"Unsafe witness relative path: {raw!r}")
    return "/".join(parts)


def extract_exact_witness_spec(
    spec_dict: dict[str, object] | None,
) -> tuple[str, str, tuple[str, ...]] | None:
    """Return `(problem_id, witness_rel, verifier_cmd)` if `spec_dict` declares a witness route."""
    if spec_dict is None:
        return None
    raw_rel = spec_dict.get("exact_witness_file_rel")
    raw_cmd = spec_dict.get("exact_witness_verifier_cmd")
    if not isinstance(raw_rel, str) or not raw_rel.strip():
        return None
    if not isinstance(raw_cmd, list) or not raw_cmd:
        return None
    cmd = tuple(str(tok) for tok in raw_cmd if isinstance(tok, str) and tok)
    if len(cmd) != len(raw_cmd):
        raise HostVerificationError("Host spec.json exact_witness_verifier_cmd contains bad token")
    pid = str(spec_dict.get("problem_id") or "").strip()
    if not pid:
        raise HostVerificationError("Host spec.json missing problem_id for exact-witness route")
    return pid, _safe_rel_path(raw_rel), cmd


def _load_json_dict(path: Path, label: str) -> dict[str, object]:
    if path.is_symlink() or not path.is_file():
        raise HostVerificationError(f"{label} is not a regular file: {path}")
    try:
        raw: object = json.loads(path.read_text(encoding="utf-8"))
    except ValueError as exc:
        raise HostVerificationError(f"Malformed {label}: {exc}") from exc
    if not isinstance(raw, dict):
        raise HostVerificationError(f"{label} must be a JSON object")
    return raw


def inspect_scratch_witness_claims(
    scratch_dir: Path,
    spec_dict: dict[str, object] | None,
) -> tuple[bool, bool, str]:
    """Return `(state_exists, claimed_witness, detail)` for an exact-witness campaign scratch."""
    witness_spec = extract_exact_witness_spec(spec_dict)
    state_path = scratch_dir / "state.json"
    state_exists = state_path.is_file() and not state_path.is_symlink()
    if witness_spec is None:
        return state_exists, False, "not_exact_witness_spec"

    _pid, witness_rel, _cmd = witness_spec
    export_present = (scratch_dir / _EXPORT_NDJSON_REL).exists()
    state_obj = _load_json_dict(state_path, "state.json") if state_exists else None
    has_dk = state_obj is not None and state_obj.get("dual_kernel_receipt") is not None
    if export_present or has_dk:
        raise HostVerificationError(
            "Mixed exact-witness and Lean _TargetExport.ndjson certification claims refused"
        )

    reasons: list[str] = []
    if (scratch_dir / _WITNESS_RECEIPT_REL).exists():
        reasons.append("exact_witness_receipt_present")
    summary_path = scratch_dir / "run_summary.json"
    if summary_path.exists():
        sum_obj = _load_json_dict(summary_path, "run_summary.json")
        if (
            sum_obj.get("final_mode") == _MODE_COMPLETE
            or sum_obj.get("final_stop_code") == _STOP_GOAL_VERIFIED
            or sum_obj.get("final_activity") == _AUDIT_ACTIVITY
            or sum_obj.get("witness_verified") is True
            or sum_obj.get("sealed_artifact_sha256") is not None
        ):
            reasons.append("run_summary_claims_witness")
    if state_obj is None:
        if reasons:
            raise HostVerificationError(
                f"Missing state.json alongside witness claims ({reasons})"
            )
        return False, False, "state_missing_not_verified"

    for field in (
        "sealed_artifact_sha256",
        "sealed_blob_rel_path",
        "final_audit_artifact_sha256",
    ):
        if state_obj.get(field) is not None:
            reasons.append(f"state_{field}")
    if state_obj.get("sealed_artifact_rel_path") == witness_rel:
        reasons.append("state_sealed_witness_rel")
    if state_obj.get("final_audit_passed") is True:
        reasons.append("state_final_audit_passed")
    if (
        state_obj.get("mode") == _MODE_COMPLETE
        or state_obj.get("active_activity") == _AUDIT_ACTIVITY
    ):
        reasons.append("state_complete_or_audit_activity")
    dag = state_obj.get("goal_dag")
    if isinstance(dag, dict):
        edges = dag.get("edges")
        if isinstance(edges, list) and any(
            isinstance(e, dict) and e.get("obligation_kind") in ("entails", "refutes")
            for e in edges
        ):
            reasons.append("dag_discharging_edge")
    return True, bool(reasons), ",".join(reasons) if reasons else "uncertified_witness_state"


def run_host_witness_check(
    verifier_cmd: tuple[str, ...],
    witness_path: Path,
    *,
    live_campaign_dir: Path,
    repo_root: Path,
    host: str = "local",
    image_ref: str | None = None,
    timeout_seconds: int = 120,
) -> tuple[bool, str]:
    """Run host `verifier_cmd` against `:ro` `witness_path` inside an isolated offline container."""
    pinned = require_pinned_digest(image_ref, purpose="Host exact-witness verification container")
    witness_rel = witness_path.resolve().relative_to(live_campaign_dir.resolve()).as_posix()
    container_witness = f"/witness/{witness_rel}"
    if host == "local":
        cmd = [
            "docker", "run", "--rm", "--init", "--label", "io.corvis.fleet.probe=session",
            "--cap-drop=ALL", "--security-opt=no-new-privileges", "--network=none",
            "--read-only", "--pids-limit=64", "--cpus=2", "--memory=4g", "--memory-swap=4g",
            "-v", f"{repo_root.resolve()}:/workspace:ro",
            "-v", f"{live_campaign_dir.resolve()}:/witness:ro",
            "-w", "/workspace", "-e", "PYTHONDONTWRITEBYTECODE=1",
            pinned, *verifier_cmd, container_witness,
        ]
        try:
            proc = subprocess.run(
                cmd, capture_output=True, text=True, timeout=timeout_seconds, check=False
            )
        except subprocess.TimeoutExpired:
            return False, f"Host exact-witness verifier timed out after {timeout_seconds}s"
    else:
        buf = io.BytesIO()
        data = witness_path.read_bytes()
        with tarfile.open(fileobj=buf, mode="w") as tf:
            ti = tarfile.TarInfo(name=witness_rel)
            ti.size = len(data)
            tf.addfile(ti, io.BytesIO(data))
        remote_dir = f"$HOME/erdos-pilot-runs/witness-{secrets.token_hex(8)}"
        remote_ws = f"{remote_dir}/ws"
        remote_w = f"{remote_dir}/witness"
        push_tar(
            host, build_remote_tar_cmd(repo_root, include_receipts=False), remote_ws,
            cleanup=f'"{remote_dir}"',
        )
        quoted_cmd = " ".join(shlex.quote(tok) for tok in (*verifier_cmd, container_witness))
        remote_script = (
            f'set -euo pipefail; _r="{remote_dir}"; trap \'rm -rf "$_r"\' EXIT; '
            f'_got="$(docker image inspect --format "{{{{.Id}}}}" {shlex.quote(pinned)})"; '
            f'if [ "$_got" != {shlex.quote(pinned)} ]; then exit 3; fi; '
            f'mkdir -p "{remote_w}"; tar -C "{remote_w}" -xf -; '
            "docker run --rm --init --label io.corvis.fleet.probe=session "
            "--cap-drop=ALL --security-opt=no-new-privileges --network=none --read-only "
            "--pids-limit=64 --cpus=2 --memory=4g --memory-swap=4g "
            f'-v "{remote_ws}:/workspace:ro" -v "{remote_w}:/witness:ro" '
            f"-w /workspace -e PYTHONDONTWRITEBYTECODE=1 {shlex.quote(pinned)} {quoted_cmd}"
        )
        try:
            b_proc = subprocess.run(
                ["ssh", *SSH_KEEPALIVE_ARGS, host, remote_script],
                input=buf.getvalue(), capture_output=True, timeout=timeout_seconds, check=False,
            )
        except subprocess.TimeoutExpired:
            return False, f"Host exact-witness verifier timed out after {timeout_seconds}s"
        proc = subprocess.CompletedProcess(
            b_proc.args, b_proc.returncode,
            b_proc.stdout.decode("utf-8", errors="replace"),
            b_proc.stderr.decode("utf-8", errors="replace"),
        )
    detail = (proc.stdout or proc.stderr).strip() or f"exit_code={proc.returncode}"
    return proc.returncode == 0, detail[:400]


def verify_witness_scratch_bundle(
    *,
    scratch_dir: Path,
    live_campaign_dir: Path,
    repo_root: Path,
    host: str = "local",
    image_ref: str | None = None,
    witness_verifier: WitnessVerifier | None = None,
) -> HostWitnessVerdict:
    """Verify exact-witness claims on the host by re-running host `exact_witness_verifier_cmd`."""
    spec_dict = read_spec_dict(live_campaign_dir)
    witness_spec = extract_exact_witness_spec(spec_dict)
    if witness_spec is None:
        return HostWitnessVerdict(
            verified=False, claimed_witness=False, detail="not_exact_witness_spec"
        )
    _state_exists, claimed, detail = inspect_scratch_witness_claims(scratch_dir, spec_dict)
    if not claimed:
        return HostWitnessVerdict(verified=False, claimed_witness=False, detail=detail)

    problem_id, witness_rel, verifier_cmd = witness_spec
    live_witness = live_campaign_dir / witness_rel
    host_sha = sha256_regular_file(live_witness)
    state_obj = _load_json_dict(scratch_dir / "state.json", "state.json")
    sealed_rel = state_obj.get("sealed_artifact_rel_path")
    if sealed_rel != witness_rel:
        raise HostVerificationError(
            f"Scratch witness sealed_artifact_rel_path {sealed_rel!r}"
            f" != host spec {witness_rel!r}"
        )
    sealed_sha = state_obj.get("sealed_artifact_sha256")
    if sealed_sha != host_sha:
        raise HostVerificationError(
            f"Scratch witness sealed_artifact_sha256 {sealed_sha!r} != host {host_sha!r}"
        )
    blob_path = scratch_dir / "sealed_artifacts" / f"{host_sha}.blob"
    if sha256_regular_file(blob_path) != host_sha:
        raise HostVerificationError(f"Sealed witness blob SHA-256 mismatch: {host_sha}")

    active_verifier: WitnessVerifier = (
        witness_verifier if witness_verifier is not None else run_host_witness_check
    )
    ok, v_detail = active_verifier(
        verifier_cmd,
        live_witness,
        live_campaign_dir=live_campaign_dir,
        repo_root=repo_root,
        host=host,
        image_ref=image_ref,
    )
    if not ok:
        raise HostVerificationError(
            f"Host exact-witness verifier rejected {witness_rel}: {v_detail}"
        )
    return HostWitnessVerdict(
        verified=True,
        claimed_witness=True,
        problem_id=problem_id,
        witness_rel_path=witness_rel,
        witness_sha256=host_sha,
        verifier_cmd=verifier_cmd,
        detail=v_detail,
    )


def assert_witness_commit_allowed(
    scratch_dir: Path,
    live_campaign_dir: Path,
    witness_verdict: HostWitnessVerdict | None,
) -> None:
    """Refuse committing any exact-witness claim without a matching passing host witness check."""
    spec_dict = read_spec_dict(live_campaign_dir)
    _state_exists, claimed, summary = inspect_scratch_witness_claims(scratch_dir, spec_dict)
    if not claimed:
        return
    if (
        witness_verdict is None
        or not witness_verdict.verified
        or not witness_verdict.witness_sha256
    ):
        raise HostVerificationError(
            f"Refused committing exact-witness bundle ({summary}) "
            "without passing host-side exact-witness verification"
        )
    state_obj = _load_json_dict(scratch_dir / "state.json", "state.json")
    if state_obj.get("sealed_artifact_sha256") != witness_verdict.witness_sha256:
        raise HostVerificationError(
            "Scratch witness digest changed after host exact-witness verification"
        )


def write_host_witness_verification_receipt(
    live_campaign_dir: Path, verdict: HostWitnessVerdict
) -> Path:
    """Atomically persist host-owned `host_exact_witness_verification.json`."""
    if not verdict.verified:
        raise HostVerificationError("Cannot write host witness receipt for unverified verdict")
    dest = live_campaign_dir / HOST_EXACT_WITNESS_RECEIPT_REL
    tmp = dest.with_name(f".{dest.name}.{secrets.token_hex(4)}.tmp")
    payload = {
        "schema_version": 1,
        "verified": True,
        "problem_id": verdict.problem_id,
        "witness_rel_path": verdict.witness_rel_path,
        "witness_sha256": verdict.witness_sha256,
        "verifier_cmd": list(verdict.verifier_cmd),
        "detail": verdict.detail,
        "verified_utc": datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    tmp.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.replace(tmp, dest)
    return dest
