"""Lock, rehydrate, host-verify, write receipt, and remove bulk export for one campaign.

Committed single-command entry (`make host-verify TARGET=campaign:<slug> [HOST=local]`)
for reproducing and auditing `host_kernel_verification.json` receipts on tracked campaigns.
"""

from __future__ import annotations

import argparse
import os
import shlex
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Protocol

from scripts.container_rehydrate import (
    ScratchIsolationError,
    campaign_host_lock_scope,
    read_expected_rehydrate_target,
    validate_campaign_rel_path,
)
from scripts.host_nanoda_verify import (
    HostVerificationError,
    HostVerificationVerdict,
    verify_certified_scratch_bundle,
    write_host_verification_receipt,
)
from scripts.run_in_container import (
    DIGEST_RE,
    IMAGE_TAG,
    IMAGE_UNAVAILABLE_EXIT,
    REPO_ROOT,
    TRANSPORT_FAILED_EXIT,
    ContainerTransportError,
    ImageUnavailableError,
    run_in_container,
    validate_docker_host,
    validate_resource_budgets,
    validate_timeout_seconds,
)


@dataclass(frozen=True)
class HostVerifyCampaignOutcome:
    """Typed summary emitted after host-side rehydrate + kernel verification + cleanup."""

    campaign: str
    target_id: str
    receipt_path: Path
    export_sha256: str
    core_ref_sha256: str
    checked_constants_count: int


class RehydrateRunner(Protocol):
    """Injectable rehydrate runner matching `scripts.run_in_container.run_in_container`."""

    def __call__(
        self,
        *,
        host: str,
        inner_cmd: str,
        cpus: str = "4",
        memory: str = "8g",
        timeout_seconds: int = 300,
        pull_receipts: bool = False,
        writable_subdir: str | None = None,
        rehydrate_export: bool = False,
        receipt_paths: tuple[str, ...] = (),
        image: str = IMAGE_TAG,
    ) -> int: ...


class HostVerifier(Protocol):
    """Injectable host kernel verifier matching `verify_certified_scratch_bundle`."""

    def __call__(
        self,
        *,
        scratch_dir: Path,
        live_campaign_dir: Path,
        repo_root: Path,
        host: str = "local",
        image_ref: str | None = None,
        require_state_present: bool = False,
        require_verified: bool = False,
    ) -> HostVerificationVerdict: ...


def _validate_manifest_rel(manifest_rel: str, repo_root: Path) -> str:
    rel = Path(manifest_rel)
    if rel.is_absolute() or not rel.parts or any(p in {".", ".."} for p in rel.parts):
        raise ValueError(f"manifest must be a canonical repo-relative path: {manifest_rel!r}")
    resolved_root = repo_root.resolve()
    cur = resolved_root
    for part in rel.parts:
        cur = cur / part
        if cur.is_symlink():
            raise ValueError(f"manifest path may not traverse symlink: {cur}")
    if not cur.is_file() or not cur.resolve().is_relative_to(resolved_root):
        raise ValueError(f"manifest file missing or escapes repo: {manifest_rel!r}")
    return rel.as_posix()


def _fsync_dir_if_present(dir_path: Path) -> None:
    if not dir_path.is_dir():
        return
    fd = os.open(str(dir_path), os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def verify_campaign_on_host(
    *,
    host: str,
    campaign_rel: str,
    target_id: str,
    image_digest: str,
    manifest_rel: str = "receipts/export_manifests.json",
    cpus: str = "4",
    memory: str = "8g",
    timeout_seconds: int = 1800,
    repo_root: Path | None = None,
    rehydrate_runner: RehydrateRunner | None = None,
    host_verifier: HostVerifier | None = None,
) -> HostVerifyCampaignOutcome:
    """Lock campaign, recover, rehydrate export, host-verify, write receipt, and remove export."""
    active_root = (repo_root if repo_root is not None else REPO_ROOT).resolve()
    validate_docker_host(host)
    if DIGEST_RE.fullmatch(image_digest) is None:
        raise ValueError(f"image_digest must be a sha256:<64-hex> digest, got {image_digest!r}")
    validate_resource_budgets(cpus=cpus, memory=memory, pids_limit=256)
    validate_timeout_seconds(timeout_seconds)

    clean_campaign = validate_campaign_rel_path(campaign_rel, active_root)
    slug = Path(clean_campaign).name
    expected_target = f"campaign:{slug}"
    if target_id != expected_target:
        raise ValueError(
            f"target_id {target_id!r} does not match campaign directory {clean_campaign!r} "
            f"(expected {expected_target!r})"
        )
    clean_manifest = _validate_manifest_rel(manifest_rel, active_root)
    live_campaign_dir = (active_root / clean_campaign).resolve()

    active_rehydrate: RehydrateRunner = (
        rehydrate_runner if rehydrate_runner is not None else run_in_container
    )
    active_verifier: HostVerifier = (
        host_verifier if host_verifier is not None else verify_certified_scratch_bundle
    )

    inner_cmd = (
        "PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=src python3 -m math_engine export rehydrate "
        f"--manifest {shlex.quote(clean_manifest)} "
        "--repo-root /workspace "
        f"--target-id {shlex.quote(target_id)}"
    )

    with campaign_host_lock_scope(live_campaign_dir):
        export_rel, expected_sha = read_expected_rehydrate_target(live_campaign_dir)
        export_path = (live_campaign_dir / export_rel).resolve()
        if not export_path.is_relative_to(live_campaign_dir):
            raise ValueError(f"Export path escapes campaign dir: {export_rel!r}")
        try:
            rc = active_rehydrate(
                host=host,
                inner_cmd=inner_cmd,
                cpus=cpus,
                memory=memory,
                timeout_seconds=timeout_seconds,
                pull_receipts=True,
                writable_subdir=clean_campaign,
                rehydrate_export=True,
                receipt_paths=(clean_manifest,),
                image=image_digest,
            )
            if rc != 0:
                raise HostVerificationError(f"Rehydrate failed for {target_id} (exit={rc})")
            verdict = active_verifier(
                scratch_dir=live_campaign_dir,
                live_campaign_dir=live_campaign_dir,
                repo_root=active_root,
                host=host,
                image_ref=image_digest,
                require_state_present=True,
                require_verified=True,
            )
            receipt_path = write_host_verification_receipt(live_campaign_dir, verdict)
        finally:
            export_path.unlink(missing_ok=True)
            _fsync_dir_if_present(export_path.parent)

    return HostVerifyCampaignOutcome(
        campaign=clean_campaign,
        target_id=target_id,
        receipt_path=receipt_path,
        export_sha256=verdict.export_sha256 or expected_sha,
        core_ref_sha256=verdict.core_ref_sha256 or "",
        checked_constants_count=verdict.checked_constants_count,
    )


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="host_verify_campaign",
        description=(
            "Lock a retained campaign, rehydrate its pinned export, run host-side kernel "
            "verification, write host_kernel_verification.json, and remove the bulk export."
        ),
    )
    parser.add_argument("--host", default="local")
    parser.add_argument("--cpus", default="4")
    parser.add_argument("--memory", default="8g")
    parser.add_argument("--timeout-seconds", type=int, default=1800)
    parser.add_argument("--image-digest", required=True)
    parser.add_argument("--campaign", required=True)
    parser.add_argument("--target-id", required=True)
    parser.add_argument("--manifest", default="receipts/export_manifests.json")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = _build_parser().parse_args(list(argv) if argv is not None else None)
    try:
        outcome = verify_campaign_on_host(
            host=args.host,
            campaign_rel=args.campaign,
            target_id=args.target_id,
            image_digest=args.image_digest,
            manifest_rel=args.manifest,
            cpus=args.cpus,
            memory=args.memory,
            timeout_seconds=args.timeout_seconds,
        )
    except ImageUnavailableError as exc:
        sys.stderr.write(f"HOST_VERIFY_REFUSED campaign={args.campaign} detail={exc}\n")
        return IMAGE_UNAVAILABLE_EXIT
    except ContainerTransportError as exc:
        sys.stderr.write(f"HOST_VERIFY_REFUSED campaign={args.campaign} detail={exc}\n")
        return TRANSPORT_FAILED_EXIT
    except (ValueError, ScratchIsolationError, HostVerificationError) as exc:
        sys.stderr.write(f"HOST_VERIFY_REFUSED campaign={args.campaign} detail={exc}\n")
        return 2
    sys.stdout.write(
        f"HOST_VERIFY_OK target={outcome.target_id} campaign={outcome.campaign} "
        f"export_sha256={outcome.export_sha256} core_ref_sha256={outcome.core_ref_sha256} "
        f"consts={outcome.checked_constants_count} receipt={outcome.receipt_path}\n"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
