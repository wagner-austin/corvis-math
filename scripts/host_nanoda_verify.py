"""Host-side kernel-only certificate verification (`nanoda_bin` + NDJSON closure + refs).

Host trust comes EXCLUSIVELY from kernel-only verification the host runs itself:
1. Read `_TargetExport.ndjson` ONCE into memory and pass that exact byte buffer to BOTH
   `nanoda_bin` (pinned local binary or fresh `--network=none --read-only` container, with
   `unpermitted_axiom_hard_error: true`) AND `erdos_verifier.ndjson_cert`.
2. Verify on the host that `_erdos_verifier_target` proves the sealed `canonical_prop`
   against a host-owned statement-only reference, every axiom/quot/kernel-trusted constant
   matches the repo-pinned `Init` core reference, and the full transitive constant closure
   satisfies allowed axioms and host-derived forbidden constants.
Container-written receipts are informational only.
"""

from __future__ import annotations

import json
import os
import re
import secrets
from dataclasses import dataclass
from datetime import UTC, datetime
from pathlib import Path
from typing import Final, Protocol

from scripts.host_lean_driver import ensure_src_on_path, read_spec_dict
from scripts.host_nanoda_runner import (
    _host_nanoda_config_json as _host_nanoda_config_json,
)
from scripts.host_nanoda_runner import (
    load_claim_markers,
)
from scripts.host_nanoda_runner import (
    run_host_nanoda_check as run_host_nanoda_check,
)
from scripts.host_stmt_ref import (
    PINNED_CORE_REF_SHA256,
    compute_canonical_statement_sha256,
    export_core_primitives_reference,
    export_sealed_statement_reference,
    sha256_regular_file,
)
from scripts.host_stmt_ref import HostVerificationError as HostVerificationError

HOST_VERIFICATION_RECEIPT_REL: Final[str] = "host_kernel_verification.json"
_HEX64_RE: Final[re.Pattern[str]] = re.compile(r"^[0-9a-f]{64}$")
_CLAIM_MARKERS: Final[tuple[str, str, str]] = load_claim_markers()
_MODE_COMPLETE: Final[str] = _CLAIM_MARKERS[0]
_STOP_GOAL_VERIFIED: Final[str] = _CLAIM_MARKERS[1]
_OUTCOME_COMPLETE_THEOREM: Final[str] = _CLAIM_MARKERS[2]
_AUDIT_ACTIVITY: Final[str] = "ADVERSARIAL_AUDIT"


@dataclass(frozen=True)
class HostVerificationVerdict:
    """Typed outcome of host-side kernel-only verification over a scratch bundle."""

    verified: bool
    claimed_certified: bool
    detail: str
    target_declaration: str | None = None
    export_sha256: str | None = None
    proof_blob_sha256: str | None = None
    statement_sha256: str | None = None
    statement_ref_sha256: str | None = None
    core_ref_sha256: str | None = None
    axioms: tuple[str, ...] = ()
    forbidden_constants_checked: tuple[str, ...] = ()
    statement_closure_excluded_premises: tuple[str, ...] = ()
    checked_constants_count: int = 0
    nanoda_stdout: str = ""


class NanodaChecker(Protocol):
    """Injectable host-side `nanoda_bin` checker over single-read export bytes."""

    def __call__(
        self, export_bytes: bytes, *, host: str, image_ref: str | None, timeout_seconds: int = 120
    ) -> str: ...


class StatementExporter(Protocol):
    """Injectable host-side trusted statement-only NDJSON reference exporter."""

    def __call__(
        self, *, live_campaign_dir: Path, spec_dict: dict[str, object], host: str,
        image_ref: str | None, repo_root: Path, cache_dir: Path | None = None,
        timeout_seconds: int = 180,
    ) -> Path: ...


class CoreExporter(Protocol):
    """Injectable host-side trusted core-primitives NDJSON reference exporter."""

    def __call__(
        self, *, host: str, image_ref: str | None, repo_root: Path,
        cache_dir: Path | None = None, timeout_seconds: int = 180,
    ) -> Path: ...


def _load_json_dict(path: Path, label: str) -> dict[str, object]:
    if path.is_symlink() or not path.is_file():
        raise HostVerificationError(f"Expected regular file {label} in scratch")
    try:
        obj: object = json.loads(path.read_text(encoding="utf-8"))
    except ValueError as exc:
        raise HostVerificationError(f"Malformed {label} in scratch: {exc}") from exc
    if not isinstance(obj, dict):
        raise HostVerificationError(f"{label} in scratch must be a JSON object")
    return obj


def _is_proved_formal_node(node: object) -> bool:
    if not isinstance(node, dict):
        return False
    kind = node.get("kind")
    return kind == "formal_proof" or (kind == "formalization" and node.get("status") == "proved")


def _is_supporting_solver_seal(
    scratch_dir: Path, state_obj: dict[str, object]
) -> bool:
    """Return True iff `state_obj` holds only a non-discharging SolverPlugin `supports` seal."""
    spec = read_spec_dict(scratch_dir)
    if spec is None or not (spec.get("solver_id") or spec.get("finite_witness_family")):
        return False
    sealed_rel = state_obj.get("sealed_artifact_rel_path")
    if not isinstance(sealed_rel, str) or not sealed_rel.startswith("solver_work/"):
        return False
    if state_obj.get("dual_kernel_receipt") is not None:
        return False
    return (scratch_dir / "solver_result.json").is_file()


def inspect_scratch_certification_claims(scratch_dir: Path) -> tuple[bool, bool, str]:
    """Inspect scratch for state presence and ANY certification/verification claim."""
    reasons: list[str] = []
    export_file = scratch_dir / "second_kernel_artifacts" / "_TargetExport.ndjson"
    if export_file.exists() or export_file.is_symlink():
        reasons.append("export_ndjson_present")

    state_path = scratch_dir / "state.json"
    state_obj: dict[str, object] | None = None
    if state_path.exists() or state_path.is_symlink():
        state_obj = _load_json_dict(state_path, "state.json")
    solver_support_only = state_obj is not None and _is_supporting_solver_seal(
        scratch_dir, state_obj
    )

    sealed_dir = scratch_dir / "sealed_artifacts"
    if not solver_support_only and sealed_dir.is_dir() and any(sealed_dir.iterdir()):
        reasons.append("sealed_artifacts_present")

    for fname in ("run_summary.json", "scorecard.json", "outcome_ledger.json"):
        p = scratch_dir / fname
        if not (p.exists() or p.is_symlink()):
            continue
        obj = _load_json_dict(p, fname)
        if fname == "run_summary.json":
            has_sealed = (
                not solver_support_only and obj.get("sealed_artifact_sha256") is not None
            )
            if (
                obj.get("final_mode") == _MODE_COMPLETE
                or obj.get("final_stop_code") == _STOP_GOAL_VERIFIED
                or obj.get("final_activity") == _AUDIT_ACTIVITY
                or has_sealed
            ):
                reasons.append("run_summary_claims_verified")
        elif fname == "scorecard.json":
            if obj.get("outcome_class") == _OUTCOME_COMPLETE_THEOREM or obj.get("verified") is True:
                reasons.append("scorecard_claims_verified")
        else:
            entries = obj.get("entries")
            if isinstance(entries, list) and any(
                isinstance(e, dict)
                and (
                    e.get("outcome_class") == _OUTCOME_COMPLETE_THEOREM
                    or e.get("verified") is True
                )
                for e in entries
            ):
                reasons.append("outcome_ledger_claims_verified")

    if state_obj is None:
        if reasons or (scratch_dir / "run_summary.json").is_file() or (
            scratch_dir / "scorecard.json"
        ).is_file():
            raise HostVerificationError(
                f"Missing state.json alongside scratch verification/summary records ({reasons})"
            )
        return False, False, "state_missing_not_verified"

    state_claim_fields: tuple[tuple[str, str], ...] = (
        ("dual_kernel_receipt", "state_dual_kernel_receipt"),
        ("final_audit_artifact_sha256", "state_final_audit_artifact_sha256"),
    ) + (
        ()
        if solver_support_only
        else (
            ("sealed_artifact_sha256", "state_sealed_artifact_sha256"),
            ("sealed_blob_rel_path", "state_sealed_blob_rel_path"),
        )
    )
    for field, tag in state_claim_fields:
        if state_obj.get(field) is not None:
            reasons.append(tag)
    if state_obj.get("final_audit_passed") is True:
        reasons.append("state_final_audit_passed")
    if (
        state_obj.get("mode") == _MODE_COMPLETE
        or state_obj.get("active_activity") == _AUDIT_ACTIVITY
    ):
        reasons.append("state_complete_or_audit_activity")
    dag = state_obj.get("goal_dag")
    if isinstance(dag, dict):
        nodes = dag.get("nodes")
        node_iter = nodes if isinstance(nodes, list) else (
            list(nodes.values()) if isinstance(nodes, dict) else []
        )
        if any(_is_proved_formal_node(n) for n in node_iter):
            reasons.append("dag_formal_proof_node")
        edges = dag.get("edges")
        if isinstance(edges, list) and any(
            isinstance(e, dict) and e.get("obligation_kind") == "entails" for e in edges
        ):
            reasons.append("dag_entails_edge")

    return True, bool(reasons), ",".join(reasons) if reasons else "uncertified_state_not_verified"


def _is_pure_exact_witness_scratch(scratch_dir: Path) -> bool:
    """True iff scratch has no Lean export and state.json has no dual_kernel_receipt."""
    if (scratch_dir / "second_kernel_artifacts" / "_TargetExport.ndjson").exists():
        return False
    state_path = scratch_dir / "state.json"
    if state_path.is_symlink() or not state_path.is_file():
        return False
    state_obj = _load_json_dict(state_path, "state.json")
    return state_obj.get("dual_kernel_receipt") is None


def verify_certified_scratch_bundle(
    *,
    scratch_dir: Path,
    live_campaign_dir: Path,
    repo_root: Path,
    host: str = "local",
    image_ref: str | None = None,
    require_state_present: bool = False,
    require_verified: bool = False,
    allow_witness_delegation: bool = False,
    nanoda_checker: NanodaChecker | None = None,
    statement_exporter: StatementExporter | None = None,
    core_exporter: CoreExporter | None = None,
    cache_dir: Path | None = None,
    expected_core_ref_sha256: str | None = PINNED_CORE_REF_SHA256,
) -> HostVerificationVerdict:
    """Host-side kernel-only scratch verification; container receipts are informational only."""
    state_exists, has_claim, summary = inspect_scratch_certification_claims(scratch_dir)
    if not state_exists:
        if require_state_present or require_verified:
            raise HostVerificationError("Missing state.json in scratch bundle")
        return HostVerificationVerdict(
            verified=False, claimed_certified=False, detail="state_missing_not_verified"
        )
    if not has_claim:
        if require_verified:
            raise HostVerificationError("Scratch bundle state is uncertified (not verified)")
        return HostVerificationVerdict(
            verified=False, claimed_certified=False, detail="uncertified_state_not_verified"
        )
    if allow_witness_delegation and _is_pure_exact_witness_scratch(scratch_dir):
        return HostVerificationVerdict(
            verified=False, claimed_certified=False, detail="exact_witness_route_delegated"
        )

    export_path = scratch_dir / "second_kernel_artifacts" / "_TargetExport.ndjson"
    if export_path.is_symlink() or not export_path.is_file():
        raise HostVerificationError(
            f"Scratch claims certification ({summary}) without regular _TargetExport.ndjson"
        )
    export_bytes = export_path.read_bytes()

    spec_dict = read_spec_dict(live_campaign_dir)
    if spec_dict is None:
        raise HostVerificationError("Host spec.json missing or unreadable during kernel verify")
    canonical_prop = str(spec_dict.get("canonical_prop") or "").strip()
    if not canonical_prop:
        raise HostVerificationError("Host spec.json missing canonical_prop")
    statement_sha = compute_canonical_statement_sha256(live_campaign_dir, spec_dict)

    ensure_src_on_path(repo_root)
    from erdos_verifier.lean_constant_audit import (
        campaign_requires_forbidden_constants,
        split_campaign_forbidden_constants,
    )
    from erdos_verifier.lean_syntax_filter import scan_invisible_and_control_chars
    from erdos_verifier.ndjson_cert import (
        ExportCertificateError,
        verify_exported_certificate_bytes,
    )

    raw_excl = spec_dict.get("retrieval_excluded_premises")
    excl_list = [str(x) for x in raw_excl] if isinstance(raw_excl, list) else None
    raw_prop = spec_dict.get("proposer_id")
    proposer_id = str(raw_prop) if raw_prop is not None else None
    primary_url = (
        str(spec_dict["primary_source_url"])
        if spec_dict.get("primary_source_url") is not None
        else None
    )
    require_forb = campaign_requires_forbidden_constants(
        is_model_arm=proposer_id is not None,
        problem_id=str(spec_dict.get("problem_id", "")),
        primary_source_url=primary_url,
        excluded_premises=excl_list,
    )
    try:
        split_forbidden = split_campaign_forbidden_constants(
            problem_id=str(spec_dict.get("problem_id", "")),
            excluded_premises=excl_list,
            variant=str(spec_dict["variant"]) if spec_dict.get("variant") is not None else None,
            primary_source_url=primary_url,
            primary_source_locator=(
                str(spec_dict["primary_source_locator"])
                if spec_dict.get("primary_source_locator") is not None else None
            ),
            canonical_prop=canonical_prop,
            require_non_empty=require_forb,
        )
    except ValueError as exc:
        raise HostVerificationError(str(exc)) from exc

    active_nanoda: NanodaChecker = (
        nanoda_checker if nanoda_checker is not None else run_host_nanoda_check
    )
    nanoda_stdout = active_nanoda(export_bytes, host=host, image_ref=image_ref)

    active_stmt_exp: StatementExporter = (
        statement_exporter
        if statement_exporter is not None else export_sealed_statement_reference
    )
    stmt_ref_path = active_stmt_exp(
        live_campaign_dir=live_campaign_dir, spec_dict=spec_dict,
        host=host, image_ref=image_ref, repo_root=repo_root, cache_dir=cache_dir,
    )
    active_core_exp: CoreExporter = (
        core_exporter if core_exporter is not None else export_core_primitives_reference
    )
    core_ref_path = active_core_exp(
        host=host, image_ref=image_ref, repo_root=repo_root, cache_dir=cache_dir,
    )
    if stmt_ref_path.is_symlink() or not stmt_ref_path.is_file():
        raise HostVerificationError(f"Statement ref NDJSON is not a regular file: {stmt_ref_path}")
    if core_ref_path.is_symlink() or not core_ref_path.is_file():
        raise HostVerificationError(f"Core ref NDJSON is not a regular file: {core_ref_path}")

    try:
        audit = verify_exported_certificate_bytes(
            export_bytes=export_bytes,
            statement_ref_bytes=stmt_ref_path.read_bytes(),
            core_ref_bytes=core_ref_path.read_bytes(),
            canonical_prop=canonical_prop,
            forbidden_constants=split_forbidden.target_constants,
            excluded_premises=split_forbidden.excluded_premises,
            require_non_empty_forbidden=require_forb,
            expected_core_ref_sha256=expected_core_ref_sha256,
        )
    except ExportCertificateError as exc:
        raise HostVerificationError(f"Host NDJSON certificate audit failed: {exc}") from exc

    state_obj = _load_json_dict(scratch_dir / "state.json", "state.json")
    proof_sha = state_obj.get("sealed_artifact_sha256")
    if not isinstance(proof_sha, str) or _HEX64_RE.fullmatch(proof_sha) is None:
        raise HostVerificationError(
            "Certified Lean scratch state.json missing valid 64-hex sealed_artifact_sha256"
        )
    expected_blob_rel = f"sealed_artifacts/{proof_sha}.blob"
    if state_obj.get("sealed_blob_rel_path") != expected_blob_rel:
        raise HostVerificationError(
            f"Certified Lean scratch state.json sealed_blob_rel_path must equal "
            f"{expected_blob_rel!r}, got {state_obj.get('sealed_blob_rel_path')!r}"
        )
    blob_path = scratch_dir / expected_blob_rel
    if sha256_regular_file(blob_path) != proof_sha:
        raise HostVerificationError(f"Sealed proof blob SHA-256 mismatch: {proof_sha}")
    try:
        blob_text = blob_path.read_text(encoding="utf-8")
    except UnicodeDecodeError as exc:
        raise HostVerificationError(f"Sealed proof blob is not valid UTF-8: {exc}") from exc
    if scan_invisible_and_control_chars(blob_text):
        raise HostVerificationError("Sealed proof blob contains invisible/control chars")

    border = audit.statement_closure_excluded_premises
    detail = (
        f"host_nanoda_and_ndjson_verified({audit.checked_constants_count} consts, "
        f"stmt_border_excluded={list(border)})"
        if border else f"host_nanoda_and_ndjson_verified({audit.checked_constants_count} consts)"
    )
    return HostVerificationVerdict(
        verified=True, claimed_certified=True, detail=detail,
        target_declaration=audit.target_declaration, export_sha256=audit.export_sha256,
        proof_blob_sha256=proof_sha,
        statement_sha256=statement_sha, statement_ref_sha256=audit.statement_ref_sha256,
        core_ref_sha256=audit.core_ref_sha256, axioms=audit.axioms,
        forbidden_constants_checked=split_forbidden.all_constants,
        statement_closure_excluded_premises=border,
        checked_constants_count=audit.checked_constants_count, nanoda_stdout=nanoda_stdout,
    )


def _assert_commit_proof_blob_matches(scratch_dir: Path, proof_blob_sha256: str) -> None:
    """Re-verify state.json's sealed_artifact_sha256, sealed_blob_rel_path, and blob digest."""
    state_obj = _load_json_dict(scratch_dir / "state.json", "state.json")
    if state_obj.get("sealed_artifact_sha256") != proof_blob_sha256:
        raise HostVerificationError(
            "Scratch state.json sealed_artifact_sha256 changed after host kernel verification"
        )
    expected_blob_rel = f"sealed_artifacts/{proof_blob_sha256}.blob"
    if state_obj.get("sealed_blob_rel_path") != expected_blob_rel:
        raise HostVerificationError(
            "Scratch state.json sealed_blob_rel_path changed after host kernel verification"
        )
    blob_path = scratch_dir / expected_blob_rel
    if sha256_regular_file(blob_path) != proof_blob_sha256:
        raise HostVerificationError(
            "Scratch sealed proof blob digest changed after host kernel verification"
        )


def assert_commit_allowed_by_host_verdict(
    scratch_dir: Path,
    host_verdict: HostVerificationVerdict | None,
    *,
    witness_verified: bool = False,
) -> None:
    """Refuse committing any certified/verified scratch bundle without passing host kernel check."""
    _state_exists, has_claim, summary = inspect_scratch_certification_claims(scratch_dir)
    if not has_claim:
        return
    if witness_verified and _is_pure_exact_witness_scratch(scratch_dir):
        return
    if (
        host_verdict is None
        or not host_verdict.verified
        or not host_verdict.export_sha256
        or host_verdict.proof_blob_sha256 is None
        or _HEX64_RE.fullmatch(host_verdict.proof_blob_sha256) is None
    ):
        raise HostVerificationError(
            f"Refused committing certified bundle ({summary}) "
            "without passing host-side kernel verification"
        )
    export_path = scratch_dir / "second_kernel_artifacts" / "_TargetExport.ndjson"
    if sha256_regular_file(export_path) != host_verdict.export_sha256:
        raise HostVerificationError(
            "Scratch _TargetExport.ndjson digest changed after host kernel verification"
        )
    _assert_commit_proof_blob_matches(scratch_dir, host_verdict.proof_blob_sha256)


def write_host_verification_receipt(
    live_campaign_dir: Path, verdict: HostVerificationVerdict
) -> Path:
    """Atomically persist host-owned `host_kernel_verification.json` after verified commit."""
    if not verdict.verified:
        raise HostVerificationError("Cannot write host verification receipt for unverified verdict")
    if verdict.proof_blob_sha256 is None or _HEX64_RE.fullmatch(verdict.proof_blob_sha256) is None:
        raise HostVerificationError(
            "Cannot write host verification receipt without valid 64-hex proof_blob_sha256"
        )
    dest = live_campaign_dir / HOST_VERIFICATION_RECEIPT_REL
    tmp = dest.with_name(f".{dest.name}.{secrets.token_hex(4)}.tmp")
    payload = {
        "schema_version": 2, "verified": True, "target_declaration": verdict.target_declaration,
        "export_ndjson_sha256": verdict.export_sha256,
        "proof_blob_sha256": verdict.proof_blob_sha256,
        "statement_sha256": verdict.statement_sha256,
        "statement_ref_sha256": verdict.statement_ref_sha256,
        "core_ref_sha256": verdict.core_ref_sha256, "axioms": list(verdict.axioms),
        "forbidden_constants_checked": list(verdict.forbidden_constants_checked),
        "statement_closure_excluded_premises": list(verdict.statement_closure_excluded_premises),
        "checked_constants_count": verdict.checked_constants_count, "detail": verdict.detail,
        "verified_utc": datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    text = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    with tmp.open("w", encoding="utf-8") as handle:
        handle.write(text)
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(tmp, dest)
    dir_fd = os.open(str(live_campaign_dir), os.O_RDONLY)
    try:
        os.fsync(dir_fd)
    finally:
        os.close(dir_fd)
    return dest
