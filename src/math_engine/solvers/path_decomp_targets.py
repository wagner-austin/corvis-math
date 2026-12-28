"""Single canonical target-lock table and programmatic Statement.lean generator for E5 disproofs.

Owns the mapping from `PathDecompTargetVariant` to its pinned `(statement_root, lock.json SHA-256,
Statement.lean SHA-256, allowed_problem_key, requires_connected)` so payloads never supply
`lock_path` or `statement_root`, and so the known-false connectivity-free variant can never be
submitted or accepted under open `erdos:583`.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from erdos_verifier.lock import compute_sha256
from erdos_verifier.models import StatementLock

PathDecompTargetVariant = Literal["erdos_583_connected", "erdos_583_connectivity_free"]

CONNECTED_HYPOTHESIS_TOKEN = " (hG : G.Connected)"
UPSTREAM_ERDOS_583_STATEMENT_REL = (
    "campaigns/source-preparation/c8a3037e-prepare-583/result/statements/erdos-583/Statement.lean"
)
UPSTREAM_ERDOS_583_STATEMENT_SHA256 = (
    "b8a96d2a65d5a316ea95e49c76ad6a05897cfd19c3454d9e7595940b11eb0efa"
)
UPSTREAM_FC_LEAN_BASE_DIR = "/opt/formal-conjectures"


def derive_disconnected_variant_statement(locked_583_statement: str) -> str:
    """Derive the connectivity-free variant `Statement.lean` by removing only `(hG : G.Connected)`.

    Refuses any input that does not contain the exact hypothesis token once so no silent drift
    or extra edit can enter the variant statement.
    """
    occurrences = locked_583_statement.count(CONNECTED_HYPOTHESIS_TOKEN)
    if occurrences != 1:
        raise ValueError(
            f"Locked #583 Statement.lean must contain {CONNECTED_HYPOTHESIS_TOKEN!r} exactly once "
            f"(found {occurrences})"
        )
    return locked_583_statement.replace(CONNECTED_HYPOTHESIS_TOKEN, "", 1)


@dataclass(frozen=True)
class PathDecompTargetLockEntry:
    """One pinned target lock entry in the canonical `src` target table."""

    variant: PathDecompTargetVariant
    allowed_problem_key: str
    requires_connected: bool
    statement_root_rel: str
    lock_json_sha256: str
    statement_lean_sha256: str
    lean_base_dir: str
    derived_from_base_statement_rel: str | None = None
    derived_from_base_statement_sha256: str | None = None


@dataclass(frozen=True)
class ResolvedPathDecompTarget:
    """Verified on-disk target lock ready for `verify_shared_lean_proof`."""

    entry: PathDecompTargetLockEntry
    lock: StatementLock
    statement_root: Path
    lean_base_dir: Path


PATH_DECOMP_TARGET_LOCKS: Mapping[str, PathDecompTargetLockEntry] = {
    "erdos_583_connected": PathDecompTargetLockEntry(
        variant="erdos_583_connected",
        allowed_problem_key="erdos:583",
        requires_connected=True,
        statement_root_rel=(
            "campaigns/source-preparation/c8a3037e-prepare-583/result/statements/erdos-583"
        ),
        lock_json_sha256="3b48f7868569a07905500cd983d19d85a8a29b6b68c0748234b1c3f2d4f4b745",
        statement_lean_sha256=UPSTREAM_ERDOS_583_STATEMENT_SHA256,
        lean_base_dir=UPSTREAM_FC_LEAN_BASE_DIR,
    ),
    "erdos_583_connectivity_free": PathDecompTargetLockEntry(
        variant="erdos_583_connectivity_free",
        allowed_problem_key="erdos:583_connectivity_free",
        requires_connected=False,
        statement_root_rel=(
            "campaigns/source-preparation/e5-erdos-583-connectivity-free/"
            "result/statements/erdos-583-connectivity-free"
        ),
        lock_json_sha256="a878442dba43bba432f3c76dce487f8a879d14299508472ec5e5059a3058b511",
        statement_lean_sha256="64f38f485c0dc1aed2e577fa1fc2d77acb008aea1c26f98bbbdf37fe9a8ac229",
        lean_base_dir=UPSTREAM_FC_LEAN_BASE_DIR,
        derived_from_base_statement_rel=UPSTREAM_ERDOS_583_STATEMENT_REL,
        derived_from_base_statement_sha256=UPSTREAM_ERDOS_583_STATEMENT_SHA256,
    ),
}


def default_repo_root() -> Path:
    """Return the repository root containing `campaigns/source-preparation/`."""
    return Path(__file__).resolve().parents[3]


def _read_verified_regular(path: Path, expected_sha256: str, label: str) -> str:
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"{label} missing or symlink: {path}")
    actual_sha = compute_sha256(path)
    if actual_sha != expected_sha256:
        raise ValueError(
            f"{label} SHA-256 mismatch: expected {expected_sha256[:16]} got {actual_sha[:16]}"
        )
    return path.read_text(encoding="utf-8")


def resolve_path_decomp_target_lock(
    variant: str,
    *,
    problem_key: str,
    connected: bool,
    repo_root: Path | None = None,
    locks: Mapping[str, PathDecompTargetLockEntry] = PATH_DECOMP_TARGET_LOCKS,
) -> ResolvedPathDecompTarget:
    """Resolve and SHA-256-verify the locked statement target for `variant` from the single table.

    Fails closed on unknown variants, wrong `problem_key` (notably refusing the connectivity-free
    variant under `erdos:583`), disconnected graphs targeting `erdos_583_connected`, or any hash
    or programmatic-diff drift on disk.
    """
    entry = locks.get(variant)
    if entry is None:
        raise ValueError(
            f"Unknown path_decomp target_variant {variant!r}; "
            f"allowed={sorted(locks)}"
        )
    if problem_key != entry.allowed_problem_key:
        raise ValueError(
            f"Target variant {entry.variant!r} requires problem_key="
            f"{entry.allowed_problem_key!r}, refusing {problem_key!r}"
        )
    if entry.requires_connected and not connected:
        raise ValueError(
            f"Target variant {entry.variant!r} requires a connected graph (connected=True)"
        )

    root = (repo_root if repo_root is not None else default_repo_root()).resolve()
    stmt_root = root / entry.statement_root_rel
    lock_text = _read_verified_regular(
        stmt_root / "lock.json", entry.lock_json_sha256, f"{entry.variant} lock.json"
    )
    raw_lock = StatementLock.model_validate_json(lock_text)
    stmt_text = _read_verified_regular(
        stmt_root / "Statement.lean",
        entry.statement_lean_sha256,
        f"{entry.variant} Statement.lean",
    )
    if entry.derived_from_base_statement_rel is not None:
        assert entry.derived_from_base_statement_sha256 is not None
        base_text = _read_verified_regular(
            root / entry.derived_from_base_statement_rel,
            entry.derived_from_base_statement_sha256,
            "Locked #583 base Statement.lean",
        )
        expected_variant_text = derive_disconnected_variant_statement(base_text)
        if stmt_text != expected_variant_text:
            raise ValueError(
                f"{entry.variant} Statement.lean does not match programmatic removal of "
                f"{CONNECTED_HYPOTHESIS_TOKEN!r} from locked #583 Statement.lean"
            )

    disproof_lock = (
        raw_lock
        if raw_lock.canonical_prop.startswith("¬ ")
        else raw_lock.model_copy(update={"canonical_prop": f"¬ {raw_lock.canonical_prop}"})
    )
    return ResolvedPathDecompTarget(
        entry=entry,
        lock=disproof_lock,
        statement_root=stmt_root,
        lean_base_dir=Path(entry.lean_base_dir),
    )
