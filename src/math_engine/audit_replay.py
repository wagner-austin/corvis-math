"""Versioned replay route (v1) and sealed migration manifest for historical audit recipes.

Provides the single supported, versioned replay entry (`math-engine replay v1`) routed strictly
through `SolverRegistry.replay_check_for(solver_id, mode)` without re-adding or aliasing the
removed `--verify-replay` flag. Historical `audit/` files remain byte-identical, with their
exact SHA-256 digests and command mappings recorded in a sealed schema-1 migration manifest.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, Field, ValidationError, model_validator

from erdos_verifier.lock import compute_sha256
from math_engine.exec_core.contracts import STRICT_CONFIG
from math_engine.solvers import SolverRegistry, UnknownReplayModeError, UnknownSolverError

REPLAY_SCHEMA_VERSION: Literal[1] = 1
_AUDIT_REL_PATTERN = r"^audit/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*$"
_SHA256_PATTERN = r"^[0-9a-f]{64}$"
_FULL_COMMIT_PATTERN = r"^[0-9a-f]{40}$"
_RECIPE_ID_PATTERN = r"^[a-z0-9][a-z0-9_-]{1,63}$"


class ReplayRouteRefusalError(ValueError):
    """Typed fail-closed refusal at the versioned replay route boundary."""

    def __init__(self, code: str, detail: str, action: str) -> None:
        super().__init__(detail)
        self.code = code
        self.detail = detail
        self.action = action


def _validate_safe_audit_rel_path(value: str) -> None:
    parts = Path(value).parts
    if any(part in {".", ".."} for part in parts):
        raise ValueError(f"historical_path must not contain dot segments: {value!r}")


class HistoricalAuditFileRecord(BaseModel):
    """Immutable SHA-256 record of one historical `audit/` file referencing `--verify-replay`."""

    model_config = STRICT_CONFIG

    historical_path: str = Field(pattern=_AUDIT_REL_PATTERN)
    historical_sha256: str = Field(pattern=_SHA256_PATTERN)
    file_kind: Literal["pytest_probe", "audit_review"]
    recipe_ids: tuple[str, ...] = Field(min_length=1)

    @model_validator(mode="after")
    def _validate_path(self) -> HistoricalAuditFileRecord:
        _validate_safe_audit_rel_path(self.historical_path)
        return self


class AuditReplayRecipeV1(BaseModel):
    """One recorded migration from a historical `--verify-replay` audit command to v1 replay."""

    model_config = STRICT_CONFIG

    recipe_id: str = Field(pattern=_RECIPE_ID_PATTERN)
    historical_path: str = Field(pattern=_AUDIT_REL_PATTERN)
    historical_sha256: str = Field(pattern=_SHA256_PATTERN)
    historical_command: str = Field(min_length=10)
    solver_id: str = Field(min_length=1)
    replay_mode: str | None = Field(default=None, min_length=1)
    migrated_solve_command: str = Field(min_length=10)
    migrated_replay_command: str | None = Field(default=None, min_length=10)
    notes: str = Field(min_length=10)

    @model_validator(mode="after")
    def _validate_migration(self) -> AuditReplayRecipeV1:
        _validate_safe_audit_rel_path(self.historical_path)
        if "--verify-replay" not in self.historical_command:
            raise ValueError("historical_command must record the removed --verify-replay flag")
        if "--verify-replay" in self.migrated_solve_command:
            raise ValueError("migrated_solve_command must not reference --verify-replay")
        if self.replay_mode is None:
            if self.migrated_replay_command is not None:
                raise ValueError(
                    "migrated_replay_command must be None when replay_mode is None"
                )
        else:
            if self.migrated_replay_command is None:
                raise ValueError(
                    "migrated_replay_command is required when replay_mode is declared"
                )
            if not self.migrated_replay_command.startswith("python3 -m math_engine replay v1 "):
                raise ValueError(
                    "migrated_replay_command must invoke 'python3 -m math_engine replay v1 '"
                )
            if "--verify-replay" in self.migrated_replay_command:
                raise ValueError("migrated_replay_command must not reference --verify-replay")
        return self


class AuditReplayMigrationManifest(BaseModel):
    """SHA-256-sealed schema-1 manifest migrating historical `--verify-replay` audit recipes."""

    model_config = STRICT_CONFIG

    schema_version: Literal[1] = REPLAY_SCHEMA_VERSION
    migration_id: str = Field(min_length=1)
    removed_flag: Literal["--verify-replay"] = "--verify-replay"
    removed_in_commit: str = Field(pattern=_FULL_COMMIT_PATTERN)
    historical_files: tuple[HistoricalAuditFileRecord, ...] = Field(min_length=1)
    recipes: tuple[AuditReplayRecipeV1, ...] = Field(min_length=1)
    manifest_sha256: str = Field(pattern=_SHA256_PATTERN)

    @model_validator(mode="after")
    def _validate_consistency(self) -> AuditReplayMigrationManifest:
        file_by_path: dict[str, HistoricalAuditFileRecord] = {}
        for rec in self.historical_files:
            if rec.historical_path in file_by_path:
                raise ValueError(f"Duplicate historical_path: {rec.historical_path!r}")
            file_by_path[rec.historical_path] = rec

        recipe_ids: set[str] = set()
        for recipe in self.recipes:
            if recipe.recipe_id in recipe_ids:
                raise ValueError(f"Duplicate recipe_id: {recipe.recipe_id!r}")
            recipe_ids.add(recipe.recipe_id)
            file_rec = file_by_path.get(recipe.historical_path)
            if file_rec is None or file_rec.historical_sha256 != recipe.historical_sha256:
                raise ValueError(
                    f"Recipe {recipe.recipe_id!r} does not match historical_files entry "
                    f"for {recipe.historical_path!r}"
                )

        for rec in self.historical_files:
            for rid in rec.recipe_ids:
                if rid not in recipe_ids:
                    raise ValueError(
                        f"Historical file {rec.historical_path!r} references unknown "
                        f"recipe_id {rid!r}"
                    )
        return self


class ReplayReportV1(BaseModel):
    """Typed output receipt emitted by `math-engine replay v1`."""

    model_config = STRICT_CONFIG

    schema_version: Literal[1] = REPLAY_SCHEMA_VERSION
    solver_id: str = Field(min_length=1)
    replay_mode: str = Field(min_length=1)
    receipt_path: str = Field(min_length=1)
    receipt_sha256: str = Field(pattern=_SHA256_PATTERN)
    payload_path: str = Field(min_length=1)
    payload_sha256: str = Field(pattern=_SHA256_PATTERN)
    verified: bool
    detail: str = Field(min_length=1)
    recipe_id: str | None = None
    manifest_sha256: str | None = Field(default=None, pattern=_SHA256_PATTERN)
    historical_path: str | None = None
    historical_sha256: str | None = Field(default=None, pattern=_SHA256_PATTERN)
    historical_file_verified: bool = False


def compute_migration_manifest_sha256(manifest: AuditReplayMigrationManifest) -> str:
    """Compute a deterministic key-sorted SHA-256 seal over the manifest body."""
    body_text = manifest.model_dump_json(exclude={"manifest_sha256"})
    canonical = json.dumps(
        json.loads(body_text),
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
    )
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def _read_regular_utf8_json_object(
    path: Path, *, label: str, missing_code: str, invalid_path_code: str, corrupt_code: str
) -> tuple[str, str]:
    if not path.exists() and not path.is_symlink():
        raise ReplayRouteRefusalError(
            missing_code,
            f"{label} file does not exist: {path}",
            f"Pass an existing regular UTF-8 JSON file for {label}.",
        )
    if path.is_symlink() or not path.is_file():
        raise ReplayRouteRefusalError(
            invalid_path_code,
            f"{label} must be a regular non-symlink file: {path}",
            f"Pass a regular file (not a symlink or directory) for {label}.",
        )
    try:
        raw_bytes = path.read_bytes()
        text = raw_bytes.decode("utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise ReplayRouteRefusalError(
            corrupt_code,
            f"Failed to read {label} as UTF-8: {exc}",
            f"Restore an intact UTF-8 JSON file for {label}.",
        ) from exc
    try:
        parsed = json.loads(text)
    except json.JSONDecodeError as exc:
        raise ReplayRouteRefusalError(
            corrupt_code,
            f"{label} is not valid JSON: {exc}",
            f"Restore a valid JSON object file for {label}.",
        ) from exc
    if not isinstance(parsed, dict):
        raise ReplayRouteRefusalError(
            corrupt_code,
            f"{label} must be a JSON object",
            f"Pass a valid JSON object file for {label}.",
        )
    return text, hashlib.sha256(raw_bytes).hexdigest()


def load_migration_manifest(path: Path) -> AuditReplayMigrationManifest:
    """Load and SHA-256-verify a sealed `AuditReplayMigrationManifest` fail-closed."""
    text, _ = _read_regular_utf8_json_object(
        path,
        label="recipe manifest",
        missing_code="invalid_manifest",
        invalid_path_code="invalid_manifest",
        corrupt_code="invalid_manifest",
    )
    try:
        manifest = AuditReplayMigrationManifest.model_validate_json(text)
    except ValidationError as exc:
        raise ReplayRouteRefusalError(
            "invalid_manifest",
            f"Migration manifest failed schema v1 validation: {exc.errors()[0]['msg']}",
            "Provide an intact schema-1 AuditReplayMigrationManifest JSON file.",
        ) from exc
    expected_sha = compute_migration_manifest_sha256(manifest)
    if manifest.manifest_sha256 != expected_sha:
        raise ReplayRouteRefusalError(
            "invalid_manifest",
            f"Migration manifest SHA-256 mismatch: recorded {manifest.manifest_sha256[:16]} "
            f"!= computed {expected_sha[:16]}",
            "Restore the unmodified sealed migration manifest from git.",
        )
    return manifest


def resolve_recipe_binding(
    manifest: AuditReplayMigrationManifest,
    *,
    recipe_id: str,
    solver_id: str,
    replay_mode: str,
) -> AuditReplayRecipeV1:
    """Verify `recipe_id` exists in `manifest` and binds `(solver_id, replay_mode)`."""
    matched = next((r for r in manifest.recipes if r.recipe_id == recipe_id), None)
    if matched is None:
        raise ReplayRouteRefusalError(
            "unknown_recipe",
            f"Recipe id {recipe_id!r} not found in migration manifest {manifest.migration_id!r}",
            "Use a recipe_id declared in receipts/audit_replay/historical_verify_replay_v1.json.",
        )
    if matched.replay_mode is None:
        raise ReplayRouteRefusalError(
            "recipe_route_mismatch",
            f"Recipe {recipe_id!r} ({matched.solver_id}) has no standalone disk replay mode",
            "Run its migrated_solve_command; mandatory consumer replay runs inside solve.",
        )
    if matched.solver_id != solver_id or matched.replay_mode != replay_mode:
        raise ReplayRouteRefusalError(
            "recipe_route_mismatch",
            f"Recipe {recipe_id!r} expects solver={matched.solver_id!r} "
            f"mode={matched.replay_mode!r}, got solver={solver_id!r} mode={replay_mode!r}",
            "Match --solver and --mode to the sealed recipe entry.",
        )
    return matched


def verify_historical_audit_file(
    audit_dir: Path,
    *,
    historical_path: str,
    expected_sha256: str,
) -> None:
    """Verify that `<audit_dir>/<rel>` exists, is non-symlink, and matches `expected_sha256`."""
    if audit_dir.is_symlink() or not audit_dir.is_dir():
        raise ReplayRouteRefusalError(
            "historical_evidence_mismatch",
            f"Historical audit directory is missing or symlink: {audit_dir}",
            "Pass the read-only audit/ directory containing the unchanged historical files.",
        )
    rel = Path(historical_path.removeprefix("audit/"))
    resolved_root = audit_dir.resolve()
    cur = resolved_root
    for part in rel.parts:
        cur = cur / part
        if cur.is_symlink():
            raise ReplayRouteRefusalError(
                "historical_evidence_mismatch",
                f"Historical audit path traverses symlink: {cur}",
                "Keep historical audit files as regular non-symlink files.",
            )
    if not cur.is_file():
        raise ReplayRouteRefusalError(
            "historical_evidence_mismatch",
            f"Historical audit file missing under {audit_dir}: {historical_path}",
            "Restore the unchanged historical audit file.",
        )
    actual_sha = compute_sha256(cur)
    if actual_sha != expected_sha256:
        raise ReplayRouteRefusalError(
            "historical_evidence_mismatch",
            f"Historical audit file {historical_path!r} SHA-256 mismatch: "
            f"expected {expected_sha256[:16]} got {actual_sha[:16]}",
            "Never edit historical audit files; restore original bytes from git.",
        )


def run_versioned_replay_v1(
    *,
    solver_registry: SolverRegistry,
    solver_id: str,
    mode: str,
    receipt_path: Path,
    payload_path: Path,
    recipe_manifest_path: Path | None = None,
    recipe_id: str | None = None,
    historical_audit_dir: Path | None = None,
) -> ReplayReportV1:
    """Run one schema-1 replay strictly through `solver_registry.replay_check_for`."""
    if (recipe_manifest_path is None) != (recipe_id is None):
        raise ReplayRouteRefusalError(
            "incomplete_recipe_binding",
            "--recipe-manifest and --recipe-id must be supplied together",
            "Pass both --recipe-manifest and --recipe-id, or omit both.",
        )
    if historical_audit_dir is not None and recipe_manifest_path is None:
        raise ReplayRouteRefusalError(
            "incomplete_recipe_binding",
            "--historical-audit-dir requires both --recipe-manifest and --recipe-id",
            "Pass --recipe-manifest and --recipe-id alongside --historical-audit-dir.",
        )

    bound_recipe: AuditReplayRecipeV1 | None = None
    manifest_sha: str | None = None
    historical_verified = False
    if recipe_manifest_path is not None and recipe_id is not None:
        manifest = load_migration_manifest(recipe_manifest_path)
        bound_recipe = resolve_recipe_binding(
            manifest,
            recipe_id=recipe_id,
            solver_id=solver_id,
            replay_mode=mode,
        )
        manifest_sha = manifest.manifest_sha256
        if historical_audit_dir is not None:
            verify_historical_audit_file(
                historical_audit_dir,
                historical_path=bound_recipe.historical_path,
                expected_sha256=bound_recipe.historical_sha256,
            )
            historical_verified = True

    try:
        check = solver_registry.replay_check_for(solver_id, mode)
    except (UnknownSolverError, UnknownReplayModeError) as exc:
        raise ReplayRouteRefusalError(
            "unregistered_route",
            str(exc.args[0]),
            "Inspect registered solvers and replay modes with `math-engine solvers`.",
        ) from exc

    _receipt_text, receipt_sha = _read_regular_utf8_json_object(
        receipt_path,
        label="receipt",
        missing_code="missing_input",
        invalid_path_code="invalid_input_path",
        corrupt_code="corrupt_input",
    )
    _payload_text, payload_sha = _read_regular_utf8_json_object(
        payload_path,
        label="payload",
        missing_code="missing_input",
        invalid_path_code="invalid_input_path",
        corrupt_code="corrupt_input",
    )

    try:
        ok, detail = check(str(receipt_path), str(payload_path))
    except OSError as exc:
        raise ReplayRouteRefusalError(
            "io_error",
            f"Replay check hit I/O error (errno={exc.errno}) for {solver_id}/{mode}: {exc}",
            "Check disk space, permissions, and filesystem health, then rerun replay.",
        ) from exc
    except ValueError as exc:
        raise ReplayRouteRefusalError(
            "corrupt_input",
            f"Replay check could not parse input for {solver_id}/{mode}: {exc}",
            "Provide an intact receipt artifact and sealed request payload matching the solver.",
        ) from exc

    return ReplayReportV1(
        solver_id=solver_id,
        replay_mode=mode,
        receipt_path=str(receipt_path),
        receipt_sha256=receipt_sha,
        payload_path=str(payload_path),
        payload_sha256=payload_sha,
        verified=ok,
        detail=detail,
        recipe_id=bound_recipe.recipe_id if bound_recipe is not None else None,
        manifest_sha256=manifest_sha,
        historical_path=bound_recipe.historical_path if bound_recipe is not None else None,
        historical_sha256=bound_recipe.historical_sha256 if bound_recipe is not None else None,
        historical_file_verified=historical_verified,
    )
