"""Strict Pydantic v2 boundary models for the corvis-math verification harness."""

from __future__ import annotations

from typing import Literal

from pydantic import BaseModel, ConfigDict, Field

STRICT_CONFIG = ConfigDict(strict=True, extra="forbid", frozen=True)


class FileHashEntry(BaseModel):
    """Relative path and immutable SHA-256 hex digest of a locked file."""

    model_config = STRICT_CONFIG

    path: str = Field(min_length=1)
    sha256: str = Field(pattern=r"^[0-9a-f]{64}$")


class StatementLock(BaseModel):
    """Immutable SHA-256 lock over a canonical problem statement and its dependencies."""

    model_config = STRICT_CONFIG

    problem_id: str = Field(min_length=1)
    variant: str = Field(min_length=1)
    canonical_module: str = Field(min_length=1)
    canonical_prop: str = Field(min_length=1)
    lean_toolchain: str = Field(min_length=1)
    lake_manifest_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    statement_files: tuple[FileHashEntry, ...] = Field(min_length=1)
    primary_source_url: str = Field(min_length=1)
    primary_source_locator: str = Field(min_length=1)


class LeanAuditFinding(BaseModel):
    """Single static-audit violation detected in Lean source code."""

    model_config = STRICT_CONFIG

    file_path: str = Field(min_length=1)
    line: int = Field(ge=1)
    rule: str = Field(min_length=1)
    token: str = Field(min_length=1)
    excerpt: str = Field(min_length=1)


class AxiomCheckResult(BaseModel):
    """Parsed result of `#print axioms <decl>` from Lean kernel output."""

    model_config = STRICT_CONFIG

    declaration: str = Field(min_length=1)
    axioms: tuple[str, ...]
    disallowed_axioms: tuple[str, ...]
    passed: bool


class SatVerificationReport(BaseModel):
    """Verification verdict for a SAT/exact-arithmetic witness or UNSAT certificate."""

    model_config = STRICT_CONFIG

    problem_id: str = Field(min_length=1)
    mode: Literal["sat_witness", "unsat_drat", "unsat_lrat"]
    cnf_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    solver_exit_code: int
    witness_verified: bool
    proof_sha256: str | None = None
    proof_checker_exit_code: int | None = None
    proof_checker_stdout: str | None = None
    independent_check_detail: str
    passed: bool
