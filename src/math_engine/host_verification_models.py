"""Strict Pydantic v2 schemas for host-written kernel and exact-witness verification receipts."""

from __future__ import annotations

from typing import Literal

from pydantic import BaseModel, Field

from math_engine.exec_core.contracts import STRICT_CONFIG


class HostKernelVerificationReceipt(BaseModel):
    """Strict schema for host-written `host_kernel_verification.json`."""

    model_config = STRICT_CONFIG

    schema_version: Literal[2]
    verified: bool
    target_declaration: str = Field(min_length=1)
    export_ndjson_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    proof_blob_sha256: str = Field(
        pattern=r"^[0-9a-f]{64}$",
        description=(
            "SHA-256 of the sealed source blob named by state.json, hashed by the host; "
            "this records the sealed source this bundle names and does not mean the host "
            "compiled the export from it (statement and axioms are checked on the export)."
        ),
    )
    statement_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    statement_ref_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    core_ref_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    axioms: tuple[str, ...]
    forbidden_constants_checked: tuple[str, ...]
    statement_closure_excluded_premises: tuple[str, ...]
    checked_constants_count: int = Field(ge=1)
    detail: str = Field(min_length=1)
    verified_utc: str = Field(min_length=1)


class HostExactWitnessVerificationReceipt(BaseModel):
    """Strict schema for host-written `host_exact_witness_verification.json`."""

    model_config = STRICT_CONFIG

    schema_version: Literal[1]
    verified: bool
    problem_id: str = Field(min_length=1)
    witness_rel_path: str = Field(min_length=1)
    witness_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    verifier_cmd: tuple[str, ...] = Field(min_length=1)
    detail: str = Field(min_length=1)
    verified_utc: str = Field(min_length=1)
