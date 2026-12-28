"""Behavioral tests for SHA-256 canonical statement locking."""

from __future__ import annotations

import hashlib
from pathlib import Path

import pytest

from erdos_verifier.lock import (
    StatementLockError,
    compute_sha256,
    create_statement_lock,
    read_locked_lean_sources,
    verify_statement_lock,
)

DUMMY_MANIFEST_SHA = "a" * 64


def test_create_and_verify_statement_lock_roundtrip(tmp_path: Path) -> None:
    stmt = tmp_path / "Statement.lean"
    stmt.write_text("def Target : Prop := True\n", encoding="utf-8")
    dep = tmp_path / "Deps.lean"
    dep.write_text("def helper : Nat := 1\n", encoding="utf-8")

    expected_stmt_sha = hashlib.sha256(stmt.read_bytes()).hexdigest()
    lock = create_statement_lock(
        root_dir=tmp_path,
        problem_id="calib-1",
        variant="main",
        canonical_module="Statement",
        canonical_prop="Target",
        lean_toolchain="leanprover/lean4:v4.33.1",
        lake_manifest_sha256=DUMMY_MANIFEST_SHA,
        relative_paths=["Statement.lean", "Deps.lean"],
        primary_source_url="https://example.org/p1",
        primary_source_locator="Theorem 1",
    )

    assert [e.path for e in lock.statement_files] == ["Deps.lean", "Statement.lean"]
    assert lock.statement_files[1].sha256 == expected_stmt_sha
    locked_sources = read_locked_lean_sources(lock=lock, root_dir=tmp_path)
    assert tuple(entry.module for entry in locked_sources) == ("Deps", "Statement")
    assert locked_sources[1].source == "def Target : Prop := True\n"
    assert locked_sources[1].sha256 == expected_stmt_sha

    verify_statement_lock(
        lock=lock,
        root_dir=tmp_path,
        actual_lean_toolchain="leanprover/lean4:v4.33.1\n",
        actual_lake_manifest_sha256=DUMMY_MANIFEST_SHA,
    )


def test_verify_rejects_tampered_statement_bytes(tmp_path: Path) -> None:
    stmt = tmp_path / "Statement.lean"
    stmt.write_text("def Target : Prop := False\n", encoding="utf-8")
    lock = create_statement_lock(
        root_dir=tmp_path,
        problem_id="calib-tamper",
        variant="main",
        canonical_module="Statement",
        canonical_prop="Target",
        lean_toolchain="leanprover/lean4:v4.33.1",
        lake_manifest_sha256=DUMMY_MANIFEST_SHA,
        relative_paths=["Statement.lean"],
        primary_source_url="https://example.org/p1",
        primary_source_locator="Theorem 1",
    )

    stmt.write_text("def Target : Prop := True\n", encoding="utf-8")
    with pytest.raises(StatementLockError, match="STATEMENT_HASH_MISMATCH"):
        read_locked_lean_sources(lock=lock, root_dir=tmp_path)
    with pytest.raises(StatementLockError, match="STATEMENT_HASH_MISMATCH"):
        verify_statement_lock(
            lock=lock,
            root_dir=tmp_path,
            actual_lean_toolchain="leanprover/lean4:v4.33.1",
            actual_lake_manifest_sha256=DUMMY_MANIFEST_SHA,
        )
    stmt.unlink()
    with pytest.raises(StatementLockError, match="Locked file does not exist"):
        read_locked_lean_sources(lock=lock, root_dir=tmp_path)


def test_verify_rejects_toolchain_and_manifest_mismatch(tmp_path: Path) -> None:
    stmt = tmp_path / "Statement.lean"
    stmt.write_text("def Target : Prop := True\n", encoding="utf-8")
    lock = create_statement_lock(
        root_dir=tmp_path,
        problem_id="calib-pin",
        variant="main",
        canonical_module="Statement",
        canonical_prop="Target",
        lean_toolchain="leanprover/lean4:v4.33.1",
        lake_manifest_sha256=DUMMY_MANIFEST_SHA,
        relative_paths=["Statement.lean"],
        primary_source_url="https://example.org/p1",
        primary_source_locator="Theorem 1",
    )

    with pytest.raises(StatementLockError, match="Lean toolchain mismatch"):
        verify_statement_lock(
            lock=lock,
            root_dir=tmp_path,
            actual_lean_toolchain="leanprover/lean4:v4.32.0",
            actual_lake_manifest_sha256=DUMMY_MANIFEST_SHA,
        )

    with pytest.raises(StatementLockError, match=r"lake-manifest\.json SHA-256 mismatch"):
        verify_statement_lock(
            lock=lock,
            root_dir=tmp_path,
            actual_lean_toolchain="leanprover/lean4:v4.33.1",
            actual_lake_manifest_sha256="b" * 64,
        )


def test_lock_creation_rejects_invalid_paths_and_missing_files(tmp_path: Path) -> None:
    with pytest.raises(StatementLockError, match="At least one"):
        create_statement_lock(
            root_dir=tmp_path,
            problem_id="p",
            variant="v",
            canonical_module="M",
            canonical_prop="P",
            lean_toolchain="v4.33.1",
            lake_manifest_sha256=DUMMY_MANIFEST_SHA,
            relative_paths=[],
            primary_source_url="https://example.org",
            primary_source_locator="p1",
        )

    stmt = tmp_path / "A.lean"
    stmt.write_text("def x := 1\n", encoding="utf-8")
    with pytest.raises(StatementLockError, match="Duplicate path"):
        create_statement_lock(
            root_dir=tmp_path,
            problem_id="p",
            variant="v",
            canonical_module="M",
            canonical_prop="P",
            lean_toolchain="v4.33.1",
            lake_manifest_sha256=DUMMY_MANIFEST_SHA,
            relative_paths=["A.lean", "A.lean"],
            primary_source_url="https://example.org",
            primary_source_locator="p1",
        )

    with pytest.raises(StatementLockError, match="must be relative"):
        create_statement_lock(
            root_dir=tmp_path,
            problem_id="p",
            variant="v",
            canonical_module="M",
            canonical_prop="P",
            lean_toolchain="v4.33.1",
            lake_manifest_sha256=DUMMY_MANIFEST_SHA,
            relative_paths=[str(stmt)],
            primary_source_url="https://example.org",
            primary_source_locator="p1",
        )

    with pytest.raises(StatementLockError, match="escapes root"):
        create_statement_lock(
            root_dir=tmp_path,
            problem_id="p",
            variant="v",
            canonical_module="M",
            canonical_prop="P",
            lean_toolchain="v4.33.1",
            lake_manifest_sha256=DUMMY_MANIFEST_SHA,
            relative_paths=["../outside.lean"],
            primary_source_url="https://example.org",
            primary_source_locator="p1",
        )

    with pytest.raises(StatementLockError, match="does not exist"):
        compute_sha256(tmp_path / "missing.lean")
