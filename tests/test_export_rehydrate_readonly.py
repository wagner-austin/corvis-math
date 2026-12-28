"""Consumer-boundary and branch tests for unwritable export rehydration destinations."""

from __future__ import annotations

import ast
import errno
import hashlib
import json
import os
import shutil
from collections.abc import Sequence
from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256, create_statement_lock
from erdos_verifier.models import StatementLock
from erdos_verifier.sat_verify import CommandResult
from math_engine.adapters import export_rehydrate as er_mod
from math_engine.adapters import lean_verifier as lv_mod
from math_engine.adapters.export_rehydrate import (
    ExportManifestBundle,
    ExportManifestEntry,
    ExportRehydrateRefusalError,
    compute_export_manifest_sha256,
    rehydrate_export_entry,
    rehydrate_manifest_bundle,
)
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.adapters.lean_verifier import verify_shared_lean_proof
from math_engine.brain.state import (
    CampaignState,
    DualKernelReceipt,
    GoalDAG,
    GoalNode,
)
from math_engine.campaign_models import CampaignTargetSpec
from math_engine.cli import main as cli_main
from math_engine.exec_core.contracts import BudgetLedger
from math_engine.scorecard_models import LedgerIntegrityError

PIN = "sha256:" + "6b" * 32
HEX64_A = "a" * 64
HEX64_B = "b" * 64
NDJ_BYTES = b'{"ok":true,"kernel":"nanoda"}\n'
NDJ_SHA = hashlib.sha256(NDJ_BYTES).hexdigest()


def _snapshot_hashes(paths: tuple[Path, ...]) -> dict[Path, str | None]:
    return {p: compute_sha256(p) if p.is_file() else None for p in paths}


def _build_fixture(
    tmp_path: Path,
) -> tuple[Path, Path, Path, ExportManifestEntry, ExportManifestEntry, tuple[Path, ...]]:
    lean_base = tmp_path / "lean_base"
    lean_base.mkdir()
    (lean_base / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
    (lean_base / "lake-manifest.json").write_text('{"v":1}\n', encoding="utf-8")

    cdir = tmp_path / "campaigns" / "c1"
    art_dir = cdir / "second_kernel_artifacts"
    art_dir.mkdir(parents=True)
    (cdir / "Statement.lean").write_text("def P : Prop := True\n", encoding="utf-8")
    (cdir / "Proof.lean").write_text("import Statement\ntheorem p : P := trivial\n", "utf-8")
    lock = create_statement_lock(
        root_dir=cdir,
        problem_id="p1",
        variant="main",
        primary_source_url="https://example.test/p1",
        primary_source_locator="1",
        canonical_module="Statement",
        canonical_prop="P",
        lean_toolchain="leanprover/lean4:v4.33.1",
        lake_manifest_sha256=compute_sha256(lean_base / "lake-manifest.json"),
        relative_paths=("Statement.lean",),
    )
    cfg_p = art_dir / "nanoda_config.json"
    cfg_p.write_text('{"export_file_path":"_TargetExport.ndjson"}\n', encoding="utf-8")
    out_p = art_dir / "nanoda.stdout.txt"
    out_p.write_text("SUCCESS\n", encoding="utf-8")
    spec = CampaignTargetSpec(
        slug="c1",
        problem_id="p1",
        statement_summary="P",
        canonical_writer_host="worker-a",
        canonical_module="Statement",
        canonical_prop="P",
        statement_relative_paths=("Statement.lean",),
        primary_source_url="https://example.test/p1",
        primary_source_locator="1",
        prior_art_query="p1",
        proof_file_rel="Proof.lean",
        proof_module="Proof",
        proof_declaration="p",
    )
    spec_p = cdir / "spec.json"
    spec_p.write_text(spec.model_dump_json(), encoding="utf-8")
    state = CampaignState(
        slug="c1",
        canonical_writer_host="worker-a",
        statement_lock=lock,
        goal_dag=GoalDAG(
            root_id="root",
            nodes=(GoalNode(node_id="root", kind="root", status="open", statement="P"),),
        ),
        budget_ledger=BudgetLedger(
            max_actions=10, max_wall_seconds=60.0, max_storage_bytes=1024, max_tokens=100
        ),
        dual_kernel_receipt=DualKernelReceipt(
            statement_sha256=HEX64_A,
            lock_closure_sha256=HEX64_B,
            proof_artifact_sha256=compute_sha256(cdir / "Proof.lean"),
            primary_lean_passed=True,
            stock_replay_passed=True,
            all_owned_expr_passed=True,
            second_kernel_status="PASS",
            second_kernel_detail="ok",
            dual_kernel_certified=True,
            export_ndjson_sha256=NDJ_SHA,
            config_json_sha256=compute_sha256(cfg_p),
            kernel_stdout_sha256=compute_sha256(out_p),
            retained_artifact_dir="second_kernel_artifacts",
        ),
    )
    state_p = cdir / "state.json"
    state_p.write_text(state.model_dump_json(), encoding="utf-8")

    demo_dir = tmp_path / "demo"
    demo_dir.mkdir()
    (demo_dir / "Statement.lean").write_text("def P : Prop := True\n", encoding="utf-8")
    (demo_dir / "Proof.lean").write_text("import Statement\ntheorem p : P := trivial\n", "utf-8")
    (demo_dir / "lock.json").write_text(
        StatementLock.model_validate_json(lock.model_dump_json()).model_dump_json(),
        encoding="utf-8",
    )

    e1 = ExportManifestEntry(
        target_id="campaign:c1",
        kind="campaign",
        target_dir_rel="campaigns/c1",
        export_rel_path="campaigns/c1/second_kernel_artifacts/_TargetExport.ndjson",
        export_ndjson_sha256=NDJ_SHA,
        export_bytes=len(NDJ_BYTES),
        pinned_image_digest=PIN,
    )
    e2 = ExportManifestEntry(
        target_id="lean_demo:d1",
        kind="lean_demo",
        target_dir_rel="demo",
        export_rel_path="demo/out/_TargetExport.ndjson",
        export_ndjson_sha256=NDJ_SHA,
        export_bytes=len(NDJ_BYTES),
        pinned_image_digest=PIN,
        lock_rel_path="demo/lock.json",
        statement_root_rel="demo",
        proof_rel_path="demo/Proof.lean",
        proof_module="Proof",
        proof_declaration="p",
    )
    prov = ExportManifestBundle(
        pinned_image_digest=PIN, entries=(e1, e2), manifest_sha256="0" * 64
    )
    bundle = prov.model_copy(update={"manifest_sha256": compute_export_manifest_sha256(prov)})
    man_p = tmp_path / "manifest.json"
    man_p.write_text(bundle.model_dump_json(indent=2) + "\n", encoding="utf-8")

    tracked = (state_p, spec_p, cfg_p, out_p, tmp_path / e1.export_rel_path)
    return man_p, lean_base, cdir, e1, e2, tracked


def _fake_verify_lean(**kwargs: object) -> SharedLeanVerificationReport:
    out_dir = kwargs["second_kernel_artifact_dir"]
    assert isinstance(out_dir, Path)
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "_TargetExport.ndjson").write_bytes(NDJ_BYTES)
    return SharedLeanVerificationReport(
        problem_id="p1",
        canonical_prop="P",
        proof_module="Proof",
        proof_declaration="p",
        lock_verified=True,
        static_findings=(),
        all_owned_expr_passed=True,
        stock_replay_passed=True,
        passed=True,
        stdout="",
        stderr="",
    )


def _run_rehydrate_cli(
    manifest: Path,
    repo_root: Path,
    lean_base: Path,
    *,
    target_id: str | None = None,
    digest: str = PIN,
) -> list[str]:
    argv = [
        "export",
        "rehydrate",
        "--manifest",
        str(manifest),
        "--repo-root",
        str(repo_root),
        "--lean-base-dir",
        str(lean_base),
        "--executing-image-digest",
        digest,
    ]
    if target_id is not None:
        argv.extend(["--target-id", target_id])
    return argv


def test_cli_refuses_readonly_filesystem_without_mutating_state_or_prior_export(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    man_p, lean_base, _cdir, e1, _e2, tracked = _build_fixture(tmp_path)
    dest = tmp_path / e1.export_rel_path
    dest.write_bytes(b"prior-export-sentinel\n")
    before = _snapshot_hashes(tracked)

    called = False

    def _never_called(**_kwargs: object) -> SharedLeanVerificationReport:
        nonlocal called
        called = True
        return _fake_verify_lean(**_kwargs)

    monkeypatch.setattr(er_mod, "verify_shared_lean_proof", _never_called)
    monkeypatch.setattr(er_mod, "_is_readonly_filesystem", lambda _p: True)

    rc = cli_main(_run_rehydrate_cli(man_p, tmp_path, lean_base, target_id="campaign:c1"))
    io = capsys.readouterr()

    resolved_dest = dest.resolve()
    expected_err = (
        "EXPORT_REHYDRATE_REFUSED code=DESTINATION_UNWRITABLE target=campaign:c1 "
        f"destination={resolved_dest} "
        f"detail=read-only filesystem at {resolved_dest.parent} "
        "action=run make rehydrate TARGET=campaign:c1, which mounts campaigns/c1 writable "
        f"through scripts/run_in_container.py --writable-subdir, or make {resolved_dest.parent} "
        "writable; campaign state, certificate metadata, and any previous destination were "
        "left unchanged\n"
    )
    assert rc == 2
    assert io.out == ""
    assert io.err == expected_err
    assert not called
    assert _snapshot_hashes(tracked) == before


def test_cli_refuses_readonly_directory_permissions_and_missing_parent_ancestor(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    man_p, lean_base, cdir, e1, e2, tracked = _build_fixture(tmp_path)
    art_dir = cdir / "second_kernel_artifacts"
    dest = tmp_path / e1.export_rel_path
    dest.write_bytes(b"keep-existing-bytes\n")
    before = _snapshot_hashes(tracked)
    demo_dir = tmp_path / "demo"
    monkeypatch.setattr(er_mod, "verify_shared_lean_proof", _fake_verify_lean)

    # Case 1: existing destination directory with 0o555 mode (also guard non-writable via os.access)
    art_dir.chmod(0o555)
    try:
        rc = cli_main(_run_rehydrate_cli(man_p, tmp_path, lean_base, target_id="campaign:c1"))
        io = capsys.readouterr()
    finally:
        art_dir.chmod(0o755)

    assert rc == 2
    assert io.out == ""
    assert io.err.count("\n") == 1
    assert "EXPORT_REHYDRATE_REFUSED code=DESTINATION_UNWRITABLE target=campaign:c1" in io.err
    assert "not writable" in io.err
    assert _snapshot_hashes(tracked) == before
    assert list(art_dir.glob(".tmp_rehydrate_*")) == []
    assert list(art_dir.glob(".bak_rehydrate_*")) == []

    # Case 2: non-existent destination parent under read-only ancestor `demo/`
    demo_dir.chmod(0o555)
    try:
        rc_demo = cli_main(
            _run_rehydrate_cli(man_p, tmp_path, lean_base, target_id="lean_demo:d1")
        )
        io_demo = capsys.readouterr()
    finally:
        demo_dir.chmod(0o755)

    assert rc_demo == 2
    assert io_demo.out == ""
    assert "EXPORT_REHYDRATE_REFUSED code=DESTINATION_UNWRITABLE target=lean_demo:d1" in io_demo.err
    assert not (tmp_path / e2.export_rel_path).parent.exists()


def test_refuses_directory_destination_and_nondir_ancestor_and_multi_entry_preflight(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    man_p, lean_base, _cdir, e1, e2, _tracked = _build_fixture(tmp_path)
    monkeypatch.setattr(er_mod, "verify_shared_lean_proof", _fake_verify_lean)

    # Destination itself is a directory (refused at bundle preflight / CLI boundary)
    dest1 = tmp_path / e1.export_rel_path
    dest1.mkdir()
    rc_dir = cli_main(_run_rehydrate_cli(man_p, tmp_path, lean_base, target_id="campaign:c1"))
    io_dir = capsys.readouterr()
    assert rc_dir == 2
    assert io_dir.out == ""
    assert "EXPORT_REHYDRATE_REFUSED code=DESTINATION_UNWRITABLE target=campaign:c1" in io_dir.err
    assert "export destination is a directory" in io_dir.err
    dest1.rmdir()

    # Ancestor component is a regular file (not a directory)
    bad_parent = tmp_path / "demo" / "out"
    bad_parent.write_text("file-blocking-dir\n", encoding="utf-8")
    sentinel1 = b"must-not-be-touched-on-multi-entry-refusal\n"
    dest1.write_bytes(sentinel1)

    # Multi-entry bundle run refuses before mutating entry 1 even though entry 1 is writable
    rc = cli_main(_run_rehydrate_cli(man_p, tmp_path, lean_base, target_id=None))
    io = capsys.readouterr()
    assert rc == 2
    assert io.out == ""
    assert "EXPORT_REHYDRATE_REFUSED code=DESTINATION_UNWRITABLE target=lean_demo:d1" in io.err
    assert "ancestor is not a directory" in io.err
    assert dest1.read_bytes() == sentinel1
    assert not (tmp_path / e2.export_rel_path).is_file()


def test_publish_time_oserror_cleans_up_temp_files_and_preserves_destination(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    man_p, lean_base, cdir, e1, _e2, tracked = _build_fixture(tmp_path)
    art_dir = cdir / "second_kernel_artifacts"
    dest = tmp_path / e1.export_rel_path
    sentinel = b"existing-good-bytes\n"
    dest.write_bytes(sentinel)
    before = _snapshot_hashes(tracked)
    monkeypatch.setattr(er_mod, "verify_shared_lean_proof", _fake_verify_lean)

    # Case A: copyfile fails before creating sibling_stage (e.g. TOCTOU EROFS)
    def _erofs_copy(_src: object, _dst: object) -> object:
        raise OSError(errno.EROFS, "Read-only file system", str(dest))

    monkeypatch.setattr(shutil, "copyfile", _erofs_copy)
    with pytest.raises(ExportRehydrateRefusalError) as exc_info:
        rehydrate_export_entry(
            e1, repo_root=tmp_path, lean_base_dir=lean_base, executing_image_digest=PIN
        )
    assert exc_info.value.code == "DESTINATION_UNWRITABLE"
    assert isinstance(exc_info.value.__cause__, OSError)
    assert _snapshot_hashes(tracked) == before
    assert list(art_dir.glob(".tmp_rehydrate_*")) == []
    assert list(art_dir.glob(".bak_rehydrate_*")) == []

    # Case B: os.replace fails AFTER both sibling_stage and backup were written
    monkeypatch.undo()
    monkeypatch.setattr(er_mod, "verify_shared_lean_proof", _fake_verify_lean)

    def _erofs_replace(_src: object, _dst: object) -> None:
        raise OSError(errno.EROFS, "Read-only file system", str(dest))

    monkeypatch.setattr(os, "replace", _erofs_replace)
    rc = cli_main(_run_rehydrate_cli(man_p, tmp_path, lean_base, target_id="campaign:c1"))
    io = capsys.readouterr()
    assert rc == 2
    assert io.out == ""
    assert "EXPORT_REHYDRATE_REFUSED code=DESTINATION_UNWRITABLE target=campaign:c1" in io.err
    assert "Read-only file system" in io.err
    assert _snapshot_hashes(tracked) == before
    assert list(art_dir.glob(".tmp_rehydrate_*")) == []
    assert list(art_dir.glob(".bak_rehydrate_*")) == []


def test_writable_positive_and_integrity_refusals_remain_intact(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    man_p, lean_base, _cdir, e1, _e2, tracked = _build_fixture(tmp_path)
    dest = tmp_path / e1.export_rel_path
    monkeypatch.setattr(er_mod, "verify_shared_lean_proof", _fake_verify_lean)

    # Positive CLI run succeeds with exact hash and preserves state/metadata
    before_meta = _snapshot_hashes(tracked[:-1])
    rc = cli_main(_run_rehydrate_cli(man_p, tmp_path, lean_base, target_id="campaign:c1"))
    io = capsys.readouterr()
    assert rc == 0
    assert io.err == ""
    assert (
        io.out
        == f"EXPORT_REHYDRATE target=campaign:c1 exact=True bundle_ok=True sha={NDJ_SHA}\n"
    )
    assert compute_sha256(dest) == NDJ_SHA
    assert _snapshot_hashes(tracked[:-1]) == before_meta

    # Integrity refusals (tampered manifest, wrong image pin, unknown target) still refuse before
    # destination writability checks even on a read-only filesystem.
    monkeypatch.setattr(er_mod, "_is_readonly_filesystem", lambda _p: True)
    with pytest.raises(LedgerIntegrityError, match="image pin mismatch"):
        rehydrate_manifest_bundle(
            man_p,
            repo_root=tmp_path,
            lean_base_dir=lean_base,
            target_id="campaign:c1",
            executing_image_digest="sha256:" + "00" * 32,
        )
    with pytest.raises(ValueError, match="not found"):
        rehydrate_manifest_bundle(
            man_p,
            repo_root=tmp_path,
            lean_base_dir=lean_base,
            target_id="campaign:missing",
            executing_image_digest=PIN,
        )
    tampered = tmp_path / "tampered.json"
    raw = json.loads(man_p.read_text(encoding="utf-8"))
    raw["entries"][0]["export_bytes"] = 999
    tampered.write_text(json.dumps(raw), encoding="utf-8")
    with pytest.raises(LedgerIntegrityError, match="SHA-256 mismatch"):
        rehydrate_manifest_bundle(
            tampered,
            repo_root=tmp_path,
            lean_base_dir=lean_base,
            target_id="campaign:c1",
            executing_image_digest=PIN,
        )


def test_sealed_proof_rehydrate_core_policy_tamper_refusal_and_broken_invariant(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Sealed proof with private structure passes audit; 1-byte drift/unsealed refuse."""
    _man_p, lean_base, cdir, e1, e2, _tracked = _build_fixture(tmp_path)
    proof_src = (
        "import Statement\n"
        "private structure Aux where\n"
        "  ok : True\n"
        "theorem p : P := trivial\n"
    )
    proof_path = cdir / "Proof.lean"
    proof_path.write_text(proof_src, encoding="utf-8")
    proof_sha = compute_sha256(proof_path)
    st_init = CampaignState.model_validate_json((cdir / "state.json").read_bytes())
    assert st_init.statement_lock is not None
    lock = st_init.statement_lock

    invoked: list[tuple[str, ...]] = []

    def _sentinel_cmd(cmd: Sequence[str]) -> CommandResult:
        invoked.append(tuple(cmd))
        if "--role" in cmd and cmd[cmd.index("--role") + 1] == "statement":
            return CommandResult(0, "", "")
        if "--core" not in cmd:
            from erdos_verifier.lean_frontend_models import FrontendResult

            refusal = FrontendResult(
                status="refused",
                options=None,
                command_heartbeats=(),
                diagnostics=(),
                findings=(
                    ("FORBIDDEN_DECLARATION", "declaration", 2, "Lean.Parser.Command.structure"),
                ),
                errors=(),
                command_ast_sha256=(),
                elapsed_seconds=0.01,
                stdout="",
                stderr="",
            )
            return CommandResult(1, refusal.model_dump_json(), "")
        return CommandResult(1, "", "lean-invoked-sentinel")

    # 1) Unsealed proof with `private structure` is refused under strict policy (`--core` absent).
    rep_unsealed = verify_shared_lean_proof(
        lock=lock,
        statement_root=cdir,
        proof_file=proof_path,
        proof_module="Proof",
        proof_declaration="p",
        lean_base_dir=lean_base,
        run_cmd=_sentinel_cmd,
    )
    assert rep_unsealed.passed is False
    assert rep_unsealed.failure_reason == "STATIC_AUDIT_FAILED"
    assert any(f.rule == "FORBIDDEN_DECLARATION" for f in rep_unsealed.static_findings)
    assert len(invoked) == 2 and "--core" not in invoked[-1]

    # 2) Sealed proof with exact matching SHA-256 passes `--core` to the native frontend.
    invoked.clear()
    rep_sealed = verify_shared_lean_proof(
        lock=lock,
        statement_root=cdir,
        proof_file=proof_path,
        proof_module="Proof",
        proof_declaration="p",
        lean_base_dir=lean_base,
        run_cmd=_sentinel_cmd,
        sealed_proof_sha256=proof_sha,
    )
    assert rep_sealed.static_findings == ()
    assert rep_sealed.failure_reason != "SEALED_PROOF_HASH_MISMATCH"
    assert len(invoked) == 2 and "--core" in invoked[-1]

    # 3) One changed byte refuses SEALED_PROOF_HASH_MISMATCH BEFORE Lean runs!
    invoked.clear()
    proof_path.write_text(proof_src + " ", encoding="utf-8")
    rep_drift = verify_shared_lean_proof(
        lock=lock,
        statement_root=cdir,
        proof_file=proof_path,
        proof_module="Proof",
        proof_declaration="p",
        lean_base_dir=lean_base,
        run_cmd=_sentinel_cmd,
        sealed_proof_sha256=proof_sha,
    )
    assert rep_drift.passed is False
    assert rep_drift.failure_reason == "SEALED_PROOF_HASH_MISMATCH"
    assert invoked == []

    # 4) Broken-invariant: bypassing the proof hash comparison lets the 1-byte tamper reach Lean!
    monkeypatch.setattr(
        lv_mod,
        "compute_sha256",
        lambda p: proof_sha if p == proof_path else compute_sha256(p),
    )
    rep_broken = verify_shared_lean_proof(
        lock=lock,
        statement_root=cdir,
        proof_file=proof_path,
        proof_module="Proof",
        proof_declaration="p",
        lean_base_dir=lean_base,
        run_cmd=_sentinel_cmd,
        sealed_proof_sha256=proof_sha,
    )
    assert rep_broken.failure_reason != "SEALED_PROOF_HASH_MISMATCH"
    assert len(invoked) == 1
    monkeypatch.undo()

    # 5) rehydrate_export_entry passes state.sealed_artifact_sha256 ONLY on campaign branch;
    #    non-campaign entries and seal-less campaigns stay on strict untrusted policy.
    proof_path.write_text(proof_src, encoding="utf-8")
    seen_seals: list[str | None] = []

    def _capture_verify(**kwargs: object) -> SharedLeanVerificationReport:
        seal = kwargs.get("sealed_proof_sha256")
        assert seal is None or isinstance(seal, str)
        seen_seals.append(seal)
        return _fake_verify_lean(**kwargs)

    monkeypatch.setattr(er_mod, "verify_shared_lean_proof", _capture_verify)
    st = CampaignState.model_validate_json((cdir / "state.json").read_text(encoding="utf-8"))
    (cdir / "state.json").write_text(
        st.model_copy(update={"sealed_artifact_sha256": proof_sha}).model_dump_json(indent=2),
        encoding="utf-8",
    )
    r_camp = rehydrate_export_entry(
        e1, repo_root=tmp_path, lean_base_dir=lean_base, executing_image_digest=PIN
    )
    assert r_camp.exact_match is True and seen_seals == [proof_sha]

    seen_seals.clear()
    (cdir / "state.json").write_text(
        st.model_copy(update={"sealed_artifact_sha256": None}).model_dump_json(indent=2),
        encoding="utf-8",
    )
    rehydrate_export_entry(
        e1, repo_root=tmp_path, lean_base_dir=lean_base, executing_image_digest=PIN
    )
    assert seen_seals == [None]

    seen_seals.clear()
    rehydrate_export_entry(
        e2, repo_root=tmp_path, lean_base_dir=lean_base, executing_image_digest=PIN
    )
    assert seen_seals == [None]


def test_proof_command_and_rehydrate_pass_sealed_proof_sha256() -> None:
    repo_root = Path(__file__).resolve().parents[1]
    callers: dict[str, int] = {}
    seal_callers: dict[str, int] = {}

    for base in ("src", "scripts"):
        for py in sorted((repo_root / base).rglob("*.py")):
            rel = py.relative_to(repo_root).as_posix()
            tree = ast.parse(py.read_text(encoding="utf-8"), filename=rel)
            for node in ast.walk(tree):
                if not isinstance(node, ast.Call):
                    continue
                fn = node.func
                name = (
                    fn.id
                    if isinstance(fn, ast.Name)
                    else (fn.attr if isinstance(fn, ast.Attribute) else None)
                )
                if name != "verify_shared_lean_proof":
                    continue
                callers[rel] = callers.get(rel, 0) + 1
                if any(kw.arg == "sealed_proof_sha256" for kw in node.keywords):
                    seal_callers[rel] = seal_callers.get(rel, 0) + 1

    expected_callers = {
        "scripts/check_proof.py": 1,
        "src/math_engine/adapters/export_rehydrate.py": 2,
        "src/math_engine/solvers/graph_sms_lean_bridge.py": 2,
        "src/math_engine/solvers/sat_lrat_lean.py": 1,
    }
    assert callers == expected_callers
    assert seal_callers == {
        "scripts/check_proof.py": 1,
        "src/math_engine/adapters/export_rehydrate.py": 1,
    }


def test_export_pin_success_and_non_unique_target_refusal(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """export_pin returns pinned digest+dir for one entry and refuses non-unique selections."""
    import math_engine.adapters.export_rehydrate as er_mod
    from math_engine.adapters.export_rehydrate import export_pin
    from math_engine.scorecard_models import LedgerIntegrityError

    e1 = ExportManifestEntry(
        target_id="t1",
        kind="campaign",
        target_dir_rel="campaigns/t1",
        export_rel_path="second_kernel/_TargetExport.ndjson",
        export_ndjson_sha256="a" * 64,
        export_bytes=128,
        pinned_image_digest=PIN,
        proof_module="Proof",
        proof_declaration="thm",
    )
    bundle = ExportManifestBundle(
        pinned_image_digest=PIN,
        entries=(e1,),
        manifest_sha256="b" * 64,
    )
    monkeypatch.setattr(er_mod, "load_export_manifest_bundle", lambda _p: bundle)
    monkeypatch.setattr(er_mod, "select_export_entries", lambda _b, _t, _p: (e1,))
    pin = export_pin(tmp_path / "m.json", "t1")
    assert pin.image_digest == PIN and pin.target_dir_rel == "campaigns/t1"

    monkeypatch.setattr(er_mod, "select_export_entries", lambda _b, _t, _p: (e1, e1))
    with pytest.raises(LedgerIntegrityError, match="names 2 entries"):
        export_pin(tmp_path / "m.json", "t1")
