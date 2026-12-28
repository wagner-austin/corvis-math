"""Outer CLI boundary and manifest-integrity tests for `math-engine replay v1`.

Exercises:
- Permanent removal of `--verify-replay` on `math-engine solve` (still exit 2, no alias/shim).
- Exact documented `OPERATING_GUIDE.md` migration of historical recipe `p2_c0e3_sat_drat`
  (`audit/phase1-4cc6/test_p2_c0e3_8eac.py`) through real subprocess `solve` + `replay v1`.
- Positive standalone replay of a retained on-disk receipt (`phase5a_nauty_runs`).
- Spy-wrapped `SolverRegistry` proving dispatch goes strictly through `replay_check_for`.
- Typed fail-closed `REPLAY_REFUSED` (exit 2) on missing, symlinked, non-UTF-8, corrupt,
  unregistered, incomplete, or mismatched inputs and tampered historical files (sentinel intact).
- Semantic `REPLAY_REJECTED` (exit 1) on forged mathematical witnesses (sentinel intact).
- Single-owner sealed manifest (`receipts/audit_replay/historical_verify_replay_v1.json`)
  consistency with `build_default_solver_registry()` and unchanged historical `audit/` hashes.
"""

from __future__ import annotations

import errno
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest
from pydantic import ValidationError

from math_engine.audit_replay import (
    AuditReplayMigrationManifest,
    AuditReplayRecipeV1,
    HistoricalAuditFileRecord,
    ReplayReportV1,
    ReplayRouteRefusalError,
    compute_migration_manifest_sha256,
    load_migration_manifest,
    run_versioned_replay_v1,
    verify_historical_audit_file,
)
from math_engine.cli import main as cli_main
from math_engine.cli_replay import _validate_json_object
from math_engine.solvers import (
    ReceiptReplay,
    ReplayMode,
    SatDratSolverPlugin,
    SatProblemSpec,
    SolverRegistration,
    SolverRegistry,
    UnknownSolverError,
    build_default_solver_registry,
)
from math_engine.solvers.contracts import ClaimScope, SolverOutcomeStatus, SolverResult
from math_engine.solvers.receipt_verify_formal import SAT_DRAT_RECEIPT_REPLAY

REPO_ROOT = Path(__file__).resolve().parent.parent


def _build_synthetic_nauty_receipt(tmp_path: Path) -> tuple[Path, Path]:
    from math_engine.solvers import GraphNautySpec

    spec = GraphNautySpec(
        vertices=5,
        mode="ramsey_avoid",
        clique_size=3,
        indep_size=3,
        class_coverage_justification="Synthetic Ramsey(3,3) on 5 vertices.",
    )
    payload = tmp_path / "nauty_payload.json"
    payload.write_text(spec.model_dump_json(), encoding="utf-8")
    work = tmp_path / "nauty_work"
    out = tmp_path / "nauty_out.json"
    assert (
        cli_main(
            [
                "solve",
                "--solver",
                "graph_nauty_isomorph_free",
                "--problem-key",
                "cal:nauty_ramsey_5",
                "--payload",
                str(payload),
                "--work-dir",
                str(work),
                "--out",
                str(out),
            ]
        )
        == 0
    )
    return work / "graph_nauty_artifact.json", work / "solver_input_payload.json"


def _subproc_env() -> dict[str, str]:
    src_dir = str(REPO_ROOT / "src")
    return {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONPATH": src_dir}


def _run_cli_subprocess(argv: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-m", "math_engine", *argv],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        env=_subproc_env(),
        check=False,
    )


def _seal_manifest(manifest: AuditReplayMigrationManifest) -> AuditReplayMigrationManifest:
    return manifest.model_copy(
        update={"manifest_sha256": compute_migration_manifest_sha256(manifest)}
    )


def _sat_spec() -> SatProblemSpec:
    return SatProblemSpec(
        num_vars=2,
        base_clauses=((1, 2), (-1, 2)),
        symmetry_clauses=(),
        symmetry_justification="No symmetry clauses.",
        encoding_bridge_note="Small satisfiable CNF for replay v1 boundary test.",
    )


def test_removed_verify_replay_flag_still_exits_two_at_subprocess_cli(tmp_path: Path) -> None:
    """Confirm no alias or hidden re-add of `--verify-replay` exists on `math-engine solve`."""
    payload = tmp_path / "payload.json"
    payload.write_text(_sat_spec().model_dump_json(), encoding="utf-8")
    proc = _run_cli_subprocess(
        [
            "solve",
            "--solver",
            "sat_drat_symmetry",
            "--problem-key",
            "erdos:963",
            "--payload",
            str(payload),
            "--work-dir",
            str(tmp_path / "work"),
            "--out",
            str(tmp_path / "result.json"),
            "--verify-replay",
        ]
    )
    assert proc.returncode == 2
    assert proc.stdout == ""
    assert "unrecognized arguments: --verify-replay" in proc.stderr
    assert not (tmp_path / "result.json").exists()


def test_historical_recipe_runs_as_documented_at_outer_cli_boundary(tmp_path: Path) -> None:
    audit_dir = tmp_path / "hist_audit"
    probe_file = audit_dir / "phase1" / "probe.py"
    probe_file.parent.mkdir(parents=True)
    probe_bytes = b"# synthetic historical probe --verify-replay\n"
    probe_file.write_bytes(probe_bytes)
    probe_sha = hashlib.sha256(probe_bytes).hexdigest()
    manifest = _seal_manifest(
        AuditReplayMigrationManifest(
            migration_id="synthetic-v1",
            removed_in_commit="2" * 40,
            historical_files=(
                HistoricalAuditFileRecord(
                    historical_path="audit/phase1/probe.py",
                    historical_sha256=probe_sha,
                    file_kind="pytest_probe",
                    recipe_ids=("p2_c0e3_sat_drat",),
                ),
            ),
            recipes=(
                AuditReplayRecipeV1(
                    recipe_id="p2_c0e3_sat_drat",
                    historical_path="audit/phase1/probe.py",
                    historical_sha256=probe_sha,
                    historical_command="python3 -m math_engine solve --verify-replay",
                    solver_id="sat_drat_symmetry",
                    replay_mode="sat_model",
                    migrated_solve_command=(
                        "python3 -m math_engine solve --solver sat_drat_symmetry"
                    ),
                    migrated_replay_command=(
                        "python3 -m math_engine replay v1 --solver sat_drat_symmetry"
                    ),
                    notes="Synthetic recipe for outer CLI boundary replay.",
                ),
            ),
            manifest_sha256="0" * 64,
        )
    )
    manifest_path = tmp_path / "historical_verify_replay_v1.json"
    manifest_path.write_text(manifest.model_dump_json(indent=2) + "\n", encoding="utf-8")
    recipe = manifest.recipes[0]

    payload = tmp_path / "payload.json"
    payload.write_text(_sat_spec().model_dump_json(), encoding="utf-8")
    work = tmp_path / "work"
    solve_out = tmp_path / "result.json"
    solve_proc = _run_cli_subprocess(
        [
            "solve",
            "--solver",
            "sat_drat_symmetry",
            "--problem-key",
            "erdos:963",
            "--payload",
            str(payload),
            "--work-dir",
            str(work),
            "--out",
            str(solve_out),
        ]
    )
    assert solve_proc.returncode == 0, solve_proc.stdout + solve_proc.stderr
    solved = SolverResult.model_validate_json(solve_out.read_text(encoding="utf-8"))
    assert solved.outcome is SolverOutcomeStatus.VERIFIED
    assert solved.independently_verified is True
    assert solved.claim_scope is ClaimScope.FINITE_WITNESS

    report_out = tmp_path / "replay_report.json"
    replay_proc = _run_cli_subprocess(
        [
            "replay",
            "v1",
            "--solver",
            "sat_drat_symmetry",
            "--mode",
            "sat_model",
            "--receipt",
            str(work / "sat_model.json"),
            "--payload",
            str(work / "solver_input_payload.json"),
            "--recipe-manifest",
            str(manifest_path),
            "--recipe-id",
            "p2_c0e3_sat_drat",
            "--historical-audit-dir",
            str(audit_dir),
            "--out",
            str(report_out),
        ]
    )
    assert replay_proc.returncode == 0, replay_proc.stdout + replay_proc.stderr
    assert replay_proc.stderr == ""
    assert (
        "REPLAY_OK version=v1 solver=sat_drat_symmetry mode=sat_model "
        "recipe=p2_c0e3_sat_drat"
    ) in replay_proc.stdout
    report = ReplayReportV1.model_validate_json(report_out.read_text(encoding="utf-8"))
    assert report.schema_version == 1
    assert report.verified is True
    assert report.solver_id == "sat_drat_symmetry"
    assert report.replay_mode == "sat_model"
    assert report.recipe_id == recipe.recipe_id
    assert report.manifest_sha256 == manifest.manifest_sha256
    assert report.historical_path == recipe.historical_path
    assert report.historical_sha256 == recipe.historical_sha256
    assert report.historical_file_verified is True
    assert (
        report.receipt_sha256
        == hashlib.sha256((work / "sat_model.json").read_bytes()).hexdigest()
    )
    assert (
        report.payload_sha256
        == hashlib.sha256((work / "solver_input_payload.json").read_bytes()).hexdigest()
    )

    nauty_art, nauty_pay = _build_synthetic_nauty_receipt(tmp_path)
    nauty_proc = _run_cli_subprocess(
        [
            "replay",
            "v1",
            "--solver",
            "graph_nauty_isomorph_free",
            "--mode",
            "graph_nauty",
            "--receipt",
            str(nauty_art),
            "--payload",
            str(nauty_pay),
        ]
    )
    assert nauty_proc.returncode == 0, nauty_proc.stdout + nauty_proc.stderr
    assert "REPLAY_OK version=v1 solver=graph_nauty_isomorph_free mode=graph_nauty" in (
        nauty_proc.stdout
    )


def test_replay_v1_uses_registry_replay_check_for_and_refuses_corrupt_or_missing_inputs(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Prove replay_check_for ownership and fail-closed typed refusals across all error classes."""
    # Produce a real valid artifact + payload pair once.
    payload_in = tmp_path / "in_payload.json"
    payload_in.write_text(_sat_spec().model_dump_json(), encoding="utf-8")
    work = tmp_path / "work"
    solve_out = tmp_path / "solve_out.json"
    assert (
        cli_main(
            [
                "solve",
                "--solver",
                "sat_drat_symmetry",
                "--problem-key",
                "erdos:963",
                "--payload",
                str(payload_in),
                "--work-dir",
                str(work),
                "--out",
                str(solve_out),
            ]
        )
        == 0
    )
    capsys.readouterr()
    art_file = work / "sat_model.json"
    pay_file = work / "solver_input_payload.json"

    # Spy registry proves `replay v1` invokes the registered mode via `replay_check_for`.
    spy_calls: list[tuple[str, str]] = []
    real_check = SAT_DRAT_RECEIPT_REPLAY.modes[0].check

    def _spy_check(a: str, p: str) -> tuple[bool, str]:
        spy_calls.append((Path(a).name, Path(p).name))
        return real_check(a, p)

    spy_registry = SolverRegistry(
        (
            SolverRegistration(
                SatDratSolverPlugin(),
                ReceiptReplay(
                    SAT_DRAT_RECEIPT_REPLAY.verify, (ReplayMode("sat_model", _spy_check),)
                ),
            ),
        )
    )
    assert (
        cli_main(
            [
                "replay",
                "v1",
                "--solver",
                "sat_drat_symmetry",
                "--mode",
                "sat_model",
                "--receipt",
                str(art_file),
                "--payload",
                str(pay_file),
            ],
            solver_registry=spy_registry,
        )
        == 0
    )
    assert spy_calls == [("sat_model.json", "solver_input_payload.json")]
    assert "REPLAY_OK version=v1" in capsys.readouterr().out

    # Sentinel file must stay untouched across every refusal and rejection below.
    sentinel = tmp_path / "sentinel.json"
    sentinel_text = '{"sentinel": true}\n'
    sentinel.write_text(sentinel_text, encoding="utf-8")

    def _assert_refused(
        argv: list[str], expected_code: str, *, registry: SolverRegistry | None = None
    ) -> None:
        rc = cli_main([*argv, "--out", str(sentinel)], solver_registry=registry)
        captured = capsys.readouterr()
        assert rc == 2, (argv, captured.out, captured.err)
        assert captured.out == ""
        assert f"REPLAY_REFUSED code={expected_code} " in captured.err
        assert captured.err.count("\n") == 1
        assert sentinel.read_text(encoding="utf-8") == sentinel_text

    # Unregistered solver, unknown mode, cross-solver mode borrowing, and empty registry.
    _assert_refused(
        [
            "replay", "v1", "--solver", "absent_solver", "--mode", "sat_model",
            "--receipt", str(art_file), "--payload", str(pay_file),
        ],
        "unregistered_route",
    )
    _assert_refused(
        [
            "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "exact_sdp",
            "--receipt", str(art_file), "--payload", str(pay_file),
        ],
        "unregistered_route",
    )
    _assert_refused(
        [
            "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "sat_model",
            "--receipt", str(art_file), "--payload", str(pay_file),
        ],
        "unregistered_route",
        registry=SolverRegistry(()),
    )

    # Missing, directory, and symlink inputs.
    _assert_refused(
        [
            "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "sat_model",
            "--receipt", str(tmp_path / "missing_art.json"), "--payload", str(pay_file),
        ],
        "missing_input",
    )
    _assert_refused(
        [
            "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "sat_model",
            "--receipt", str(art_file), "--payload", str(tmp_path / "missing_pay.json"),
        ],
        "missing_input",
    )
    art_link = tmp_path / "art_link.json"
    art_link.symlink_to(art_file)
    _assert_refused(
        [
            "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "sat_model",
            "--receipt", str(art_link), "--payload", str(pay_file),
        ],
        "invalid_input_path",
    )
    _assert_refused(
        [
            "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "sat_model",
            "--receipt", str(art_file), "--payload", str(work),
        ],
        "invalid_input_path",
    )

    # Non-UTF-8, invalid JSON, non-object JSON, and schema-invalid JSON inputs.
    bad_utf8 = tmp_path / "bad_utf8.json"
    bad_utf8.write_bytes(b"\xff\xfe\xfd")
    bad_json = tmp_path / "bad.json"
    bad_json.write_text("{truncated", encoding="utf-8")
    list_json = tmp_path / "list.json"
    list_json.write_text("[1, 2, 3]\n", encoding="utf-8")
    wrong_schema = tmp_path / "wrong_schema.json"
    wrong_schema.write_text('{"unexpected": true}\n', encoding="utf-8")
    for bad_path in (bad_utf8, bad_json, list_json):
        _assert_refused(
            [
                "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "sat_model",
                "--receipt", str(bad_path), "--payload", str(pay_file),
            ],
            "corrupt_input",
        )
    # Wrong schema payload JSON also refuses as corrupt_input.
    _assert_refused(
        [
            "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "sat_model",
            "--receipt", str(art_file), "--payload", str(wrong_schema),
        ],
        "corrupt_input",
    )

    # Outer subprocess boundary check on corrupt + missing inputs (no traceback).
    sub_missing = _run_cli_subprocess(
        [
            "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "sat_model",
            "--receipt", str(tmp_path / "absent.json"), "--payload", str(pay_file),
        ]
    )
    assert sub_missing.returncode == 2 and sub_missing.stdout == ""
    assert "REPLAY_REFUSED code=missing_input " in sub_missing.stderr
    assert "Traceback" not in sub_missing.stderr

    sub_corrupt = _run_cli_subprocess(
        [
            "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "sat_model",
            "--receipt", str(art_file), "--payload", str(wrong_schema),
        ]
    )
    assert sub_corrupt.returncode == 2 and sub_corrupt.stdout == ""
    assert "REPLAY_REFUSED code=corrupt_input " in sub_corrupt.stderr
    assert "Traceback" not in sub_corrupt.stderr

    # Incomplete optional recipe flags fail closed.
    _assert_refused(
        [
            "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "sat_model",
            "--receipt", str(art_file), "--payload", str(pay_file),
            "--recipe-manifest", str(tmp_path / "dummy_manifest.json"),
        ],
        "incomplete_recipe_binding",
    )
    _assert_refused(
        [
            "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "sat_model",
            "--receipt", str(art_file), "--payload", str(pay_file),
            "--recipe-id", "p2_c0e3_sat_drat",
        ],
        "incomplete_recipe_binding",
    )
    _assert_refused(
        [
            "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "sat_model",
            "--receipt", str(art_file), "--payload", str(pay_file),
            "--historical-audit-dir", str(tmp_path),
        ],
        "incomplete_recipe_binding",
    )

    # Semantic rejection: valid schema, forged SAT assignment falsifying (1 v 2) & (-1 v 2).
    forged_art = tmp_path / "forged_art.json"
    forged_art.write_text(
        json.dumps({"assignment": {"1": False, "2": False}}),
        encoding="utf-8",
    )
    rc_rej = cli_main(
        [
            "replay", "v1", "--solver", "sat_drat_symmetry", "--mode", "sat_model",
            "--receipt", str(forged_art), "--payload", str(pay_file), "--out", str(sentinel),
        ]
    )
    cap_rej = capsys.readouterr()
    assert rc_rej == 1 and cap_rej.err == ""
    assert "REPLAY_REJECTED version=v1 solver=sat_drat_symmetry mode=sat_model " in cap_rej.out
    assert sentinel.read_text(encoding="utf-8") == sentinel_text


def test_recipe_manifest_binding_and_historical_audit_dir_verification(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    art_file, pay_file = _build_synthetic_nauty_receipt(tmp_path)
    capsys.readouterr()

    # Build a synthetic sealed manifest pointing to a temporary audit/ directory.
    audit_dir = tmp_path / "audit_copy"
    probe_file = audit_dir / "phase1-4cc6" / "probe.py"
    probe_file.parent.mkdir(parents=True)
    probe_bytes = b"# immutable historical probe --verify-replay\n"
    probe_file.write_bytes(probe_bytes)
    probe_sha = hashlib.sha256(probe_bytes).hexdigest()

    synth_manifest = _seal_manifest(
        AuditReplayMigrationManifest(
            migration_id="test-v1",
            removed_in_commit="2cfa1391f8bf04dad1a646cae3bc0db1f55c962c",
            historical_files=(
                HistoricalAuditFileRecord(
                    historical_path="audit/phase1-4cc6/probe.py",
                    historical_sha256=probe_sha,
                    file_kind="pytest_probe",
                    recipe_ids=("nauty_probe", "lean_only"),
                ),
            ),
            recipes=(
                AuditReplayRecipeV1(
                    recipe_id="nauty_probe",
                    historical_path="audit/phase1-4cc6/probe.py",
                    historical_sha256=probe_sha,
                    historical_command="python3 -m math_engine solve --verify-replay",
                    solver_id="graph_nauty_isomorph_free",
                    replay_mode="graph_nauty",
                    migrated_solve_command="python3 -m math_engine solve --solver x",
                    migrated_replay_command="python3 -m math_engine replay v1 --solver x",
                    notes="Synthetic positive control for historical hash binding.",
                ),
                AuditReplayRecipeV1(
                    recipe_id="lean_only",
                    historical_path="audit/phase1-4cc6/probe.py",
                    historical_sha256=probe_sha,
                    historical_command="python3 -m math_engine solve --verify-replay",
                    solver_id="lean4_repair_loop",
                    replay_mode=None,
                    migrated_solve_command="python3 -m math_engine solve --solver lean4",
                    migrated_replay_command=None,
                    notes="Synthetic recipe without standalone disk replay mode.",
                ),
            ),
            manifest_sha256="0" * 64,
        )
    )
    mf_path = tmp_path / "manifest.json"
    mf_path.write_text(synth_manifest.model_dump_json(indent=2) + "\n", encoding="utf-8")

    # Positive with --recipe-manifest + --recipe-id (without --historical-audit-dir).
    assert (
        cli_main(
            [
                "replay", "v1", "--solver", "graph_nauty_isomorph_free", "--mode", "graph_nauty",
                "--receipt", str(art_file), "--payload", str(pay_file),
                "--recipe-manifest", str(mf_path), "--recipe-id", "nauty_probe",
            ]
        )
        == 0
    )
    assert "recipe=nauty_probe" in capsys.readouterr().out

    # Positive with --historical-audit-dir verifies byte-identical historical file.
    out_report = tmp_path / "bound_report.json"
    assert (
        cli_main(
            [
                "replay", "v1", "--solver", "graph_nauty_isomorph_free", "--mode", "graph_nauty",
                "--receipt", str(art_file), "--payload", str(pay_file),
                "--recipe-manifest", str(mf_path), "--recipe-id", "nauty_probe",
                "--historical-audit-dir", str(audit_dir), "--out", str(out_report),
            ]
        )
        == 0
    )
    capsys.readouterr()
    rep = ReplayReportV1.model_validate_json(out_report.read_text(encoding="utf-8"))
    assert rep.historical_file_verified is True and rep.historical_sha256 == probe_sha

    # Tampered manifest seal, schema-invalid manifest, unknown recipe, and route mismatches refuse.
    tampered_mf = tmp_path / "tampered_manifest.json"
    raw_mf = json.loads(mf_path.read_text(encoding="utf-8"))
    raw_mf["migration_id"] = "tampered-v1"
    tampered_mf.write_text(json.dumps(raw_mf), encoding="utf-8")
    bad_schema_mf = tmp_path / "bad_schema_manifest.json"
    bad_schema_mf.write_text('{"schema_version": 2}\n', encoding="utf-8")

    cases = (
        (tampered_mf, "nauty_probe", "graph_nauty_isomorph_free", "graph_nauty", None,
         "invalid_manifest"),
        (bad_schema_mf, "nauty_probe", "graph_nauty_isomorph_free", "graph_nauty", None,
         "invalid_manifest"),
        (mf_path, "no_such_recipe", "graph_nauty_isomorph_free", "graph_nauty", None,
         "unknown_recipe"),
        (mf_path, "lean_only", "graph_nauty_isomorph_free", "graph_nauty", None,
         "recipe_route_mismatch"),
        (mf_path, "nauty_probe", "sat_drat_symmetry", "sat_model", None,
         "recipe_route_mismatch"),
        (mf_path, "nauty_probe", "graph_nauty_isomorph_free", "graph_nauty",
         tmp_path / "absent_dir", "historical_evidence_mismatch"),
    )
    for manifest_arg, rid, solver, mode, hist_dir, expected_code in cases:
        argv = [
            "replay", "v1", "--solver", solver, "--mode", mode,
            "--receipt", str(art_file), "--payload", str(pay_file),
            "--recipe-manifest", str(manifest_arg), "--recipe-id", rid,
        ]
        if hist_dir is not None:
            argv.extend(["--historical-audit-dir", str(hist_dir)])
        assert cli_main(argv) == 2
        assert f"REPLAY_REFUSED code={expected_code} " in capsys.readouterr().err

    # 1-byte tamper, missing historical file, and symlink historical file all refuse.
    probe_file.write_bytes(probe_bytes + b" ")
    assert (
        cli_main(
            [
                "replay", "v1", "--solver", "graph_nauty_isomorph_free", "--mode", "graph_nauty",
                "--receipt", str(art_file), "--payload", str(pay_file),
                "--recipe-manifest", str(mf_path), "--recipe-id", "nauty_probe",
                "--historical-audit-dir", str(audit_dir),
            ]
        )
        == 2
    )
    assert "REPLAY_REFUSED code=historical_evidence_mismatch " in capsys.readouterr().err

    probe_file.unlink()
    assert (
        cli_main(
            [
                "replay", "v1", "--solver", "graph_nauty_isomorph_free", "--mode", "graph_nauty",
                "--receipt", str(art_file), "--payload", str(pay_file),
                "--recipe-manifest", str(mf_path), "--recipe-id", "nauty_probe",
                "--historical-audit-dir", str(audit_dir),
            ]
        )
        == 2
    )
    assert "REPLAY_REFUSED code=historical_evidence_mismatch " in capsys.readouterr().err

    real_target = tmp_path / "real_target.py"
    real_target.write_bytes(probe_bytes)
    probe_file.symlink_to(real_target)
    assert (
        cli_main(
            [
                "replay", "v1", "--solver", "graph_nauty_isomorph_free", "--mode", "graph_nauty",
                "--receipt", str(art_file), "--payload", str(pay_file),
                "--recipe-manifest", str(mf_path), "--recipe-id", "nauty_probe",
                "--historical-audit-dir", str(audit_dir),
            ]
        )
        == 2
    )
    assert "REPLAY_REFUSED code=historical_evidence_mismatch " in capsys.readouterr().err


def test_manifest_validators_and_tracked_manifest_match_solver_registry(tmp_path: Path) -> None:
    """Validate schema invariants and verify the tracked manifest matches live SolverRegistry."""
    with pytest.raises(ValueError, match="Expected JSON object"):
        _validate_json_object("[]")

    sha = "a" * 64
    base_rec = HistoricalAuditFileRecord(
        historical_path="audit/p/a.py",
        historical_sha256=sha,
        file_kind="pytest_probe",
        recipe_ids=("r1",),
    )
    base_recipe = AuditReplayRecipeV1(
        recipe_id="r1",
        historical_path="audit/p/a.py",
        historical_sha256=sha,
        historical_command="python3 -m math_engine solve --verify-replay",
        solver_id="sat_drat_symmetry",
        replay_mode="sat_model",
        migrated_solve_command="python3 -m math_engine solve --solver sat_drat_symmetry",
        migrated_replay_command="python3 -m math_engine replay v1 --solver sat_drat_symmetry",
        notes="Valid recipe entry for schema validation tests.",
    )

    with pytest.raises(ValidationError, match="dot segments"):
        HistoricalAuditFileRecord(
            historical_path="audit/../escape.py",
            historical_sha256=sha,
            file_kind="pytest_probe",
            recipe_ids=("r1",),
        )
    with pytest.raises(ValidationError, match="--verify-replay"):
        AuditReplayRecipeV1.model_validate(
            {**json.loads(base_recipe.model_dump_json()), "historical_command": "python3 solve a"}
        )
    with pytest.raises(ValidationError, match="migrated_solve_command"):
        AuditReplayRecipeV1.model_validate(
            {
                **json.loads(base_recipe.model_dump_json()),
                "migrated_solve_command": "python3 -m math_engine solve --verify-replay",
            }
        )
    with pytest.raises(ValidationError, match="migrated_replay_command must be None"):
        AuditReplayRecipeV1.model_validate(
            {**json.loads(base_recipe.model_dump_json()), "replay_mode": None}
        )
    with pytest.raises(ValidationError, match="migrated_replay_command is required"):
        AuditReplayRecipeV1.model_validate(
            {**json.loads(base_recipe.model_dump_json()), "migrated_replay_command": None}
        )
    with pytest.raises(ValidationError, match="python3 -m math_engine replay v1"):
        AuditReplayRecipeV1.model_validate(
            {
                **json.loads(base_recipe.model_dump_json()),
                "migrated_replay_command": "python3 -m math_engine solve --solver x",
            }
        )
    with pytest.raises(ValidationError, match="migrated_replay_command must not reference"):
        AuditReplayRecipeV1.model_validate(
            {
                **json.loads(base_recipe.model_dump_json()),
                "migrated_replay_command": "python3 -m math_engine replay v1 --verify-replay",
            }
        )
    with pytest.raises(ValidationError, match="Duplicate historical_path"):
        AuditReplayMigrationManifest(
            migration_id="m",
            removed_in_commit="2" * 40,
            historical_files=(base_rec, base_rec),
            recipes=(base_recipe,),
            manifest_sha256=sha,
        )
    with pytest.raises(ValidationError, match="Duplicate recipe_id"):
        AuditReplayMigrationManifest(
            migration_id="m",
            removed_in_commit="2" * 40,
            historical_files=(base_rec,),
            recipes=(base_recipe, base_recipe),
            manifest_sha256=sha,
        )
    with pytest.raises(ValidationError, match="does not match historical_files"):
        AuditReplayMigrationManifest(
            migration_id="m",
            removed_in_commit="2" * 40,
            historical_files=(base_rec,),
            recipes=(base_recipe.model_copy(update={"historical_sha256": "b" * 64}),),
            manifest_sha256=sha,
        )
    with pytest.raises(ValidationError, match="unknown recipe_id"):
        AuditReplayMigrationManifest(
            migration_id="m",
            removed_in_commit="2" * 40,
            historical_files=(base_rec.model_copy(update={"recipe_ids": ("r1", "missing_r")}),),
            recipes=(base_recipe,),
            manifest_sha256=sha,
        )

    registry = build_default_solver_registry()
    audit_dir = tmp_path / "hist_dir"
    a_file = audit_dir / "p" / "a.py"
    a_file.parent.mkdir(parents=True)
    a_bytes = b"# synthetic audit file\n"
    a_file.write_bytes(a_bytes)
    a_sha = hashlib.sha256(a_bytes).hexdigest()
    sealed_mf = _seal_manifest(
        AuditReplayMigrationManifest(
            migration_id="m",
            removed_in_commit="2" * 40,
            historical_files=(base_rec.model_copy(update={"historical_sha256": a_sha}),),
            recipes=(base_recipe.model_copy(update={"historical_sha256": a_sha}),),
            manifest_sha256=sha,
        )
    )
    mf_path = tmp_path / "sealed.json"
    mf_path.write_text(sealed_mf.model_dump_json(indent=2) + "\n", encoding="utf-8")
    manifest = load_migration_manifest(mf_path)
    for recipe in manifest.recipes:
        registry.registration(recipe.solver_id)
        if recipe.replay_mode is not None:
            registry.replay_check_for(recipe.solver_id, recipe.replay_mode)
    for rec in manifest.historical_files:
        verify_historical_audit_file(
            audit_dir,
            historical_path=rec.historical_path,
            expected_sha256=rec.historical_sha256,
        )
    tampered_audit = tmp_path / "tampered_audit"
    tampered_file = tampered_audit / "p" / "a.py"
    tampered_file.parent.mkdir(parents=True)
    tampered_file.write_bytes(a_bytes + b" ")
    with pytest.raises(ReplayRouteRefusalError, match="SHA-256 mismatch") as exc_info:
        verify_historical_audit_file(
            tampered_audit,
            historical_path="audit/p/a.py",
            expected_sha256=a_sha,
        )
    assert exc_info.value.code == "historical_evidence_mismatch"
    with pytest.raises(UnknownSolverError):
        registry.registration("lean4_repair_loop")

    # Replay check OSError must report io_error (not corrupt_input).
    rec_io = tmp_path / "rec_io.json"
    pay_io = tmp_path / "pay_io.json"
    rec_io.write_text("{}", encoding="utf-8")
    pay_io.write_text("{}", encoding="utf-8")
    with pytest.MonkeyPatch.context() as mp:
        mp.setattr(
            Path,
            "read_text",
            lambda *_a, **_k: (_ for _ in ()).throw(OSError(errno.ENOSPC, "No space left")),
        )
        with pytest.raises(ReplayRouteRefusalError, match="errno=28") as io_err:
            run_versioned_replay_v1(
                solver_registry=registry,
                solver_id="exact_rational_sdp_cert",
                mode="exact_sdp",
                receipt_path=rec_io,
                payload_path=pay_io,
            )
    assert io_err.value.code == "io_error"
