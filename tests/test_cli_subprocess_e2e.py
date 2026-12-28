"""Real subprocess CLI E2E tests and full branch coverage for C1-C4 launcher/explore/solvers."""

from __future__ import annotations

import hashlib
import json
import os
import runpy
import subprocess
import sys
from pathlib import Path

import pytest
from pydantic import ValidationError

from math_engine.catalog.models import SolverFamily
from math_engine.cli import main as cli_main
from math_engine.cli_workspace import build_solver_catalog_entries
from math_engine.explore import (
    ExploreReceipt,
    ExploreVerificationError,
    run_bounded_exploration,
    verify_explore_receipt_on_disk,
)
from math_engine.solvers import (
    ExactLpCertificateProblem,
    ExactRational,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    build_default_solver_registry,
    verify_receipt_for_request_budgeted,
)


def _setup_mini_campaign(tmp_path: Path, slug: str) -> tuple[Path, Path]:
    lean_base = tmp_path / "lean_base"
    (lean_base / ".lake" / "packages" / "mathlib" / "Mathlib").mkdir(parents=True, exist_ok=True)
    (lean_base / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
    (lean_base / "lake-manifest.json").write_text('{"version": 1}\n', encoding="utf-8")
    cdir = tmp_path / slug
    cdir.mkdir(exist_ok=True)
    (cdir / "Statement.lean").write_text("def canonicalProp : Prop := True\n", encoding="utf-8")
    return cdir, lean_base


__all__ = ["_box_lp_payload", "_setup_mini_campaign"]

REPO_ROOT = Path(__file__).resolve().parent.parent
HEAD_SHA = "a" * 40
DIGEST = "sha256:" + "6" * 64


def _subproc_env(extra: dict[str, str] | None = None) -> dict[str, str]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(REPO_ROOT / "src")
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env.setdefault("ERDOS_IMAGE_DIGEST", DIGEST)
    env.setdefault("ERDOS_HOST_NAME", "worker-a")
    if extra:
        env.update(extra)
    return env


def _box_lp_payload(*, target_num: int = 3, target_den: int = 2) -> str:
    """Max x1 + x2 s.t. x1 <= 1, 2*x2 <= 1; independently known exact optimum is 3/2."""
    return ExactLpCertificateProblem(
        matrix_a=(
            (ExactRational(num=1, den=1), ExactRational(num=0, den=1)),
            (ExactRational(num=0, den=1), ExactRational(num=2, den=1)),
        ),
        rhs_b=(ExactRational(num=1, den=1), ExactRational(num=1, den=1)),
        obj_c=(ExactRational(num=1, den=1), ExactRational(num=1, den=1)),
        target_upper_bound=ExactRational(num=target_num, den=target_den),
        transfer_margin=ExactRational(num=0, den=1),
        transfer_theorem_note="Exact box LP max x1+x2 s.t. x1<=1, 2*x2<=1 has optimum 3/2.",
        candidate_dual_y=(ExactRational(num=1, den=1), ExactRational(num=1, den=2)),
        use_highs_producer=False,
    ).model_dump_json(indent=2)


def test_real_subprocess_cli_help_invalid_solvers_solve_and_replay(tmp_path: Path) -> None:
    """Real-process E2E: --help, unknown subcommand, solvers, known solve+replay, failure exit."""
    env = _subproc_env()

    # 1. `python3 -m math_engine --help` and `python3 -m math_engine.cli --help`
    for mod in ("math_engine", "math_engine.cli"):
        help_proc = subprocess.run(
            [sys.executable, "-m", mod, "--help"],
            capture_output=True,
            text=True,
            env=env,
            check=False,
        )
        assert help_proc.returncode == 0
        assert "usage: math-engine" in help_proc.stdout
        assert "solvers" in help_proc.stdout
        assert "explore" in help_proc.stdout

        bad_proc = subprocess.run(
            [sys.executable, "-m", mod, "definitely-invalid"],
            capture_output=True,
            text=True,
            env=env,
            check=False,
        )
        assert bad_proc.returncode != 0
        assert "invalid choice" in bad_proc.stderr

    # 2. `python3 -m math_engine solvers --json` matches live registry dynamically
    solvers_proc = subprocess.run(
        [sys.executable, "-m", "math_engine", "solvers", "--json"],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    assert solvers_proc.returncode == 0
    rows = json.loads(solvers_proc.stdout)
    expected_ids = [p.spec.solver_id for p in build_default_solver_registry().list_plugins()]
    assert [r["solver_id"] for r in rows] == expected_ids
    assert all("properties" in r["payload_schema"] for r in rows)

    # 3. Real known solve with independent expected value + saved receipt readback & replay
    payload_text = _box_lp_payload(target_num=3, target_den=2)
    payload_file = tmp_path / "box_lp_ok.json"
    payload_file.write_text(payload_text, encoding="utf-8")
    work_dir = tmp_path / "work_ok"
    out_file = tmp_path / "result_ok.json"

    solve_ok = subprocess.run(
        [
            sys.executable,
            "-m",
            "math_engine",
            "solve",
            "--solver",
            "exact_rational_lp_cert",
            "--problem-key",
            "e2e:box-lp-ok",
            "--payload",
            str(payload_file),
            "--work-dir",
            str(work_dir),
            "--out",
            str(out_file),
            "--run-id",
            "e2e-ok",
            "--head-sha",
            HEAD_SHA,
        ],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    assert solve_ok.returncode == 0, solve_ok.stderr
    assert (
        "SOLVE_DONE solver=exact_rational_lp_cert outcome=verified verified=True" in solve_ok.stdout
    )
    saved = SolverResult.model_validate_json(out_file.read_text(encoding="utf-8"))
    assert saved.outcome is SolverOutcomeStatus.VERIFIED
    assert saved.independently_verified is True
    assert saved.verified_receipt_path is not None and saved.receipt_sha256 is not None
    receipt_file = Path(saved.verified_receipt_path)
    assert receipt_file.is_file()
    assert hashlib.sha256(receipt_file.read_bytes()).hexdigest() == saved.receipt_sha256

    replay_req = SolverInput(
        run_id="e2e-ok",
        head_sha=HEAD_SHA,
        problem_key="e2e:box-lp-ok",
        statement_summary="CLI solve for e2e:box-lp-ok",
        work_dir=str(work_dir),
        payload_json=payload_text,
    )
    out_replay = verify_receipt_for_request_budgeted(
        saved,
        req=replay_req,
        expected_solver_id="exact_rational_lp_cert",
        expected_family=SolverFamily.EXACT_RATIONAL_LP_CERT,
    )
    assert out_replay.verified is True, out_replay.detail

    # 4. Real solve with invalid bound (1 < 3/2) propagates non-zero exit & writes REJECTED
    bad_payload = tmp_path / "box_lp_bad.json"
    bad_payload.write_text(_box_lp_payload(target_num=1, target_den=1), encoding="utf-8")
    out_bad = tmp_path / "result_bad.json"
    solve_bad = subprocess.run(
        [
            sys.executable,
            "-m",
            "math_engine",
            "solve",
            "--solver",
            "exact_rational_lp_cert",
            "--problem-key",
            "e2e:box-lp-bad",
            "--payload",
            str(bad_payload),
            "--work-dir",
            str(tmp_path / "work_bad"),
            "--out",
            str(out_bad),
            "--run-id",
            "e2e-bad",
            "--head-sha",
            HEAD_SHA,
        ],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    assert solve_bad.returncode == 1
    saved_bad = SolverResult.model_validate_json(out_bad.read_text(encoding="utf-8"))
    assert saved_bad.outcome is SolverOutcomeStatus.REJECTED
    assert saved_bad.independently_verified is False


def test_real_subprocess_explore_run_verify_fail_and_timeout(tmp_path: Path) -> None:
    """Real-process E2E for bounded explore lane: valid passes, failure & timeout rejected."""
    env = _subproc_env()
    out_dir = tmp_path / "campaigns" / "demo-84" / "explore"
    in_dir = tmp_path / "inputs"
    in_dir.mkdir()
    (in_dir / "seed.txt").write_text("seed=20261214\n", encoding="utf-8")

    ok_script = tmp_path / "ok_probe.py"
    ok_script.write_text(
        "import os, pathlib, sys\n"
        "d = pathlib.Path(os.environ['ERDOS_EXPLORE_INPUT_DIR']) / 'seed.txt'\n"
        "data = d.read_text().strip()\n"
        "print(f'EMPIRICAL argv={sys.argv[1:]} data={data}')\n",
        encoding="utf-8",
    )
    run_ok = subprocess.run(
        [
            sys.executable,
            "-m",
            "math_engine",
            "explore",
            "run",
            "--key",
            "demo-84",
            "--run-id",
            "exp-ok",
            "--script",
            str(ok_script),
            "--input-dir",
            str(in_dir),
            "--out-dir",
            str(out_dir),
            "--git-rev",
            HEAD_SHA,
            "--",
            "--k",
            "4",
        ],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    assert run_ok.returncode == 0, run_ok.stderr
    assert "EXPLORE_DONE key=demo-84 run_id=exp-ok status=completed" in run_ok.stdout
    receipt_file = out_dir / "exp-ok" / "explore_receipt.json"
    receipt = ExploreReceipt.model_validate_json(receipt_file.read_text(encoding="utf-8"))
    assert receipt.provenance_only is True
    assert receipt.certifies_mathematics is False
    assert receipt.argv == ("--k", "4")
    assert len(receipt.input_files) == 1
    assert "EMPIRICAL argv=['--k', '4'] data=seed=20261214" in (
        out_dir / "exp-ok" / "stdout.txt"
    ).read_text(encoding="utf-8")

    assert verify_explore_receipt_on_disk(receipt_file).succeeded is True

    # Regression probe (2): mismatched --image-digest vs ERDOS_IMAGE_DIGEST is refused fail-closed
    forged_digest = "sha256:" + "a" * 64
    run_mismatch = subprocess.run(
        [
            sys.executable,
            "-m",
            "math_engine",
            "explore",
            "run",
            "--key",
            "demo-84",
            "--run-id",
            "exp-forged",
            "--script",
            str(ok_script),
            "--out-dir",
            str(out_dir),
            "--git-rev",
            HEAD_SHA,
            "--image-digest",
            forged_digest,
        ],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    assert run_mismatch.returncode == 1
    assert "EXPLORE_ERROR:" in run_mismatch.stderr
    assert not (out_dir / "exp-forged").exists()

    # Regression probe (3): repeated run_id (even failing) NEVER overwrites prior valid run
    orig_script_bytes = (out_dir / "exp-ok" / "script.py").read_bytes()
    orig_stdout_bytes = (out_dir / "exp-ok" / "stdout.txt").read_bytes()
    orig_receipt_bytes = receipt_file.read_bytes()
    fail_script = tmp_path / "fail_probe.py"
    fail_script.write_text(
        "import sys; sys.stderr.write('boom\\n'); sys.exit(7)\n", encoding="utf-8"
    )
    run_clobber = subprocess.run(
        [
            sys.executable,
            "-m",
            "math_engine",
            "explore",
            "run",
            "--key",
            "demo-84",
            "--run-id",
            "exp-ok",
            "--script",
            str(fail_script),
            "--out-dir",
            str(out_dir),
            "--git-rev",
            HEAD_SHA,
        ],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    assert run_clobber.returncode == 1
    assert "EXPLORE_ERROR:" in run_clobber.stderr
    assert (out_dir / "exp-ok" / "script.py").read_bytes() == orig_script_bytes
    assert (out_dir / "exp-ok" / "stdout.txt").read_bytes() == orig_stdout_bytes
    assert receipt_file.read_bytes() == orig_receipt_bytes
    assert verify_explore_receipt_on_disk(receipt_file).succeeded is True

    # Failing script (fresh run_id) -> non-zero exit AND explore verify refuses it
    run_fail = subprocess.run(
        [
            sys.executable,
            "-m",
            "math_engine",
            "explore",
            "run",
            "--key",
            "demo-84",
            "--run-id",
            "exp-fail",
            "--script",
            str(fail_script),
            "--out-dir",
            str(out_dir),
            "--git-rev",
            HEAD_SHA,
        ],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    assert run_fail.returncode == 7
    with pytest.raises(ExploreVerificationError, match="status=failed"):
        verify_explore_receipt_on_disk(out_dir / "exp-fail" / "explore_receipt.json")

    # Timed-out script -> exit 124 AND receipt verification reports failure
    slow_script = tmp_path / "slow_probe.py"
    slow_script.write_text("import time; time.sleep(5)\n", encoding="utf-8")
    run_to = subprocess.run(
        [
            sys.executable,
            "-m",
            "math_engine",
            "explore",
            "run",
            "--key",
            "demo-84",
            "--run-id",
            "exp-to",
            "--script",
            str(slow_script),
            "--out-dir",
            str(out_dir),
            "--git-rev",
            HEAD_SHA,
            "--timeout-seconds",
            "0.2",
        ],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    assert run_to.returncode == 124
    with pytest.raises(ExploreVerificationError, match="timed_out=True"):
        verify_explore_receipt_on_disk(out_dir / "exp-to" / "explore_receipt.json")


def test_main_module_cli_workspace_and_explore_unit_branches(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """Cover every branch in __main__.py, cli_workspace.py, and explore.py (100% branch cov)."""
    # Direct import + runpy coverage of math_engine.__main__ and math_engine.cli __main__ guards
    import math_engine.__main__ as main_mod

    assert main_mod.run(["solvers"]) == 0
    monkeypatch.setattr(sys, "argv", ["math-engine", "solvers"])
    with pytest.raises(SystemExit) as exc1:
        runpy.run_module("math_engine", run_name="__main__")
    assert exc1.value.code == 0
    with pytest.raises(SystemExit) as exc2:
        runpy.run_module("math_engine.cli", run_name="__main__")
    assert exc2.value.code == 0

    # cli_workspace human-readable, single solver, JSON, unknown solver
    assert cli_main(["solvers"]) == 0
    assert cli_main(["solvers", "--solver", "exact_rational_lp_cert"]) == 0
    out_single = capsys.readouterr().out
    assert "schema:" in out_single
    assert cli_main(["solvers", "--json"]) == 0
    assert cli_main(["solvers", "--solver", "no_such_solver"]) == 2
    assert len(build_solver_catalog_entries(solver_id="exact_rational_lp_cert")) == 1

    # explore CLI: run ok, truncated fail (rc<=0 -> 1), timeout (124), fail (5), verify ok/fail
    monkeypatch.setenv("ERDOS_IMAGE_DIGEST", DIGEST)
    ok_script = tmp_path / "tiny.py"
    ok_script.write_text("print('hi')\n", encoding="utf-8")
    rc_cli = cli_main(
        [
            "explore",
            "run",
            "--key",
            "k-cli",
            "--script",
            str(ok_script),
            "--out-dir",
            str(tmp_path / "out"),
            "--git-rev",
            HEAD_SHA,
            "--image-digest",
            DIGEST,
            "--",
            "a1",
        ]
    )
    assert rc_cli == 0
    written = list((tmp_path / "out").glob("*/explore_receipt.json"))
    assert len(written) == 1
    assert verify_explore_receipt_on_disk(written[0]).succeeded is True
    assert (
        cli_main(
            [
                "explore",
                "run",
                "--key",
                "k-cli",
                "--script",
                str(ok_script),
                "--out-dir",
                str(tmp_path / "out_bad_digest"),
                "--git-rev",
                HEAD_SHA,
                "--image-digest",
                "sha256:" + "0" * 64,
            ]
        )
        == 1
    )

    # Direct explore.py validation and tamper/truncation edge branches
    big_script = tmp_path / "big.py"
    big_script.write_text("print('x' * 64)\n", encoding="utf-8")
    trunc_rec, trunc_path = run_bounded_exploration(
        problem_key="k-trunc",
        script_path=big_script,
        out_root=tmp_path / "trunc",
        git_revision=HEAD_SHA,
        git_dirty=True,
        git_dirty_diff_sha256="b" * 64,
        max_stream_bytes=16,
        expected_image_digest=DIGEST,
        host="worker-a",
    )
    assert trunc_rec.stdout_truncated is True and trunc_rec.succeeded is False
    with pytest.raises(ExploreVerificationError, match="did not complete cleanly"):
        verify_explore_receipt_on_disk(trunc_path)

    # CLI exit-code=1 when truncated (rc<=0), exit_code=5 on nonzero fail, exit_code=124 on timeout
    monkeypatch.setattr(
        "math_engine.cli_workspace.run_bounded_exploration",
        lambda **_k: (trunc_rec, trunc_path),
    )
    assert (
        cli_main(
            [
                "explore",
                "run",
                "--key",
                "k-trunc",
                "--script",
                str(big_script),
                "--out-dir",
                str(tmp_path / "trunc2"),
                "--git-rev",
                HEAD_SHA,
                "--image-digest",
                DIGEST,
            ]
        )
        == 1
    )
    monkeypatch.undo()
    monkeypatch.setenv("ERDOS_IMAGE_DIGEST", DIGEST)
    slow_inproc = tmp_path / "slow_inproc.py"
    slow_inproc.write_text("import time; time.sleep(5)\n", encoding="utf-8")
    assert (
        cli_main(
            [
                "explore",
                "run",
                "--key",
                "k-to",
                "--script",
                str(slow_inproc),
                "--out-dir",
                str(tmp_path / "to_inproc"),
                "--git-rev",
                HEAD_SHA,
                "--timeout-seconds",
                "0.15",
                "--image-digest",
                DIGEST,
            ]
        )
        == 124
    )
    fail_inproc = tmp_path / "fail_inproc.py"
    fail_inproc.write_text("import sys; sys.exit(5)\n", encoding="utf-8")
    assert (
        cli_main(
            [
                "explore",
                "run",
                "--key",
                "k-fail",
                "--script",
                str(fail_inproc),
                "--out-dir",
                str(tmp_path / "fail_inproc"),
                "--git-rev",
                HEAD_SHA,
                "--image-digest",
                DIGEST,
            ]
        )
        == 5
    )

    # Parameter validation errors in run_bounded_exploration
    for bad_key in ("..", "bad/key"):
        with pytest.raises(ValueError, match="Invalid problem_key"):
            run_bounded_exploration(
                problem_key=bad_key,
                script_path=ok_script,
                out_root=tmp_path / "e",
                git_revision=HEAD_SHA,
                expected_image_digest=DIGEST,
            )
    with pytest.raises(ValueError, match="Invalid run_id"):
        run_bounded_exploration(
            problem_key="ok",
            run_id="..",
            script_path=ok_script,
            out_root=tmp_path / "e",
            git_revision=HEAD_SHA,
            expected_image_digest=DIGEST,
        )
    with pytest.raises(ValueError, match="regular non-symlink"):
        run_bounded_exploration(
            problem_key="ok",
            script_path=tmp_path / "missing.py",
            out_root=tmp_path / "e",
            git_revision=HEAD_SHA,
            expected_image_digest=DIGEST,
        )
    with pytest.raises(ValueError, match="max_stream_bytes"):
        run_bounded_exploration(
            problem_key="ok",
            script_path=ok_script,
            out_root=tmp_path / "e",
            git_revision=HEAD_SHA,
            max_stream_bytes=0,
            expected_image_digest=DIGEST,
        )
    with pytest.raises(ValueError, match="expected_image_digest"):
        run_bounded_exploration(
            problem_key="ok",
            script_path=ok_script,
            out_root=tmp_path / "e",
            git_revision=HEAD_SHA,
            expected_image_digest="bad-digest",
        )
    env_rec, _ = run_bounded_exploration(
        problem_key="ok-env",
        run_id="r-env",
        script_path=ok_script,
        out_root=tmp_path / "e_env",
        git_revision=HEAD_SHA,
    )
    assert env_rec.image_digest == DIGEST
    with pytest.raises(FileExistsError, match="immutable"):
        run_bounded_exploration(
            problem_key="ok-env",
            run_id="r-env",
            script_path=ok_script,
            out_root=tmp_path / "e_env",
            git_revision=HEAD_SHA,
        )
    monkeypatch.delenv("ERDOS_IMAGE_DIGEST", raising=False)
    with pytest.raises(ValueError, match="Pinned runtime image digest check failed"):
        run_bounded_exploration(
            problem_key="ok",
            script_path=ok_script,
            out_root=tmp_path / "e",
            git_revision=HEAD_SHA,
        )
    monkeypatch.setenv("ERDOS_IMAGE_DIGEST", DIGEST)

    # input_dir non-dir & symlink rejections
    with pytest.raises(ValueError, match="non-symlink directory"):
        run_bounded_exploration(
            problem_key="ok",
            script_path=ok_script,
            out_root=tmp_path / "e_nodir",
            git_revision=HEAD_SHA,
            input_dir=tmp_path / "no_dir",
            expected_image_digest=DIGEST,
        )
    sym_in = tmp_path / "sym_in"
    sym_in.mkdir()
    (sym_in / "sub").mkdir()
    (sym_in / "bad_link").symlink_to(ok_script)
    with pytest.raises(ValueError, match="symlinks"):
        run_bounded_exploration(
            problem_key="ok",
            script_path=ok_script,
            out_root=tmp_path / "e_symin",
            git_revision=HEAD_SHA,
            input_dir=sym_in,
            expected_image_digest=DIGEST,
        )

    # ExploreReceipt model validator rejections
    base_rec = ExploreReceipt.model_validate_json(written[0].read_text(encoding="utf-8"))
    raw_dict = base_rec.model_dump()
    with pytest.raises(ValidationError):
        ExploreReceipt(**{**raw_dict, "succeeded": False})
    with pytest.raises(ValidationError):
        ExploreReceipt(**{**raw_dict, "status": "failed"})
    with pytest.raises(ValidationError):
        ExploreReceipt(**{**raw_dict, "git_dirty": True, "git_dirty_diff_sha256": None})
    with pytest.raises(ValidationError):
        ExploreReceipt(**{**raw_dict, "git_dirty": False, "git_dirty_diff_sha256": "b" * 64})

    # Tampering checks in verify_explore_receipt_on_disk
    in_good = tmp_path / "in_good"
    in_good.mkdir()
    (in_good / "nested").mkdir()
    (in_good / "nested" / "f.txt").write_text("abc", encoding="utf-8")
    _, clean_path = run_bounded_exploration(
        problem_key="k-tamper",
        script_path=ok_script,
        out_root=tmp_path / "tamper",
        git_revision=HEAD_SHA,
        input_dir=in_good,
        expected_image_digest=DIGEST,
        host="worker-a",
    )
    assert verify_explore_receipt_on_disk(clean_path).succeeded is True

    # Malformed JSON
    bad_json = tmp_path / "bad.json"
    bad_json.write_text("{not json", encoding="utf-8")
    with pytest.raises(ExploreVerificationError, match="Malformed"):
        verify_explore_receipt_on_disk(bad_json)

    # Hash mismatch on receipt itself
    good_raw = json.loads(clean_path.read_text(encoding="utf-8"))
    tampered_hash = clean_path.parent / "bad_hash.json"
    tampered_hash.write_text(json.dumps({**good_raw, "receipt_sha256": "f" * 64}), encoding="utf-8")
    with pytest.raises(ExploreVerificationError, match="hash mismatch"):
        verify_explore_receipt_on_disk(tampered_hash)

    # Unsafe relative path & symlink path in receipt
    def _resign(doc: dict[str, object]) -> str:
        r = ExploreReceipt.model_validate_json(json.dumps({**doc, "receipt_sha256": "0" * 64}))
        from math_engine.explore import _canonical_receipt_sha256

        resigned = r.model_copy(update={"receipt_sha256": _canonical_receipt_sha256(r)})
        return resigned.model_dump_json()

    unsafe_p = clean_path.parent / "unsafe.json"
    unsafe_p.write_text(_resign({**good_raw, "script_rel_path": "../escape.py"}), encoding="utf-8")
    with pytest.raises(ExploreVerificationError, match="Unsafe relative"):
        verify_explore_receipt_on_disk(unsafe_p)

    sym_art = clean_path.parent / "sym_script.py"
    sym_art.symlink_to(ok_script)
    sym_p = clean_path.parent / "sym.json"
    sym_p.write_text(_resign({**good_raw, "script_rel_path": "sym_script.py"}), encoding="utf-8")
    with pytest.raises(ExploreVerificationError, match="traverses symlink"):
        verify_explore_receipt_on_disk(sym_p)

    # Tampered script / stdout / stderr / input
    (clean_path.parent / "script.py").write_text("print('tampered')\n", encoding="utf-8")
    with pytest.raises(ExploreVerificationError, match="Script artifact"):
        verify_explore_receipt_on_disk(clean_path)
    (clean_path.parent / "script.py").write_bytes(ok_script.read_bytes())

    (clean_path.parent / "stdout.txt").unlink()
    with pytest.raises(ExploreVerificationError, match="Stdout artifact missing"):
        verify_explore_receipt_on_disk(clean_path)
    (clean_path.parent / "stdout.txt").write_text("wrong\n", encoding="utf-8")
    with pytest.raises(ExploreVerificationError, match="Stdout artifact hash/size"):
        verify_explore_receipt_on_disk(clean_path)
    (clean_path.parent / "stdout.txt").write_text("hi\n", encoding="utf-8")

    (clean_path.parent / "stderr.txt").unlink()
    with pytest.raises(ExploreVerificationError, match="Stderr artifact missing"):
        verify_explore_receipt_on_disk(clean_path)
    (clean_path.parent / "stderr.txt").write_text("bad", encoding="utf-8")
    with pytest.raises(ExploreVerificationError, match="Stderr artifact hash/size"):
        verify_explore_receipt_on_disk(clean_path)
    (clean_path.parent / "stderr.txt").write_bytes(b"")

    inp_copy = clean_path.parent / "inputs" / "nested" / "f.txt"
    inp_copy.unlink()
    with pytest.raises(ExploreVerificationError, match="Input artifact missing"):
        verify_explore_receipt_on_disk(clean_path)
    inp_copy.write_text("xyz", encoding="utf-8")
    with pytest.raises(ExploreVerificationError, match="Input artifact hash/size"):
        verify_explore_receipt_on_disk(clean_path)
