"""Unit and contract tests for E5 consumer verification, re-rendering, and report binding."""

from __future__ import annotations

import shutil
import time
from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256
from erdos_verifier.models import AxiomCheckResult
from math_engine.adapters.lean_verification_report import SharedLeanVerificationReport
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.brain.state import (
    DualKernelReceipt,
    canonical_statement_sha256,
    lock_closure_sha256,
)
from math_engine.solvers import graph_sms_lean_bridge as bridge_mod
from math_engine.solvers import graph_sms_lean_render as render_mod
from math_engine.solvers import graph_sms_verify as gsv_mod
from math_engine.solvers import receipt_verify_workers as rvw_mod
from math_engine.solvers.contracts import ClaimScope, MonotonicBudget, SolverInput
from math_engine.solvers.graph_path_decomp import (
    UniversalPropertySpec,
    encode_per_graph_property_cnf,
)
from math_engine.solvers.graph_sms_encoding import (
    SmsArtifact,
    SmsGraphSpec,
    encode_sms_spec_to_cnf,
)
from math_engine.solvers.graph_sms_lean_bridge import (
    LEAN_DISPROOF_PROOF_FILENAME,
    LEAN_DISPROOF_RECEIPT_FILENAME,
    LEAN_DISPROOF_REPORT_FILENAME,
    LEAN_DISPROOF_SECOND_KERNEL_SUBDIR,
    WITNESS_LRAT_FILENAME,
    PathDecompLeanReceipt,
    verify_path_decomp_lean_disproof_on_disk,
)
from math_engine.solvers.graph_sms_lean_render import (
    encode_graph6_python,
    render_path_decomp_disproof_from_lrat,
)
from math_engine.solvers.graph_sms_qbf import collect_sms_artifact_hashes
from math_engine.solvers.path_decomp_targets import (
    default_repo_root,
    resolve_path_decomp_target_lock,
)
from math_engine.solvers.receipt_verify_workers import verify_graph_sms_receipt
from math_engine.solvers.sat_drat import format_dimacs_cnf
from math_engine.solvers.sat_lrat_rup_term import render_rup_proof_term_lean as real_rup_renderer

ROOT = default_repo_root()
HEAD_SHA = "b" * 40
SHA_A = "a" * 64
K3K3: tuple[tuple[int, int], ...] = ((0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5))
K3K3K3: tuple[tuple[int, int], ...] = (
    (0, 1),
    (0, 2),
    (1, 2),
    (3, 4),
    (3, 5),
    (4, 5),
    (6, 7),
    (6, 8),
    (7, 8),
)


def _real_k3k3_lrat() -> str:
    return (
        ROOT
        / "receipts"
        / "path_decomp_e5"
        / "erdos_583_connectivity_free_k3k3"
        / WITNESS_LRAT_FILENAME
    ).read_text(encoding="utf-8")


def _build_valid_disk_bundle(
    bdir: Path,
    *,
    vertices: int,
    edges: tuple[tuple[int, int], ...],
    max_paths: int,
    lrat_text: str | None = None,
) -> tuple[SmsGraphSpec, SmsArtifact, PathDecompLeanReceipt, SharedLeanVerificationReport]:
    """Build a self-consistent on-disk E5 bundle that passes consumer verification."""
    bdir.mkdir(parents=True, exist_ok=True)
    prop = UniversalPropertySpec(kind="path_decomposition_gt", max_paths=max_paths)
    spec = SmsGraphSpec(
        mode="universal_property",
        vertices=vertices,
        universal_property=prop,
        witness_edges=edges,
        lean_disproof_target="erdos_583_connectivity_free",
        class_symmetry_justification=f"S_{vertices} symmetry over {vertices}-vertex simple graphs.",
    )
    num_vars, clauses = encode_per_graph_property_cnf(vertices, edges, prop)
    (bdir / "witness_refutation.cnf").write_text(
        format_dimacs_cnf(num_vars, clauses), encoding="utf-8"
    )
    (bdir / "witness_refutation.drat").write_text("0\n", encoding="utf-8")
    eff_lrat = lrat_text if lrat_text is not None else _real_k3k3_lrat()
    (bdir / WITNESS_LRAT_FILENAME).write_text(eff_lrat, encoding="utf-8")
    proof_src, strategy = render_path_decomp_disproof_from_lrat(
        vertices=vertices,
        edges=edges,
        max_paths=max_paths,
        num_vars=num_vars,
        clauses=clauses,
        lrat_text=eff_lrat,
        target_variant="erdos_583_connectivity_free",
    )
    (bdir / LEAN_DISPROOF_PROOF_FILENAME).write_text(proof_src, encoding="utf-8")
    proof_sha = compute_sha256(bdir / LEAN_DISPROOF_PROOF_FILENAME)
    sk_dir = bdir / LEAN_DISPROOF_SECOND_KERNEL_SUBDIR
    sk_dir.mkdir(exist_ok=True)
    (sk_dir / "_TargetExport.ndjson").write_text("{}\n", encoding="utf-8")
    (sk_dir / "nanoda_config.json").write_text(
        '{"export_file_path": "/tmp/_TargetExport.ndjson"}\n', encoding="utf-8"
    )
    (sk_dir / "nanoda.stdout.txt").write_text("ok\n", encoding="utf-8")
    resolved = resolve_path_decomp_target_lock(
        "erdos_583_connectivity_free",
        problem_key="erdos:583_connectivity_free",
        connected=False,
    )
    rep = SharedLeanVerificationReport(
        problem_id=resolved.lock.problem_id,
        proof_module="PathDecompDisproof",
        proof_declaration="disproof_theorem",
        canonical_prop=resolved.lock.canonical_prop,
        lock_verified=True,
        static_findings=(),
        all_owned_expr_passed=True,
        stock_replay_passed=True,
        axiom_check=AxiomCheckResult(
            declaration="disproof_theorem",
            axioms=("propext",),
            disallowed_axioms=(),
            passed=True,
        ),
        dual_kernel_receipt=DualKernelReceipt(
            statement_sha256=canonical_statement_sha256(resolved.lock),
            lock_closure_sha256=lock_closure_sha256(resolved.lock),
            proof_artifact_sha256=proof_sha,
            primary_lean_passed=True,
            stock_replay_passed=True,
            all_owned_expr_passed=True,
            second_kernel_status="PASS",
            second_kernel_detail="nanoda_bin ok",
            dual_kernel_certified=True,
            retained_artifact_dir=LEAN_DISPROOF_SECOND_KERNEL_SUBDIR,
            config_json_sha256=compute_sha256(sk_dir / "nanoda_config.json"),
            export_ndjson_sha256=compute_sha256(sk_dir / "_TargetExport.ndjson"),
            kernel_stdout_sha256=compute_sha256(sk_dir / "nanoda.stdout.txt"),
        ),
        passed=True,
        stdout="",
        stderr="",
    )
    (bdir / LEAN_DISPROOF_REPORT_FILENAME).write_text(
        rep.model_dump_json(indent=2), encoding="utf-8"
    )
    rec = PathDecompLeanReceipt(
        target_variant="erdos_583_connectivity_free",
        problem_key="erdos:583_connectivity_free",
        vertices=vertices,
        max_paths=max_paths,
        witness_edges=edges,
        cnf_sha256=compute_sha256(bdir / "witness_refutation.cnf"),
        drat_sha256=compute_sha256(bdir / "witness_refutation.drat"),
        lrat_sha256=compute_sha256(bdir / WITNESS_LRAT_FILENAME),
        proof_strategy=strategy,
        statement_lean_sha256=resolved.entry.statement_lean_sha256,
        lock_json_sha256=resolved.entry.lock_json_sha256,
        proof_lean_sha256=proof_sha,
        lean_report_sha256=compute_sha256(bdir / LEAN_DISPROOF_REPORT_FILENAME),
        axioms=("propext",),
        second_kernel_status="PASS",
    )
    (bdir / LEAN_DISPROOF_RECEIPT_FILENAME).write_text(
        rec.model_dump_json(indent=2), encoding="utf-8"
    )
    art = SmsArtifact(
        problem_key="erdos:583_connectivity_free",
        spec=spec,
        outcome_kind="sat_witness",
        base_cnf_sha256=SHA_A,
        qcir_sha256=SHA_A,
        witness_graph6=encode_graph6_python(vertices, edges),
        witness_edges=edges,
        witness_refutation_cnf_sha256=rec.cnf_sha256,
        witness_refutation_drat_sha256=rec.drat_sha256,
        witness_refutation_lrat_sha256=rec.lrat_sha256,
        lean_disproof_target="erdos_583_connectivity_free",
        lean_disproof_proof_sha256=rec.proof_lean_sha256,
        lean_disproof_report_sha256=rec.lean_report_sha256,
        lean_disproof_receipt_sha256=compute_sha256(bdir / LEAN_DISPROOF_RECEIPT_FILENAME),
        smsg_binary_sha256=SHA_A,
    )
    (bdir / "graph_sms_artifact.json").write_text(art.model_dump_json(indent=2), encoding="utf-8")
    return spec, art, rec, rep


def _reseal_bundle(
    bdir: Path,
    art: SmsArtifact,
    rec: PathDecompLeanReceipt,
    rep: SharedLeanVerificationReport,
) -> SmsArtifact:
    """Persist mutated report/receipt/proof digests so only the targeted consumer check trips."""
    proof_sha = compute_sha256(bdir / LEAN_DISPROOF_PROOF_FILENAME)
    lrat_sha = compute_sha256(bdir / WITNESS_LRAT_FILENAME)
    (bdir / LEAN_DISPROOF_REPORT_FILENAME).write_text(
        rep.model_dump_json(indent=2), encoding="utf-8"
    )
    rep_sha = compute_sha256(bdir / LEAN_DISPROOF_REPORT_FILENAME)
    rec2 = rec.model_copy(
        update={
            "lrat_sha256": lrat_sha,
            "proof_lean_sha256": proof_sha,
            "lean_report_sha256": rep_sha,
        }
    )
    (bdir / LEAN_DISPROOF_RECEIPT_FILENAME).write_text(
        rec2.model_dump_json(indent=2), encoding="utf-8"
    )
    return art.model_copy(
        update={
            "witness_refutation_lrat_sha256": lrat_sha,
            "lean_disproof_proof_sha256": proof_sha,
            "lean_disproof_report_sha256": rep_sha,
            "lean_disproof_receipt_sha256": compute_sha256(bdir / LEAN_DISPROOF_RECEIPT_FILENAME),
        }
    )


def test_disk_verifier_baseline_rerender_and_exact_refusals(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Verify baseline acceptance, deterministic re-render refusals, and report binding."""
    hashes = collect_sms_artifact_hashes(
        artifact_sha=SHA_A,
        base_cnf_sha=SHA_A,
        smsg_sha=SHA_A,
        qcir_sha=SHA_A,
        witness_cnf_sha=SHA_A,
        witness_drat_sha=SHA_A,
        drat_sha=None,
        witness_lrat_sha=SHA_A,
        lean_proof_sha=SHA_A,
        lean_report_sha=SHA_A,
        lean_receipt_sha=SHA_A,
    )
    assert hashes["PathDecompDisproof.lean"] == SHA_A

    bdir = tmp_path / "bundle_k3k3"
    spec, art_full, _rec, fake_rep = _build_valid_disk_bundle(
        bdir, vertices=6, edges=K3K3, max_paths=3
    )
    spec_obo = spec.model_copy(
        update={
            "universal_property": UniversalPropertySpec(kind="path_decomposition_gt", max_paths=2)
        }
    )

    art_missing = SmsArtifact(
        problem_key="erdos:583_connectivity_free",
        spec=spec,
        outcome_kind="sat_witness",
        base_cnf_sha256=SHA_A,
        smsg_binary_sha256=SHA_A,
    )
    ok_m, msg_m = verify_path_decomp_lean_disproof_on_disk(art_missing, spec, tmp_path)
    assert not ok_m and "lean_disproof_target" in msg_m
    art_nodig = art_missing.model_copy(
        update={"lean_disproof_target": "erdos_583_connectivity_free"}
    )
    ok_nd, msg_nd = verify_path_decomp_lean_disproof_on_disk(art_nodig, spec, tmp_path)
    assert not ok_nd and "missing required Lean disproof" in msg_nd

    monkeypatch.setattr(
        bridge_mod, "run_process_group_bounded", lambda cmd, **kw: (0, b"c VERIFIED\n", b"")
    )
    monkeypatch.setattr(bridge_mod, "verify_shared_lean_proof", lambda **kw: fake_rep)
    for r_flag in (False, True):
        ok_base, msg_base = verify_path_decomp_lean_disproof_on_disk(
            art_full, spec, bdir, which_fn=lambda n: f"/bin/{n}", replay_lean=r_flag
        )
        assert ok_base, msg_base

    # Every disk refusal below starts from the verified-True bundle and asserts its exact message.
    ok_wpk, msg_wpk = verify_path_decomp_lean_disproof_on_disk(
        art_full.model_copy(update={"problem_key": "erdos:583"}), spec, bdir
    )
    assert not ok_wpk and "refusing 'erdos:583'" in msg_wpk
    ok_obo, msg_obo = verify_path_decomp_lean_disproof_on_disk(art_full, spec_obo, bdir)
    assert not ok_obo and "Off-by-one path bound refused" in msg_obo
    ok_cnfa, msg_cnfa = verify_path_decomp_lean_disproof_on_disk(
        art_full.model_copy(update={"witness_refutation_cnf_sha256": SHA_A}), spec, bdir
    )
    assert not ok_cnfa
    assert "witness_refutation_cnf_sha256 does not match deterministic CNF" in msg_cnfa
    orig_cnf = (bdir / "witness_refutation.cnf").read_bytes()
    (bdir / "witness_refutation.cnf").write_bytes(b"p cnf 1 1\n1 0\n")
    ok_cnfd, msg_cnfd = verify_path_decomp_lean_disproof_on_disk(art_full, spec, bdir)
    assert not ok_cnfd and "Witness refutation CNF" in msg_cnfd
    (bdir / "witness_refutation.cnf").write_bytes(orig_cnf)

    ok_nb, msg_nb = verify_path_decomp_lean_disproof_on_disk(
        art_full, spec, bdir, which_fn=lambda _n: None
    )
    assert not ok_nb and "lrat-check" in msg_nb
    monkeypatch.setattr(
        bridge_mod, "run_process_group_bounded", lambda cmd, **kw: (1, b"FAIL\n", b"")
    )
    ok_lcf, msg_lcf = verify_path_decomp_lean_disproof_on_disk(
        art_full, spec, bdir, which_fn=lambda n: f"/bin/{n}", replay_lean=False
    )
    assert not ok_lcf and "lrat-check rejected witness LRAT proof" in msg_lcf
    monkeypatch.setattr(
        bridge_mod, "run_process_group_bounded", lambda cmd, **kw: (0, b"c VERIFIED\n", b"")
    )

    # S1 case 1: 3-triangle receipt with 2-triangle proof refused in BOTH modes.
    bdir3 = tmp_path / "bundle_k3k3k3"
    _nv3, cls3 = encode_per_graph_property_cnf(
        9, K3K3K3, UniversalPropertySpec(kind="path_decomposition_gt", max_paths=5)
    )
    stub_rup = "import Statement\ntheorem witness_cnf_unsat : witnessCnf.Unsat := by trivial\n"
    monkeypatch.setattr(render_mod, "render_rup_proof_term_lean", lambda **_kw: stub_rup)
    spec3, art3, rec3, rep3 = _build_valid_disk_bundle(
        bdir3,
        vertices=9,
        edges=K3K3K3,
        max_paths=5,
        lrat_text=f"{len(cls3) + 1} 0 1 0\n",
    )
    monkeypatch.setattr(bridge_mod, "verify_shared_lean_proof", lambda **kw: rep3)
    for r_flag in (False, True):
        ok_3b, msg_3b = verify_path_decomp_lean_disproof_on_disk(
            art3, spec3, bdir3, which_fn=lambda n: f"/bin/{n}", replay_lean=r_flag
        )
        assert ok_3b, msg_3b
    (bdir3 / LEAN_DISPROOF_PROOF_FILENAME).write_bytes(
        (bdir / LEAN_DISPROOF_PROOF_FILENAME).read_bytes()
    )
    assert rep3.dual_kernel_receipt is not None
    proof3_sha = compute_sha256(bdir3 / LEAN_DISPROOF_PROOF_FILENAME)
    rep3_swap = rep3.model_copy(
        update={
            "dual_kernel_receipt": rep3.dual_kernel_receipt.model_copy(
                update={"proof_artifact_sha256": proof3_sha}
            )
        }
    )
    art3_swap = _reseal_bundle(bdir3, art3, rec3, rep3_swap)
    rerender_msg = "PathDecompDisproof.lean bytes do not match deterministic rendering"
    for r_flag in (False, True):
        ok_sw, msg_sw = verify_path_decomp_lean_disproof_on_disk(
            art3_swap, spec3, bdir3, which_fn=lambda n: f"/bin/{n}", replay_lean=r_flag
        )
        assert not ok_sw and rerender_msg in msg_sw
    monkeypatch.setattr(render_mod, "render_rup_proof_term_lean", real_rup_renderer)

    # S1 case 2: bare 'import Statement' refused in BOTH modes.
    bdir_bare = tmp_path / "bundle_bare"
    spec_b, art_b, rec_b, rep_b = _build_valid_disk_bundle(
        bdir_bare, vertices=6, edges=K3K3, max_paths=3
    )
    monkeypatch.setattr(bridge_mod, "verify_shared_lean_proof", lambda **kw: rep_b)
    ok_bb, _ = verify_path_decomp_lean_disproof_on_disk(
        art_b, spec_b, bdir_bare, which_fn=lambda n: f"/bin/{n}", replay_lean=False
    )
    assert ok_bb
    (bdir_bare / LEAN_DISPROOF_PROOF_FILENAME).write_text("import Statement\n", encoding="utf-8")
    assert rep_b.dual_kernel_receipt is not None
    bare_sha = compute_sha256(bdir_bare / LEAN_DISPROOF_PROOF_FILENAME)
    rep_bare = rep_b.model_copy(
        update={
            "dual_kernel_receipt": rep_b.dual_kernel_receipt.model_copy(
                update={"proof_artifact_sha256": bare_sha}
            )
        }
    )
    art_bare = _reseal_bundle(bdir_bare, art_b, rec_b, rep_bare)
    for r_flag in (False, True):
        ok_bi, msg_bi = verify_path_decomp_lean_disproof_on_disk(
            art_bare, spec_b, bdir_bare, which_fn=lambda n: f"/bin/{n}", replay_lean=r_flag
        )
        assert not ok_bi and rerender_msg in msg_bi

    # Malformed LRAT on disk fails re-render cleanly.
    bdir_lrat = tmp_path / "bundle_badlrat"
    spec_l, art_l, rec_l, rep_l = _build_valid_disk_bundle(
        bdir_lrat, vertices=6, edges=K3K3, max_paths=3
    )
    ok_lb, _ = verify_path_decomp_lean_disproof_on_disk(
        art_l, spec_l, bdir_lrat, which_fn=lambda n: f"/bin/{n}", replay_lean=False
    )
    assert ok_lb
    (bdir_lrat / WITNESS_LRAT_FILENAME).write_text("not_an_int\n", encoding="utf-8")
    art_lbad = _reseal_bundle(bdir_lrat, art_l, rec_l, rep_l)
    ok_bl, msg_bl = verify_path_decomp_lean_disproof_on_disk(
        art_lbad, spec_l, bdir_lrat, which_fn=lambda n: f"/bin/{n}", replay_lean=False
    )
    assert not ok_bl and "Failed to re-render Lean path-decomposition disproof" in msg_bl

    # Tampered retained second-kernel file refused with SHA-256 mismatch.
    sk_dir = bdir / LEAN_DISPROOF_SECOND_KERNEL_SUBDIR
    orig_sk = (sk_dir / "nanoda.stdout.txt").read_bytes()
    (sk_dir / "nanoda.stdout.txt").write_bytes(b"tampered\n")
    ok_sk, msg_sk = verify_path_decomp_lean_disproof_on_disk(
        art_full, spec, bdir, which_fn=lambda n: f"/bin/{n}", replay_lean=False
    )
    assert not ok_sk and "SHA-256 mismatch" in msg_sk
    (sk_dir / "nanoda.stdout.txt").write_bytes(orig_sk)


def test_disk_verifier_report_binding_and_worker_propagation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Verify saved and replayed report bindings plus worker receipt propagation."""
    bdir = tmp_path / "bundle_bind"
    spec, art_full, rec, fake_rep = _build_valid_disk_bundle(
        bdir, vertices=6, edges=K3K3, max_paths=3
    )
    monkeypatch.setattr(
        bridge_mod, "run_process_group_bounded", lambda cmd, **kw: (0, b"c VERIFIED\n", b"")
    )
    monkeypatch.setattr(bridge_mod, "verify_shared_lean_proof", lambda **kw: fake_rep)
    ok_init, msg_init = verify_path_decomp_lean_disproof_on_disk(
        art_full, spec, bdir, which_fn=lambda n: f"/bin/{n}", replay_lean=True
    )
    assert ok_init, msg_init

    assert fake_rep.dual_kernel_receipt is not None
    dual = fake_rep.dual_kernel_receipt
    saved_cases: list[tuple[SharedLeanVerificationReport, PathDecompLeanReceipt, str]] = [
        (
            fake_rep.model_copy(update={"axiom_check": None}),
            rec,
            "Saved Lean disproof report is incomplete or failed",
        ),
        (
            fake_rep.model_copy(update={"problem_id": "wrong:id"}),
            rec,
            "target metadata does not match locked target",
        ),
        (
            fake_rep.model_copy(
                update={
                    "dual_kernel_receipt": dual.model_copy(update={"proof_artifact_sha256": SHA_A})
                }
            ),
            rec,
            "Saved Lean disproof report proof_artifact_sha256 mismatch",
        ),
        (
            fake_rep.model_copy(
                update={"dual_kernel_receipt": dual.model_copy(update={"statement_sha256": SHA_A})}
            ),
            rec,
            "Saved Lean disproof report statement_sha256 mismatch",
        ),
        (
            fake_rep.model_copy(
                update={
                    "dual_kernel_receipt": dual.model_copy(update={"lock_closure_sha256": SHA_A})
                }
            ),
            rec,
            "Saved Lean disproof report lock_closure_sha256 mismatch",
        ),
        (
            fake_rep.model_copy(
                update={
                    "axiom_check": AxiomCheckResult(
                        declaration="disproof_theorem",
                        axioms=("Lean.ofReduceBool",),
                        disallowed_axioms=("Lean.ofReduceBool",),
                        passed=True,
                    )
                }
            ),
            rec,
            "Saved Lean disproof report failed axiom check",
        ),
        (
            fake_rep,
            rec.model_copy(update={"proof_strategy": "lrat_kernel_decide"}),
            "proof_strategy=",
        ),
        (
            fake_rep,
            rec.model_copy(update={"axioms": ("propext", "Quot.sound")}),
            "axioms do not match saved Lean report",
        ),
        (
            fake_rep,
            rec.model_copy(update={"second_kernel_status": "UNSUPPORTED"}),
            "second_kernel_status does not match saved Lean report",
        ),
    ]
    for idx, (mut_rep, mut_rec, expected_msg) in enumerate(saved_cases):
        mdir = tmp_path / f"mut_saved_{idx}"
        shutil.copytree(bdir, mdir)
        mut_art = _reseal_bundle(mdir, art_full, mut_rec, mut_rep)
        ok_mut, msg_mut = verify_path_decomp_lean_disproof_on_disk(
            mut_art, spec, mdir, which_fn=lambda n: f"/bin/{n}", replay_lean=False
        )
        assert not ok_mut and expected_msg in msg_mut, (idx, msg_mut)

    # Replayed report binding refusals under replay_lean=True.
    bad_rep = fake_rep.model_copy(update={"passed": False, "failure_reason": "FAIL"})
    monkeypatch.setattr(bridge_mod, "verify_shared_lean_proof", lambda **kw: bad_rep)
    ok_rf, msg_rf = verify_path_decomp_lean_disproof_on_disk(
        art_full, spec, bdir, which_fn=lambda n: f"/bin/{n}", replay_lean=True
    )
    assert not ok_rf and "Replayed Lean disproof report is incomplete or failed" in msg_rf
    uncert_rep = fake_rep.model_copy(
        update={
            "dual_kernel_receipt": dual.model_copy(
                update={"dual_kernel_certified": False, "second_kernel_status": "UNSUPPORTED"}
            )
        }
    )
    monkeypatch.setattr(bridge_mod, "verify_shared_lean_proof", lambda **kw: uncert_rep)
    ok_uc, msg_uc = verify_path_decomp_lean_disproof_on_disk(
        art_full, spec, bdir, which_fn=lambda n: f"/bin/{n}", replay_lean=True
    )
    assert not ok_uc and "Replayed Lean disproof report is not dual-kernel PASS" in msg_uc
    drift_export_rep = fake_rep.model_copy(
        update={
            "dual_kernel_receipt": dual.model_copy(
                update={"export_ndjson_sha256": SHA_A}
            )
        }
    )
    monkeypatch.setattr(bridge_mod, "verify_shared_lean_proof", lambda **kw: drift_export_rep)
    ok_de, msg_de = verify_path_decomp_lean_disproof_on_disk(
        art_full, spec, bdir, which_fn=lambda n: f"/bin/{n}", replay_lean=True
    )
    assert not ok_de and "export_ndjson_sha256 does not match retained export" in msg_de

    ok_nr, msg_nr = verify_path_decomp_lean_disproof_on_disk(
        art_full, spec, bdir, which_fn=lambda n: f"/bin/{n}", replay_lean=False
    )
    assert ok_nr and "Lean not re-run here" in msg_nr
    bad_ax_rep = fake_rep.model_copy(
        update={
            "axiom_check": AxiomCheckResult(
                declaration="disproof_theorem",
                axioms=("Lean.ofReduceBool",),
                disallowed_axioms=("Lean.ofReduceBool",),
                passed=True,
            )
        }
    )
    monkeypatch.setattr(bridge_mod, "verify_shared_lean_proof", lambda **kw: bad_ax_rep)
    ok_ax, msg_ax = verify_path_decomp_lean_disproof_on_disk(
        art_full, spec, bdir, which_fn=lambda n: f"/bin/{n}", replay_lean=True
    )
    assert not ok_ax and "Replayed Lean disproof report failed axiom check" in msg_ax
    drift_ax_rep = fake_rep.model_copy(
        update={
            "axiom_check": AxiomCheckResult(
                declaration="disproof_theorem",
                axioms=("propext", "Quot.sound"),
                disallowed_axioms=(),
                passed=True,
            )
        }
    )
    monkeypatch.setattr(bridge_mod, "verify_shared_lean_proof", lambda **kw: drift_ax_rep)
    ok_da, msg_da = verify_path_decomp_lean_disproof_on_disk(
        art_full, spec, bdir, which_fn=lambda n: f"/bin/{n}", replay_lean=True
    )
    assert not ok_da and "axioms do not match replayed Lean report" in msg_da

    # Receipt mismatch & missing LRAT file checks on isolated copy of verified-True bundle.
    rm_dir = tmp_path / "mut_rec"
    shutil.copytree(bdir, rm_dir)
    art_mism = _reseal_bundle(rm_dir, art_full, rec.model_copy(update={"vertices": 5}), fake_rep)
    ok_rm, msg_rm = verify_path_decomp_lean_disproof_on_disk(art_mism, spec, rm_dir)
    assert not ok_rm and "PathDecompLeanReceipt fields do not match" in msg_rm
    (rm_dir / WITNESS_LRAT_FILENAME).unlink()
    ok_mf, msg_mf = verify_path_decomp_lean_disproof_on_disk(art_full, spec, rm_dir)
    assert not ok_mf and "Witness refutation LRAT" in msg_mf

    # verify_graph_sms_receipt enforces COMPLETE_THEOREM and propagates Lean failures.
    art_sha = compute_sha256(bdir / "graph_sms_artifact.json")
    pres = PreservedReceipt(
        run_id="r1",
        head_sha=HEAD_SHA,
        problem_id="erdos:583_connectivity_free",
        kind="exact_witness",
        artifact_sha256=art_sha,
        verified=True,
        detail="ok",
    )
    rec_file = bdir / "graph_sms_verified_receipt.json"
    rec_file.write_text(pres.model_dump_json(indent=2), encoding="utf-8")
    req = SolverInput(
        run_id="r1",
        head_sha=HEAD_SHA,
        problem_key="erdos:583_connectivity_free",
        statement_summary="s",
        work_dir=str(bdir),
        payload_json=spec.model_dump_json(),
    )
    wrong_scope = verify_graph_sms_receipt(
        rec_file, req, ClaimScope.FINITE_WITNESS, MonotonicBudget.start(5.0)
    )
    assert not wrong_scope.verified and "complete_theorem" in wrong_scope.detail
    disc_scope = verify_graph_sms_receipt(
        rec_file, req, ClaimScope.DISCOVERY, MonotonicBudget.start(5.0)
    )
    assert not disc_scope.verified and "cannot verify scope" in disc_scope.detail

    monkeypatch.setattr(rvw_mod, "verify_sms_artifact", lambda *a, **kw: (False, "lean-fail"))
    rej_l = verify_graph_sms_receipt(
        rec_file, req, ClaimScope.COMPLETE_THEOREM, MonotonicBudget.start(5.0)
    )
    assert rej_l.status == "rejected" and "lean-fail" in rej_l.detail
    to_l = verify_graph_sms_receipt(
        rec_file,
        req,
        ClaimScope.COMPLETE_THEOREM,
        MonotonicBudget(started_monotonic=time.monotonic() - 1.0, budget_seconds=0.01),
    )
    assert to_l.status == "timeout"

    monkeypatch.setattr(gsv_mod, "verify_universal_property_witness", lambda *a, **kw: (True, "ok"))
    monkeypatch.setattr(gsv_mod, "verify_sms_graph_witness", lambda *a, **kw: (True, "ok"))
    monkeypatch.setattr(gsv_mod, "_check_regular_sha", lambda *a, **kw: (True, "ok"))
    monkeypatch.setattr(gsv_mod, "verify_qcir_file_binding", lambda *a, **kw: (True, "ok"))
    monkeypatch.setattr(
        gsv_mod, "verify_path_decomp_lean_disproof_on_disk", lambda *a, **kw: (False, "disk-fail")
    )
    nv_b, cl_b = encode_sms_spec_to_cnf(spec)
    (bdir / "base.cnf").write_text(format_dimacs_cnf(nv_b, cl_b), encoding="utf-8")
    art_base = art_full.model_copy(update={"base_cnf_sha256": compute_sha256(bdir / "base.cnf")})
    ok_gsv, msg_gsv = gsv_mod.verify_sms_artifact(art_base, spec, bdir)
    assert not ok_gsv and "disk-fail" in msg_gsv
