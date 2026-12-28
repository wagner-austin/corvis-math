"""Real-tool behavioral and adversarial regression tests for all 5 Phase 3B SolverPlugins."""

from __future__ import annotations

import os
import resource
import sys
import time
from pathlib import Path

import pytest
from pydantic import ValidationError

from erdos_verifier.sat_verify import CommandResult
from math_engine.catalog.models import SolverFamily
from math_engine.solvers import (
    ClaimScope,
    ExactLpCertificateArtifact,
    ExactLpCertificateProblem,
    ExactRational,
    ExactRationalLpSolverPlugin,
    NativeCppSolverPlugin,
    NativeSearchSpec,
    NativeWitnessPayload,
    SatDratSolverPlugin,
    SatProblemSpec,
    SolverCapability,
    SolverInput,
    SolverOutcomeStatus,
    SolverRegistry,
    SolverResult,
    SymbolicElimCertificateArtifact,
    SymbolicElimProblem,
    SymbolicElimSolverPlugin,
    UnivariatePolySpec,
    build_default_solver_registry,
    compute_exact_poly_determinant,
    encode_ramsey_r33_cnf,
    is_prime_modulus,
    make_deadline_command_runner,
    make_rlimit_preexec,
    run_highs_lp_producer,
    run_nauty_geng_count,
    run_process_group_bounded,
    verify_ap_free_permutation,
    verify_exact_lp_dual,
    verify_fraction_free_pd,
    verify_lp_certificate_artifact,
    verify_magma_ast_witness,
    verify_magma_table_witness,
    verify_root_bound_elimination,
    verify_symmetry_clauses_equisatisfiable,
    verify_witness_matches_spec,
)
from tests._solver_request_fixtures import make_solver_request

HEAD_SHA = "a" * 40
HEX64 = "b" * 64


def _req(
    work_dir: Path,
    problem_key: str,
    payload_json: str,
    timeout: float = 20.0,
    max_memory_mb: int = 2048,
) -> SolverInput:
    return make_solver_request(
        work_dir,
        problem_key,
        payload_json,
        head_sha=HEAD_SHA,
        timeout=timeout,
        max_memory_mb=max_memory_mb,
    )


def test_solver_registry_process_group_cleanup_and_invariants(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    reg = build_default_solver_registry()
    specs = reg.specs()
    assert len(specs) == len(reg.list_plugins())
    assert reg.get("sat_drat_symmetry").spec.capability is SolverCapability.CERTIFIER

    with pytest.raises(ValueError, match="Duplicate"):
        reg.register(reg.registration("sat_drat_symmetry"))
    with pytest.raises(KeyError, match="Unknown solver"):
        SolverRegistry().get("missing")

    # Shared make_rlimit_preexec enforces RLIMIT_AS and optional setsid
    recorded_limits: list[tuple[int, tuple[int, int]]] = []
    setsid_calls: list[int] = []
    monkeypatch.setattr(resource, "setrlimit", lambda k, v: recorded_limits.append((k, v)))
    monkeypatch.setattr(os, "setsid", lambda: setsid_calls.append(1))
    make_rlimit_preexec(256, new_session=False)()
    make_rlimit_preexec(512, new_session=True)()
    assert len(recorded_limits) == 2 and len(setsid_calls) == 1
    monkeypatch.undo()

    # Adversarial regression (follow-up #2): child closes stdout+stderr then sleeps -> reaped!
    pid_file = tmp_path / "child.pid"
    t0 = time.monotonic()
    rc_eof, _out, _err = run_process_group_bounded(
        [
            sys.executable,
            "-c",
            f"import os, time; open({str(pid_file)!r}, 'w').write(str(os.getpid())); "
            "os.close(1); os.close(2); time.sleep(5)",
        ],
        timeout_seconds=0.25,
    )
    elapsed = time.monotonic() - t0
    assert rc_eof == 124 and elapsed < 2.0
    child_pid = int(pid_file.read_text(encoding="utf-8"))
    with pytest.raises(ProcessLookupError):
        os.kill(child_pid, 0)

    # Stderr cap overflow kills child immediately & timeout <= 0 returns 124
    rc_err_cap, _o2, e2 = run_process_group_bounded(
        [sys.executable, "-c", "import sys; sys.stderr.write('x' * 4096)"],
        timeout_seconds=5.0,
        max_stderr_bytes=128,
    )
    assert rc_err_cap == -2 and b"stderr cap" in e2
    assert run_process_group_bounded([sys.executable, "-c", "pass"], timeout_seconds=0.0)[0] == 124

    # Adversarial regression (Root Repro #2): 1MB stdin + non-reading sleeping child @ 0.05s cap!
    t_stdin = time.monotonic()
    rc_stdin, _os, _es = run_process_group_bounded(
        [sys.executable, "-c", "import time; time.sleep(1.0)"],
        timeout_seconds=0.05,
        stdin_bytes=b"x" * 1_048_576,
    )
    assert rc_stdin == 124 and (time.monotonic() - t_stdin) < 0.5

    # BrokenPipe on stdin when child exits immediately without reading 1MB stdin -> exits cleanly!
    rc_bp, _obp, _ebp = run_process_group_bounded(
        [sys.executable, "-c", "pass"],
        timeout_seconds=5.0,
        stdin_bytes=b"x" * 1_048_576,
    )
    assert rc_bp == 0

    expired_runner = make_deadline_command_runner(time.monotonic() - 1.0, max_memory_mb=512)
    assert expired_runner(["echo", "hi"]).exit_code == 124

    # VERIFIED requires independently_verified=True AND receipt path + sha256
    with pytest.raises(ValueError, match="independently_verified=True"):
        SolverResult(
            solver_id="s",
            family=SolverFamily.SAT_DRAT_SYMMETRY,
            capability=SolverCapability.CERTIFIER,
            problem_key="p",
            outcome=SolverOutcomeStatus.VERIFIED,
            claim_scope=ClaimScope.FINITE_WITNESS,
            producer_claimed_hit=True,
            independently_verified=False,
            detail="bad",
        )
    with pytest.raises(ValueError, match="verified_receipt_path"):
        SolverResult(
            solver_id="s",
            family=SolverFamily.SAT_DRAT_SYMMETRY,
            capability=SolverCapability.CERTIFIER,
            problem_key="p",
            outcome=SolverOutcomeStatus.VERIFIED,
            claim_scope=ClaimScope.FINITE_WITNESS,
            producer_claimed_hit=True,
            independently_verified=True,
            detail="missing receipt",
        )
    with pytest.raises(ValueError, match="only valid with outcome=VERIFIED"):
        SolverResult(
            solver_id="s",
            family=SolverFamily.SAT_DRAT_SYMMETRY,
            capability=SolverCapability.CERTIFIER,
            problem_key="p",
            outcome=SolverOutcomeStatus.REJECTED,
            claim_scope=ClaimScope.DISCOVERY,
            producer_claimed_hit=True,
            independently_verified=True,
            verified_receipt_path="/tmp/r.json",
            receipt_sha256=HEX64,
            detail="contradiction",
        )


def test_sat_drat_plugin_real_cadical_drat_trim_and_symmetry_soundness(tmp_path: Path) -> None:
    plugin = SatDratSolverPlugin()

    # Adversarial regression #2: base=[[1]] + unverified symmetry=[[-1]] MUST be REJECTED!
    adv_sat = SatProblemSpec(
        num_vars=1,
        base_clauses=((1,),),
        symmetry_clauses=((-1,),),
        symmetry_justification="unproved symmetry",
        encoding_bridge_note="satisfiable base formula",
        expected_mode="auto",
    )
    res_adv = plugin.solve(_req(tmp_path / "adv", "adv:sym", adv_sat.model_dump_json()))
    assert res_adv.outcome is SolverOutcomeStatus.REJECTED
    assert res_adv.independently_verified is False

    assert verify_symmetry_clauses_equisatisfiable(1, ((1,),), ())[0] is True
    assert verify_symmetry_clauses_equisatisfiable(1, ((1,), (-1,)), ((2,),))[0] is False
    assert verify_symmetry_clauses_equisatisfiable(2, ((1,), (-1,)), ((1, 2),))[0] is False
    assert verify_symmetry_clauses_equisatisfiable(2, ((1,), (-1,)), ((1,), (2,)))[0] is False

    # 1. Real K_5 Ramsey R(3,3) -> SAT witness + real nauty-geng on 4 vertices (11 graphs)
    k5 = encode_ramsey_r33_cnf(5).model_copy(update={"nauty_graph_order": 4})
    res_sat = plugin.solve(_req(tmp_path / "k5", "ramsey:k5", k5.model_dump_json()))
    assert res_sat.outcome is SolverOutcomeStatus.VERIFIED
    assert res_sat.claim_scope is ClaimScope.FINITE_WITNESS
    assert res_sat.run_id == "test-run" and res_sat.head_sha == HEAD_SHA
    assert res_sat.artifact_hashes["nauty_orbit_count"] == "11"

    # 2. Real K_6 Ramsey R(3,3) -> UNSAT verified by real drat-trim ('s VERIFIED')
    k6 = encode_ramsey_r33_cnf(6)
    res_unsat = plugin.solve(_req(tmp_path / "k6", "ramsey:k6", k6.model_dump_json()))
    assert res_unsat.outcome is SolverOutcomeStatus.VERIFIED
    assert res_unsat.claim_scope is ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
    assert "drat_proof_sha256" in res_unsat.artifact_hashes

    # 3. Direct domain-checker failure path
    from math_engine.solvers.sat_drat import _default_domain_checker

    bad_sat_spec = SatProblemSpec(
        num_vars=1,
        base_clauses=((1,),),
        symmetry_justification="none",
        encoding_bridge_note="unit",
        expected_mode="sat_witness",
    )
    with pytest.raises(ValueError, match="Base problem clause 1 violated"):
        _default_domain_checker(bad_sat_spec)({1: False})

    # 4. Injected runner paths: nauty error, timeout, inconclusive, sat/unsat rejected
    fail_nauty = SatDratSolverPlugin(run_cmd=lambda _c: CommandResult(1, "", "nauty err"))
    ok_n, cnt_n, _ = run_nauty_geng_count(4, run_cmd=lambda _c: CommandResult(1, "", "fail"))
    assert ok_n is False and cnt_n == 0
    assert (
        fail_nauty.solve(_req(tmp_path / "nf", "p", k5.model_dump_json())).outcome
        is SolverOutcomeStatus.ERROR
    )
    assert (
        SatDratSolverPlugin(run_cmd=lambda _c: CommandResult(124, "", "timeout"))
        .solve(_req(tmp_path / "to", "p", k6.model_dump_json()))
        .outcome
        is SolverOutcomeStatus.TIMEOUT
    )
    assert (
        SatDratSolverPlugin(run_cmd=lambda _c: CommandResult(3, "", "unknown"))
        .solve(_req(tmp_path / "inc", "p", k6.model_dump_json()))
        .outcome
        is SolverOutcomeStatus.DISPATCHED_INCONCLUSIVE
    )

    sat_only = k6.model_copy(update={"expected_mode": "sat_witness"})
    rej_sat = SatDratSolverPlugin(
        run_cmd=lambda _c: CommandResult(20, "", ""),
        domain_checker_factory=lambda _s: lambda _a: "ok",
    )
    assert (
        rej_sat.solve(_req(tmp_path / "rs", "p", sat_only.model_dump_json())).outcome
        is SolverOutcomeStatus.REJECTED
    )

    unsat_only = k6.model_copy(update={"expected_mode": "unsat_drat"})

    def _bad_drat(cmd: object) -> CommandResult:
        assert isinstance(cmd, list)
        if cmd[0] == "cadical":
            Path(cmd[-1]).write_text("0\n", encoding="utf-8")
            return CommandResult(20, "", "")
        return CommandResult(1, "s NOT VERIFIED", "")

    assert (
        SatDratSolverPlugin(run_cmd=_bad_drat)
        .solve(_req(tmp_path / "ru", "p", unsat_only.model_dump_json()))
        .outcome
        is SolverOutcomeStatus.REJECTED
    )
    assert (
        SatDratSolverPlugin(run_cmd=lambda _c: CommandResult(10, "v 1 0\n", ""))
        .solve(_req(tmp_path / "ru2", "p", unsat_only.model_dump_json()))
        .outcome
        is SolverOutcomeStatus.REJECTED
    )


def test_exact_lp_cert_plugin_sealed_artifacts_and_no_unproved_reduction(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    plugin = ExactRationalLpSolverPlugin()

    # Adversarial regression #3 & #4: no REDUCTION from prose note; matrix_a alters hash
    lp_a1 = ExactLpCertificateProblem(
        matrix_a=((ExactRational(num=1),),),
        rhs_b=(ExactRational(num=1),),
        obj_c=(ExactRational(num=1),),
        target_upper_bound=ExactRational(num=1),
        transfer_margin=ExactRational(num=0),
        transfer_theorem_note="No transfer theorem supplied",
        candidate_dual_y=(ExactRational(num=1),),
        use_highs_producer=False,
    )
    lp_a2 = lp_a1.model_copy(update={"matrix_a": ((ExactRational(num=2),),)})
    res_a1 = plugin.solve(_req(tmp_path / "a1", "lp:a1", lp_a1.model_dump_json()))
    res_a2 = plugin.solve(_req(tmp_path / "a2", "lp:a2", lp_a2.model_dump_json()))
    assert res_a1.outcome is SolverOutcomeStatus.VERIFIED
    assert res_a1.claim_scope is ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
    assert res_a2.outcome is SolverOutcomeStatus.VERIFIED
    assert (
        res_a1.artifact_hashes["certificate_sha256"]
        != res_a2.artifact_hashes["certificate_sha256"]
    )

    cert_loaded = ExactLpCertificateArtifact.model_validate_json(
        (tmp_path / "a1" / "exact_lp_certificate.json").read_text(encoding="utf-8")
    )
    assert verify_lp_certificate_artifact(cert_loaded)[0] is True
    assert (
        verify_lp_certificate_artifact(
            cert_loaded.model_copy(update={"symmetric_pd_matrix": ((4, 1), (1, 4))})
        )[0]
        is True
    )
    assert (
        verify_lp_certificate_artifact(
            cert_loaded.model_copy(update={"symmetric_pd_matrix": ((1, 2), (2, 1))})
        )[0]
        is False
    )
    assert (
        verify_lp_certificate_artifact(
            cert_loaded.model_copy(update={"matrix_a": ((ExactRational(num=0),),)})
        )[0]
        is False
    )
    assert (
        verify_exact_lp_dual(
            lp_a1.model_copy(update={"target_upper_bound": ExactRational(num=0)}),
            (ExactRational(num=1),),
        )[0]
        is False
    )

    # Real HiGHS LP + FLINT exact dual + Bareiss PD matrix -> CERTIFIED_FINITE_OBSTRUCTION
    lp = ExactLpCertificateProblem(
        matrix_a=(
            (ExactRational(num=1), ExactRational(num=2)),
            (ExactRational(num=2), ExactRational(num=1)),
        ),
        rhs_b=(ExactRational(num=4), ExactRational(num=4)),
        obj_c=(ExactRational(num=1), ExactRational(num=1)),
        target_upper_bound=ExactRational(num=3, den=1),
        transfer_margin=ExactRational(num=1, den=6),
        transfer_theorem_note="Finite averaging bound plus 1/6 margin <= 3.",
        symmetric_pd_matrix=((4, 1), (1, 4)),
        use_highs_producer=True,
    )
    res_ok = plugin.solve(_req(tmp_path / "lp_ok", "lp:hypercube", lp.model_dump_json()))
    assert res_ok.outcome is SolverOutcomeStatus.VERIFIED
    assert res_ok.claim_scope is ClaimScope.CERTIFIED_FINITE_OBSTRUCTION

    lp_bad = lp.model_copy(update={"target_upper_bound": ExactRational(num=2, den=1)})
    assert (
        plugin.solve(_req(tmp_path / "lp_rej", "lp:rej", lp_bad.model_dump_json())).outcome
        is SolverOutcomeStatus.REJECTED
    )
    lp_bad_pd = lp.model_copy(update={"symmetric_pd_matrix": ((1, 2), (2, 1))})
    assert (
        plugin.solve(_req(tmp_path / "lp_pd", "lp:pd", lp_bad_pd.model_dump_json())).outcome
        is SolverOutcomeStatus.REJECTED
    )
    lp_unsup = lp.model_copy(update={"use_highs_producer": False})
    assert (
        plugin.solve(_req(tmp_path / "lp_u", "lp:u", lp_unsup.model_dump_json())).outcome
        is SolverOutcomeStatus.UNSUPPORTED
    )

    assert verify_fraction_free_pd(())[0] is False
    assert verify_fraction_free_pd(((1, 2), (3, 1)))[0] is False
    assert verify_fraction_free_pd(((0, 0), (0, 1)))[0] is False
    assert verify_fraction_free_pd(((2, 1, 0), (1, 2, 1), (0, 1, 2)))[0] is True
    lp_dim = lp.model_copy(update={"rhs_b": (ExactRational(num=4),)})
    assert verify_exact_lp_dual(lp_dim, (ExactRational(num=1),))[0] is False
    assert verify_exact_lp_dual(lp, (ExactRational(num=1),))[0] is False
    assert verify_exact_lp_dual(lp, (ExactRational(num=-1), ExactRational(num=1)))[0] is False
    assert verify_exact_lp_dual(lp, (ExactRational(num=0), ExactRational(num=0)))[0] is False

    # Producer timeout, producer error, verifier subprocess timeout, verifier nonzero
    import math_engine.solvers.exact_lp_cert as lp_mod

    monkeypatch.setattr(lp_mod, "run_process_group_bounded", lambda *_a, **_k: (124, b"", b"to"))
    assert (
        plugin.solve(_req(tmp_path / "lp_to", "lp:to", lp.model_dump_json())).outcome
        is SolverOutcomeStatus.TIMEOUT
    )
    assert (
        plugin.solve(_req(tmp_path / "lp_vto", "lp:vto", lp_a1.model_dump_json())).outcome
        is SolverOutcomeStatus.TIMEOUT
    )
    monkeypatch.setattr(lp_mod, "run_process_group_bounded", lambda *_a, **_k: (1, b"", b"err"))
    with pytest.raises(RuntimeError, match="HiGHS producer exited 1"):
        run_highs_lp_producer(lp, timeout_seconds=5.0)
    assert (
        plugin.solve(_req(tmp_path / "lp_err", "lp:err", lp.model_dump_json())).outcome
        is SolverOutcomeStatus.ERROR
    )
    assert (
        plugin.solve(_req(tmp_path / "lp_verr", "lp:verr", lp_a1.model_dump_json())).outcome
        is SolverOutcomeStatus.REJECTED
    )


def test_symbolic_elim_plugin_flint_primality_whole_job_cap_and_z3(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    plugin = SymbolicElimSolverPlugin()

    # Exact FLINT primality handles huge 61-bit Mersenne prime instantly and bounds < 2^64
    assert is_prime_modulus(0) is False and is_prime_modulus(1) is False
    assert is_prime_modulus(2) is True and is_prime_modulus(4) is False
    assert is_prime_modulus(2305843009213693951) is True
    assert is_prime_modulus(1 << 64) is False

    with pytest.raises(ValidationError, match="not prime"):
        SymbolicElimProblem(
            modulus=4,
            matrix_rows=((UnivariatePolySpec(coeffs=(0, 2)),),),
            required_distinct_roots=2,
            nonvanishing_coeff_note="2x mod 4",
            exceptional_denominators_note="none",
            root_count_bridge_note="composite ring",
        )
    with pytest.raises(ValueError, match="0 or prime"):
        compute_exact_poly_determinant(((UnivariatePolySpec(coeffs=(0, 2)),),), modulus=4)

    # Adversarial regression (follow-up #3): huge prime modulus with 0.01s cap MUST finish fast!
    huge_json = (
        '{"modulus": 2305843009213693951, "matrix_rows": [[{"coeffs": [0, 1]}]], '
        '"required_distinct_roots": 2, "nonvanishing_coeff_note": "x", '
        '"exceptional_denominators_note": "none", "root_count_bridge_note": "b"}'
    )
    t0 = time.monotonic()
    res_huge = plugin.solve(_req(tmp_path / "huge", "sym:huge", huge_json, timeout=0.01))
    assert (time.monotonic() - t0) < 1.0
    assert res_huge.outcome in {SolverOutcomeStatus.TIMEOUT, SolverOutcomeStatus.VERIFIED}

    # Composite modulus passed raw into solve() is REJECTED inside capped child job
    comp_json = (
        '{"modulus": 4, "matrix_rows": [[{"coeffs": [0, 2]}]], '
        '"required_distinct_roots": 2, "nonvanishing_coeff_note": "2x", '
        '"exceptional_denominators_note": "none", "root_count_bridge_note": "b"}'
    )
    res_comp = plugin.solve(_req(tmp_path / "comp", "sym:comp", comp_json))
    assert res_comp.outcome is SolverOutcomeStatus.REJECTED

    # F_2[x] 2x2 matrix -> CERTIFIED_FINITE_OBSTRUCTION & sealed full matrix_rows
    f2_prob = SymbolicElimProblem(
        modulus=2,
        matrix_rows=(
            (UnivariatePolySpec(coeffs=(0, 0, 1)), UnivariatePolySpec(coeffs=())),
            (UnivariatePolySpec(coeffs=(1,)), UnivariatePolySpec(coeffs=(0, 1, 0, 1))),
        ),
        required_distinct_roots=5,
        expected_x_divisibility=2,
        nonvanishing_coeff_note="Leading term x^5 has coefficient 1 in F_2.",
        exceptional_denominators_note="Integral over F_2[x]; no denominator cleared.",
        root_count_bridge_note="Common zero requires 5 distinct roots > degree bound 3.",
    )
    res_f2 = plugin.solve(_req(tmp_path / "sym_f2", "sidon:f2", f2_prob.model_dump_json()))
    assert res_f2.outcome is SolverOutcomeStatus.VERIFIED
    assert res_f2.claim_scope is ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
    art = SymbolicElimCertificateArtifact.model_validate_json(
        (tmp_path / "sym_f2" / "symbolic_elim_witness.json").read_text(encoding="utf-8")
    )
    assert art.problem.matrix_rows == f2_prob.matrix_rows

    # Z[x] & F_3[x] Bareiss: non-zero pivot, zero-pivot row swap, singular column
    assert (
        compute_exact_poly_determinant(
            (
                (UnivariatePolySpec(coeffs=(1,)), UnivariatePolySpec(coeffs=(0, 1))),
                (UnivariatePolySpec(coeffs=(2,)), UnivariatePolySpec(coeffs=(0, 1))),
            ),
            modulus=0,
        )
        == (0, -1)
    )
    assert (
        compute_exact_poly_determinant(
            (
                (UnivariatePolySpec(coeffs=()), UnivariatePolySpec(coeffs=(1,))),
                (UnivariatePolySpec(coeffs=(0, 1)), UnivariatePolySpec(coeffs=(2,))),
            ),
            modulus=0,
        )
        == (0, -1)
    )
    assert (
        compute_exact_poly_determinant(
            (
                (UnivariatePolySpec(coeffs=()), UnivariatePolySpec(coeffs=(1,))),
                (UnivariatePolySpec(coeffs=()), UnivariatePolySpec(coeffs=(2,))),
            ),
            modulus=0,
        )
        == ()
    )
    assert (
        compute_exact_poly_determinant(
            (
                (UnivariatePolySpec(coeffs=()), UnivariatePolySpec(coeffs=(1,))),
                (UnivariatePolySpec(coeffs=(0, 1)), UnivariatePolySpec(coeffs=(2,))),
            ),
            modulus=3,
        )
        == (0, 2)
    )
    assert (
        compute_exact_poly_determinant(
            (
                (UnivariatePolySpec(coeffs=(1, 1)), UnivariatePolySpec(coeffs=(1, 1))),
                (UnivariatePolySpec(coeffs=(1,)), UnivariatePolySpec(coeffs=(1,))),
            ),
            modulus=3,
        )
        == ()
    )

    z_prob = f2_prob.model_copy(
        update={
            "modulus": 0,
            "matrix_rows": ((UnivariatePolySpec(coeffs=(1, 1)),),),
            "expected_x_divisibility": 0,
            "required_distinct_roots": 2,
        }
    )
    assert verify_root_bound_elimination(z_prob)[0] is True
    with pytest.raises(ValueError, match="must be square"):
        compute_exact_poly_determinant(((UnivariatePolySpec(coeffs=(1,)),), ()), modulus=2)

    zero_prob = f2_prob.model_copy(
        update={
            "matrix_rows": (
                (UnivariatePolySpec(coeffs=(1,)), UnivariatePolySpec(coeffs=(1,))),
                (UnivariatePolySpec(coeffs=(1,)), UnivariatePolySpec(coeffs=(1,))),
            )
        }
    )
    assert (
        plugin.solve(_req(tmp_path / "sym_0", "sidon:0", zero_prob.model_dump_json())).outcome
        is SolverOutcomeStatus.REJECTED
    )
    assert verify_root_bound_elimination(zero_prob)[0] is False
    div_fail = f2_prob.model_copy(update={"expected_x_divisibility": 4})
    assert verify_root_bound_elimination(div_fail)[0] is False
    root_fail = f2_prob.model_copy(update={"required_distinct_roots": 2})
    assert verify_root_bound_elimination(root_fail)[0] is False

    import math_engine.solvers.symbolic_elim as sym_mod

    monkeypatch.setattr(sym_mod, "run_process_group_bounded", lambda *_a, **_k: (124, b"", b""))
    assert (
        plugin.solve(_req(tmp_path / "sym_to", "sidon:to", f2_prob.model_dump_json())).outcome
        is SolverOutcomeStatus.TIMEOUT
    )
    monkeypatch.setattr(sym_mod, "run_process_group_bounded", lambda *_a, **_k: (1, b"", b"boom"))
    assert (
        plugin.solve(_req(tmp_path / "sym_err", "sidon:err", f2_prob.model_dump_json())).outcome
        is SolverOutcomeStatus.REJECTED
    )


def test_native_cpp20_plugin_cache_spec_binding_magma_ast_and_budgets(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    cache_dir = tmp_path / "bin_cache"
    plugin = NativeCppSolverPlugin(cache_dir=cache_dir)

    # 1. Real C++20 -O3 compile miss -> second solve reuses verified digest-keyed binary cache!
    monkeypatch.delenv("ERDOS_IMAGE_DIGEST", raising=False)
    ap_spec = NativeSearchSpec(mode="monotone_ap_perm", arg1=5, arg2="3", max_nodes=100000)
    res_ap = plugin.solve(_req(tmp_path / "ap5", "erdos:195_n5", ap_spec.model_dump_json()))
    assert res_ap.outcome is SolverOutcomeStatus.VERIFIED
    assert res_ap.artifact_hashes["compile_cache_hit"] == "false"

    ast_spec = NativeSearchSpec(
        mode="magma_ast",
        arg1=3,
        arg2="x*y = y*x",
        arg3="((x*y)*z)*w = x*(y*(z*w))",
        max_nodes=50000,
    )
    res_ast = plugin.solve(
        _req(tmp_path / "ast3", "eq:comm_not_assoc4", ast_spec.model_dump_json())
    )
    assert res_ast.outcome is SolverOutcomeStatus.VERIFIED
    assert res_ast.artifact_hashes["compile_cache_hit"] == "true"
    assert (
        res_ast.artifact_hashes["cpp_binary_sha256"]
        == res_ap.artifact_hashes["cpp_binary_sha256"]
    )

    # Tampered cached binary fails digest check and recompiles cleanly (fail-closed)
    cached_bins = list(cache_dir.rglob("comb_search"))
    assert len(cached_bins) == 1
    cached_bins[0].write_bytes(b"corrupted")
    mag_spec = NativeSearchSpec(
        mode="magma_search", arg1=3, arg2="non_assoc_comm", max_nodes=100000
    )
    res_mag = plugin.solve(_req(tmp_path / "mag3", "eq:comm_non_assoc", mag_spec.model_dump_json()))
    assert res_mag.outcome is SolverOutcomeStatus.VERIFIED
    assert res_mag.artifact_hashes["compile_cache_hit"] == "false"

    # Default cache dir path & ERDOS_CPP_CACHE_DIR override covered on eq65_not_eq359 n=2
    monkeypatch.setenv("ERDOS_CPP_CACHE_DIR", str(tmp_path / "env_cache"))
    eq_spec = NativeSearchSpec(mode="magma_search", arg1=2, arg2="eq65_not_eq359", max_nodes=50000)
    res_inc = NativeCppSolverPlugin().solve(
        _req(tmp_path / "eq2", "eq:65_359", eq_spec.model_dump_json())
    )
    assert res_inc.outcome is SolverOutcomeStatus.DISPATCHED_INCONCLUSIVE
    monkeypatch.delenv("ERDOS_CPP_CACHE_DIR", raising=False)
    assert (
        NativeCppSolverPlugin()
        .solve(_req(tmp_path / "eq2b", "eq:65_359", eq_spec.model_dump_json()))
        .outcome
        is SolverOutcomeStatus.DISPATCHED_INCONCLUSIVE
    )
    assert res_inc.payload_sha256 is not None and res_inc.head_sha == HEAD_SHA

    # Adversarial regression #5: producer echoes n=3, k=4 ([0,1,2]) for n=3, k=3 -> REJECTED!
    ap3_spec = NativeSearchSpec(mode="monotone_ap_perm", arg1=3, arg2="3", max_nodes=1000)
    cheat_cpp = tmp_path / "cheat.cpp"
    cheat_cpp.write_text(
        '#include <iostream>\nint main(){std::cout << "{\\"mode\\":\\"monotone_ap_perm\\",'
        '\\"n\\":3,\\"k\\":4,\\"found\\":true,\\"nodes\\":1,\\"permutation\\":[0,1,2]}\\n";'
        "return 0;}\n",
        encoding="utf-8",
    )
    res_cheat = NativeCppSolverPlugin(source_path=cheat_cpp, cache_dir=cache_dir).solve(
        _req(tmp_path / "cheat", "adv:k_swap", ap3_spec.model_dump_json())
    )
    assert res_cheat.outcome is SolverOutcomeStatus.REJECTED

    # Direct spec-binding and AST/magma verifier edge cases
    assert (
        verify_witness_matches_spec(
            NativeWitnessPayload(mode="magma_search", n=3, found=True, nodes=1, law_mode="wrong"),
            mag_spec,
        )[0]
        is False
    )
    assert (
        verify_witness_matches_spec(
            NativeWitnessPayload(
                mode="magma_search", n=2, found=True, nodes=1, law_mode="non_assoc_comm"
            ),
            mag_spec,
        )[0]
        is False
    )
    assert (
        verify_witness_matches_spec(
            NativeWitnessPayload(
                mode="magma_ast", n=3, found=True, nodes=1, lhs_expr="x=x", rhs_expr="y=y"
            ),
            ast_spec,
        )[0]
        is False
    )
    assert verify_magma_table_witness((0, 0, 0, 0), 2, "unknown_law")[0] is False
    assert verify_ap_free_permutation((0, 0, 1), 3, 3)[0] is False
    assert verify_ap_free_permutation((0, 1, 2, 3), 4, 3)[0] is False
    assert verify_ap_free_permutation((3, 2, 1, 0), 4, 3)[0] is False
    assert verify_magma_table_witness((0, 1), 2, "non_assoc_comm")[0] is False
    assert verify_magma_table_witness((1, 0, 0, 1), 2, "non_assoc_comm")[0] is False
    assert verify_magma_table_witness((0, 1, 0, 1), 2, "non_assoc_comm")[0] is False
    assert verify_magma_table_witness((0, 0, 0, 1), 2, "non_assoc_comm")[0] is False
    assert verify_magma_table_witness((0, 0, 0, 0), 2, "eq65_not_eq359")[0] is False
    assert verify_magma_table_witness((0, 1, 0, 1), 2, "eq65_not_eq359")[0] is False
    assert verify_magma_table_witness((1, 0, 1, 0), 2, "eq65_not_eq359")[0] is False
    assert verify_magma_table_witness((0,), 1, "eq65_not_eq359")[0] is False
    assert verify_magma_ast_witness((0,), 2, "x=x", "x=y")[0] is False
    assert verify_magma_ast_witness((0, 1, 0, 1), 2, "x*y=y*x", "x=y")[0] is False
    assert verify_magma_ast_witness((0, 0, 0, 0), 2, "x=x", "x*y=y*x")[0] is False
    with pytest.raises(ValueError, match="exactly one '='"):
        verify_magma_ast_witness((0, 0, 0, 0), 2, "x*x", "x=x")
    with pytest.raises(ValueError, match="Unexpected end"):
        verify_magma_ast_witness((0, 0, 0, 0), 2, "x* = x", "x=x")
    with pytest.raises(ValueError, match="Missing '\\)'"):
        verify_magma_ast_witness((0, 0, 0, 0), 2, "(x*y = x", "x=x")
    with pytest.raises(ValueError, match="Unexpected symbol"):
        verify_magma_ast_witness((0, 0, 0, 0), 2, "q = x", "x=x")
    with pytest.raises(ValueError, match="Trailing tokens"):
        verify_magma_ast_witness((0, 0, 0, 0), 2, "x y = x", "x=x")

    # Missing source, compile failure, stdout overflow, timeout, nonzero exit, post-verify timeout
    assert (
        NativeCppSolverPlugin(source_path=tmp_path / "missing.cpp")
        .solve(_req(tmp_path / "m", "p", ap_spec.model_dump_json()))
        .outcome
        is SolverOutcomeStatus.ERROR
    )
    bad_cpp = tmp_path / "bad.cpp"
    bad_cpp.write_text("int main() { broken syntax", encoding="utf-8")
    assert (
        NativeCppSolverPlugin(source_path=bad_cpp, cache_dir=cache_dir)
        .solve(_req(tmp_path / "bc", "p", ap_spec.model_dump_json()))
        .outcome
        is SolverOutcomeStatus.ERROR
    )
    spam_cpp = tmp_path / "spam.cpp"
    spam_cpp.write_text(
        '#include <iostream>\n#include <string>\nint main(){std::string s(300000,\'a\');'
        "std::cout<<s;return 0;}\n",
        encoding="utf-8",
    )
    assert (
        NativeCppSolverPlugin(source_path=spam_cpp, cache_dir=cache_dir)
        .solve(_req(tmp_path / "spam", "p", ap_spec.model_dump_json()))
        .outcome
        is SolverOutcomeStatus.ERROR
    )

    monkeypatch.setenv("ERDOS_IMAGE_DIGEST", "sha256:" + "c" * 64)
    sleep_cpp = tmp_path / "sleep.cpp"
    sleep_cpp.write_text(
        "#include <chrono>\n#include <thread>\n"
        "int main(){std::this_thread::sleep_for(std::chrono::seconds(5));return 0;}\n",
        encoding="utf-8",
    )
    res_to = NativeCppSolverPlugin(source_path=sleep_cpp, cache_dir=cache_dir).solve(
        _req(tmp_path / "to", "p", ap_spec.model_dump_json(), timeout=2.5)
    )
    assert res_to.outcome is SolverOutcomeStatus.TIMEOUT
    assert res_to.artifact_hashes["image_digest"] == "sha256:" + "c" * 64

    fail_cpp = tmp_path / "fail.cpp"
    fail_cpp.write_text("int main(){return 7;}\n", encoding="utf-8")
    assert (
        NativeCppSolverPlugin(source_path=fail_cpp, cache_dir=cache_dir)
        .solve(_req(tmp_path / "fe", "p", ap_spec.model_dump_json()))
        .outcome
        is SolverOutcomeStatus.ERROR
    )

    import math_engine.solvers.native_runner as nr_mod

    # Compile timeout
    monkeypatch.setattr(nr_mod, "run_process_group_bounded", lambda *_a, **_k: (124, b"", b""))
    assert (
        NativeCppSolverPlugin(cache_dir=tmp_path / "empty_cache")
        .solve(_req(tmp_path / "cto", "p", ap_spec.model_dump_json()))
        .outcome
        is SolverOutcomeStatus.TIMEOUT
    )

    # Post-verify deadline exhaustion -> TIMEOUT
    monkeypatch.undo()
    clock = [10.0]
    real_verify = nr_mod.verify_witness_matches_spec

    def _slow_verify(
        loaded: NativeWitnessPayload, spec_arg: NativeSearchSpec
    ) -> tuple[bool, str]:
        out_v = real_verify(loaded, spec_arg)
        clock[0] = 50.0
        return out_v

    monkeypatch.setattr(time, "monotonic", lambda: clock[0])
    monkeypatch.setattr(nr_mod, "verify_witness_matches_spec", _slow_verify)
    assert (
        plugin.solve(_req(tmp_path / "pvto", "p", ap_spec.model_dump_json(), timeout=2.0)).outcome
        is SolverOutcomeStatus.TIMEOUT
    )
