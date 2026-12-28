"""Independent tiny-instance semantic controls for pure-stdlib CNF encodings and signature match."""

from __future__ import annotations

import hashlib
import itertools
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from math_engine.adapters.venue_registry import PriorArtClassification, VenueStatus
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.batch_encodings import (
    c5_blowup_graph,
    encode_dissociated_positive_box_cnf,
    encode_strong_edge_coloring_cnf,
)
from math_engine.catalog.models import (
    CatalogId,
    CatalogStatus,
    EligibilityDecision,
    EligibilityDisposition,
    PublicProblemProjection,
    RankedCatalogQueue,
    RankedProblemEntry,
    SignalScore,
    SolverFamily,
    compute_queue_sha256,
)
from math_engine.catalog.pipeline import load_ranked_queue, write_ranked_queue
from math_engine.encoders import (
    EncoderContext,
    build_default_encoder_registry,
    build_encoder_context_from_paths,
    encode_ranked_queue,
)
from math_engine.encoders.formal_signature import (
    extract_declared_signature,
    match_canonical_family,
)
from math_engine.encoders.models import VerifiedFormalSource
from math_engine.encoders.source_prepare_models import (
    CapturedSource,
    PreparationEntry,
    PreparationManifest,
    SourceSelection,
)
from math_engine.solvers.contracts import (
    ClaimScope,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
)
from math_engine.solvers.receipt_verify import verify_receipt_for_request_budgeted
from math_engine.solvers.sat_drat import SatDratSolverPlugin, SatProblemSpec

LEAN_628 = """/-
Copyright 2026 The Formal Conjectures Authors.
-/
module
public import FormalConjecturesUtil
@[expose] public section
namespace Erdos628
open SimpleGraph
/-- Tihany conjecture docstring. -/
@[category research open, AMS 5]
theorem erdos_628 (V : Type*) [Fintype V] (G : SimpleGraph V) (k : \u2115)
    (hG_chrom : G.chromaticNumber = (k : \u2115∞))
    (hG_clique : G.CliqueFree k)
    (a b : \u2115) (ha : a ≥ 2) (hb : b ≥ 2) (hab : a + b = k + 1) :
    ∃ (s : Set V),
      (G.induce s).chromaticNumber ≥ (a : \u2115∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (b : \u2115∞) := by
  sorry
end Erdos628
"""

LEAN_149 = """module
public import FormalConjecturesUtil
@[expose] public section
open Finset SimpleGraph
namespace Erdos149
/-- Erdős-Nešetřil conjecture. -/
@[category research open, AMS 5, question]
theorem erdos_149 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (G.strongChromaticIndex : \u211d) ≤ 5 / 4 * (G.maxDegree : \u211d) ^ 2 := by
  sorry

@[category research solved, AMS 5]
theorem erdos_149.variants.max_degree_le_three (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.maxDegree ≤ 3) :
    G.strongChromaticIndex ≤ 10 := by
  sorry
end Erdos149
"""

LEAN_963 = """module
public import FormalConjecturesUtil
@[expose] public section
open Filter Asymptotics
namespace Erdos963
noncomputable def f (n : \u2115) : \u2115 :=
  sSup {k : \u2115 | ∀ A : Finset \u211d, A.card = n →
    ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set \u211d)}

@[category research open, question, AMS 5 11]
theorem erdos_963.parts.ii : ∀ n : \u2115, 1 ≤ n → Nat.log 2 n ≤ f n := by
  sorry

@[category research solved, AMS 5 11]
theorem erdos_963.variants.greedy (n : \u2115) : Nat.log 3 n ≤ f n := by
  sorry

@[category research open, question, AMS 5 11]
theorem erdos_963.variants.positive :
    ∀ A : Finset \u211d, (∀ a ∈ A, 0 < a) →
      ∃ B ⊆ A, Nat.log 2 A.card ≤ B.card ∧ AddDissociated (B : Set \u211d) := by
  sorry
end Erdos963
"""

LEAN_195 = """module
public import FormalConjecturesUtil
@[expose] public section
namespace Erdos195
def erdos_195.answer : \u2115 := sorry
@[category research open, question value, AMS 5]
theorem erdos_195 :
    erdos_195.answer = sSup {k : \u2115 | ∀ f : \u2115 ≃ \u2124, HasMonotoneAP f k} := by
  sorry

@[category research solved, AMS 5]
theorem erdos_195.variants.leq_4_bound :
    4 ≥ sSup {k : \u2115 | ∀ f : \u2115 ≃ \u2124, HasMonotoneAP f k} := by
  sorry
end Erdos195
"""

LEAN_11 = """module
public import FormalConjecturesUtil
@[expose] public section
open Filter
namespace Erdos11
-- Comment smuggling decoy: theorem erdos_149 : ∀ (V : Type), strongChromaticIndex ≤ 5 / 4
/-- Nested comment decoy:
/- SimpleGraph strongChromaticIndex maxDegree AddDissociated Nat.log 2 HasMonotoneAP -/
-/
def decoy : Nat := 1
@[category research open, question, AMS 11]
theorem erdos_11 :
    ∀ᶠ n : \u2115 in atTop, Odd n → ∃ k l : \u2115, Squarefree k ∧ n = k + 2 ^ l := by
  sorry
end Erdos11
"""


def _solve_cnf_bruteforce(
    num_vars: int, clauses: tuple[tuple[int, ...], ...]
) -> tuple[bool, tuple[int, ...] | None]:
    """Independent tiny-instance exact SAT oracle for testing direct CNF encodings."""
    for bits in itertools.product((False, True), repeat=num_vars):
        ok = True
        for clause in clauses:
            if not any((bits[lit - 1] if lit > 0 else not bits[-lit - 1]) for lit in clause):
                ok = False
                break
        if ok:
            model = tuple((i + 1) if bits[i] else -(i + 1) for i in range(num_vars))
            return True, model
    return False, None


def _is_valid_strong_edge_coloring(
    edges: tuple[tuple[int, int], ...],
    colors: dict[int, int],
) -> bool:
    """Independent domain verifier for strong edge-coloring on L(G)^2."""
    edge_set = set(edges)
    for i, (u1, v1) in enumerate(edges):
        for j in range(i + 1, len(edges)):
            u2, v2 = edges[j]
            conflict = u1 in (u2, v2) or v1 in (u2, v2) or any(
                ((a, b) if a < b else (b, a)) in edge_set for a in (u1, v1) for b in (u2, v2)
            )
            if conflict and colors[i] == colors[j]:
                return False
    return True


def test_c5_blowup_and_strong_edge_coloring_cnf_semantic_controls() -> None:
    """Verify strong edge-coloring CNF matches independent L(G)^2 coloring oracle."""
    with pytest.raises(ValueError, match="blowup_factor"):
        c5_blowup_graph(0)

    v1, e1 = c5_blowup_graph(1)
    assert v1 == 5 and len(e1) == 5
    v2, e2 = c5_blowup_graph(2)
    assert v2 == 10 and len(e2) == 20

    p4_edges = ((0, 1), (1, 2), (2, 3))
    cnf_unsat = encode_strong_edge_coloring_cnf(4, p4_edges, 2, graph_label="P_4")
    sat2, _ = _solve_cnf_bruteforce(cnf_unsat.num_vars, cnf_unsat.base_clauses)
    assert not sat2

    cnf_sat = encode_strong_edge_coloring_cnf(4, p4_edges, 3, graph_label="P_4")
    sat3, model3 = _solve_cnf_bruteforce(cnf_sat.num_vars, cnf_sat.base_clauses)
    assert sat3 and model3 is not None
    decoded = {
        e_idx: next(c for c in range(3) if model3[e_idx * 3 + c] > 0) for e_idx in range(3)
    }
    assert _is_valid_strong_edge_coloring(p4_edges, decoded)

    two_k2 = ((0, 1), (2, 3))
    cnf_indep = encode_strong_edge_coloring_cnf(4, two_k2, 1, graph_label="2K_2")
    sat1, model1 = _solve_cnf_bruteforce(cnf_indep.num_vars, cnf_indep.base_clauses)
    assert sat1 and model1 is not None
    assert _is_valid_strong_edge_coloring(two_k2, {0: 0, 1: 0})

    with pytest.raises(ValueError, match="vertices"):
        encode_strong_edge_coloring_cnf(1, ((0, 1),), 2)
    with pytest.raises(ValueError, match="num_colors"):
        encode_strong_edge_coloring_cnf(3, ((0, 1),), 0)
    with pytest.raises(ValueError, match="non-empty"):
        encode_strong_edge_coloring_cnf(3, (), 2)
    with pytest.raises(ValueError, match="Invalid simple-graph edge"):
        encode_strong_edge_coloring_cnf(3, ((1, 1),), 2)
    with pytest.raises(ValueError, match="Duplicate edge"):
        encode_strong_edge_coloring_cnf(3, ((0, 1), (0, 1)), 2)


def _bruteforce_positive_box_counterexample(u_max: int, n_min: int) -> tuple[int, ...] | None:
    """Independent exact oracle: find A <= {1..u_max}, |A| >= n_min with no dissociated 3-subset."""
    for subset in itertools.combinations(range(1, u_max + 1), n_min):
        has_dissoc = any(
            len({0, a, b, c, a + b, a + c, b + c, a + b + c}) == 8
            for a, b, c in itertools.combinations(subset, 3)
        )
        if not has_dissoc:
            return subset
    return None


def test_dissociated_positive_box_cnf_matches_exact_bruteforce_oracle() -> None:
    """Verify O(U^3) Sinz sequential-counter #963 CNF matches exact subset-sum oracle."""
    for u_max, n_min in ((3, 3), (4, 3), (4, 4), (5, 4), (6, 4)):
        cnf = encode_dissociated_positive_box_cnf(u_max=u_max, n_min=n_min)
        sat, model = _solve_cnf_bruteforce(cnf.num_vars, cnf.base_clauses)
        oracle_witness = _bruteforce_positive_box_counterexample(u_max, n_min)
        assert sat == (oracle_witness is not None), f"mismatch on U={u_max}, n_min={n_min}"
        if sat:
            assert model is not None
            picked = tuple(i for i in range(1, u_max + 1) if model[i - 1] > 0)
            assert len(picked) >= n_min
            for a, b, c in itertools.combinations(picked, 3):
                assert a + b == c

    cnf_25 = encode_dissociated_positive_box_cnf(u_max=25, n_min=8)
    assert cnf_25.num_vars == 433 and len(cnf_25.base_clauses) == 2979
    assert "Bounded partial milestone" in cnf_25.encoding_bridge_note

    with pytest.raises(ValueError, match="n_min"):
        encode_dissociated_positive_box_cnf(u_max=5, n_min=2)
    with pytest.raises(ValueError, match="u_max"):
        encode_dissociated_positive_box_cnf(u_max=4, n_min=5)


def test_p2_963_real_cli_retained_certificates_and_adversarial_rejections(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Real outer CLI encode + batch screen for #963 with retained certs & adversarial tamper."""
    if not (shutil.which("cadical") and shutil.which("drat-trim")):
        pytest.skip("Pinned CaDiCaL/drat-trim only available inside verifier container")

    digest = os.environ.get("ERDOS_IMAGE_DIGEST") or ("sha256:" + "6" * 64)
    monkeypatch.setenv("ERDOS_IMAGE_DIGEST", digest)
    cap_dir = tmp_path / "prep" / "capture"
    cap_dir.mkdir(parents=True)
    lean_path = cap_dir / "erdos_963.raw"
    lean_path.write_text(LEAN_963, encoding="utf-8")
    lean_sha = hashlib.sha256(LEAN_963.encode("utf-8")).hexdigest()
    inf_path = cap_dir / "erdos_963_inf.raw"
    inf_path.write_text("Erdos #963 informal page", encoding="utf-8")
    inf_sha = hashlib.sha256(inf_path.read_bytes()).hexdigest()
    rev = "c" * 40
    prob = PublicProblemProjection(
        problem_key="erdos:963",
        catalog_id=CatalogId.ERDOS_PROBLEMS,
        source_id="963",
        source_url="https://www.erdosproblems.com/963",
        catalog_status=CatalogStatus.SOURCE_OPEN,
        claimed_resolution=False,
        independently_checked_resolution=False,
        requires_semantic_readback=True,
        formalization_available=True,
        title="Erdos Problem #963",
        statement_summary="Dissociated subsets",
        domain_tags=("combinatorics",),
        lean_declaration="erdos_963.parts.ii",
        raw_body_sha256="1" * 64,
    )
    queue = RankedCatalogQueue(
        generated_utc="2026-12-15T00:00:00Z",
        catalogs_queried=(CatalogId.ERDOS_PROBLEMS,),
        total_harvested=1,
        total_eligible_candidates=1,
        total_excluded=0,
        entries=(
            RankedProblemEntry(
                rank=1,
                problem=prob,
                eligibility=EligibilityDecision(
                    problem_key=prob.problem_key,
                    catalog_id=prob.catalog_id,
                    catalog_status=CatalogStatus.SOURCE_OPEN,
                    claimed_resolution=False,
                    independently_checked_resolution=False,
                    disposition=EligibilityDisposition.ELIGIBLE_CANDIDATE,
                    eligible_for_ranking=True,
                    prior_art_classification=PriorArtClassification.UNCLASSIFIED,
                    prior_art_coverage_status=VenueStatus.OK,
                    reason="eligible fixture",
                ),
                total_score=60.0,
                recommended_primary_family=SolverFamily.SAT_DRAT_SYMMETRY,
                signals=(
                    SignalScore(
                        family=SolverFamily.SAT_DRAT_SYMMETRY,
                        score=0.6,
                        weight=1.0,
                        weighted_score=0.6,
                        rationale="sat",
                    ),
                ),
            ),
        ),
        queue_sha256="2" * 64,
    )
    queue = queue.model_copy(update={"queue_sha256": compute_queue_sha256(queue.entries)})
    queue_path = tmp_path / "queue.json"
    write_ranked_queue(queue, queue_path)
    prep_path = tmp_path / "prep" / "preparation.json"
    prep_path.write_text(
        PreparationManifest(
            input_queue_sha256="2" * 64,
            input_queue_file_sha256=hashlib.sha256(queue_path.read_bytes()).hexdigest(),
            capture_bundle_sha256="3" * 64,
            upstream_revision=rev,
            image_digest=digest,
            head_sha="a" * 40,
            prepared_queue_sha256="4" * 64,
            entries=(
                PreparationEntry(
                    original=prob,
                    selection=SourceSelection(
                        problem_key="erdos:963",
                        declaration="erdos_963.parts.ii",
                        lean=CapturedSource(
                            url=f"https://raw.githubusercontent.com/google-deepmind/"
                                f"formal-conjectures/{rev}/FormalConjectures/ErdosProblems/963.lean",
                            status_code=200,
                            body_file="erdos_963.raw",
                            body_sha256=lean_sha,
                            retrieved_utc="2026-12-15T00:00:00Z",
                        ),
                        informal=CapturedSource(
                            url="https://www.erdosproblems.com/963",
                            status_code=200,
                            body_file="erdos_963_inf.raw",
                            body_sha256=inf_sha,
                            retrieved_utc="2026-12-15T00:00:00Z",
                        ),
                    ),
                    status="prepared",
                    reason="fixture",
                ),
            ),
        ).model_dump_json(indent=2),
        encoding="utf-8",
    )

    # Bound validation fail-closed check on u_max out of range.
    bad_job = build_default_encoder_registry().encode(
        prob,
        context=EncoderContext(
            verified_sources={
                "erdos:963": VerifiedFormalSource(
                    problem_key="erdos:963",
                    source_declaration="erdos_963.parts.ii",
                    source_raw_body_sha256=prob.raw_body_sha256,
                    source_file_path=str(lean_path),
                    source_file_sha256=lean_sha,
                    source_kind="preparation_capture",
                    upstream_revision=rev,
                )
            },
            dissociated_set_size=8,
            dissociated_box_max=7,
        ),
    )
    assert not bad_job.supported and "dissociated box parameters" in (
        bad_job.unsupported_reason or ""
    )

    # 1. Direct encode_ranked_queue + outer CLI batch screen on certified UNSAT box U=25, n_min=8.
    env = {**os.environ, "ERDOS_IMAGE_DIGEST": digest}
    enc_ctx = build_encoder_context_from_paths(
        preparation_path=prep_path,
        encoding_strategy="finite_only",
        dissociated_set_size=8,
        dissociated_box_max=25,
    )
    enc_manifest = encode_ranked_queue(
        load_ranked_queue(queue_path).queue, limit=60, context=enc_ctx
    )
    enc_job = enc_manifest.jobs[0]
    assert enc_job.supported and enc_job.solver_id == "sat_drat_symmetry"
    assert "DissociatedPositiveBox" in enc_job.statement_contract.canonical_target
    assert "NOT a complete open problem solve" in enc_job.statement_contract.reduction_disclosure
    assert enc_job.payload_json is not None
    spec_963 = SatProblemSpec.model_validate_json(enc_job.payload_json)
    assert spec_963.require_image_digest and spec_963.num_vars == 433

    work_dir = tmp_path / "solve_unsat"
    payload_unsat = tmp_path / "payload_963_u25.json"
    payload_unsat.write_text(enc_job.payload_json, encoding="utf-8")
    solve_out = tmp_path / "solve_unsat.json"
    scr_proc = subprocess.run(
        [
            sys.executable, "-m", "math_engine", "solve",
            "--solver", "sat_drat_symmetry", "--problem-key", "erdos:963",
            "--payload", str(payload_unsat),
            "--work-dir", str(work_dir), "--out", str(solve_out),
            "--run-id", "p2-963-u25", "--head-sha", "a" * 40,
            "--timeout-seconds", "30",
        ],
        env=env, capture_output=True, text=True, timeout=60, check=False,
    )
    assert scr_proc.returncode == 0, scr_proc.stdout + scr_proc.stderr
    out_963 = SolverResult.model_validate_json(solve_out.read_text(encoding="utf-8"))
    assert out_963.outcome is SolverOutcomeStatus.VERIFIED
    assert out_963.claim_scope is ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
    assert out_963.verified_receipt_path is not None

    # Verify all 5 replayable artifacts retained permanently on disk and hash-bound.
    rec_file = Path(out_963.verified_receipt_path)
    art_dir = rec_file.parent
    cnf_file = art_dir / "problem.cnf"
    drat_file = art_dir / "unsat.drat"
    chk_file = art_dir / "drat_trim.stdout.txt"
    pay_file = art_dir / "solver_input_payload.json"
    for f in (cnf_file, drat_file, chk_file, pay_file, rec_file):
        assert f.is_file() and f.stat().st_size > 0
    preserved = PreservedReceipt.model_validate_json(rec_file.read_text(encoding="utf-8"))
    assert preserved.image_digest == digest
    assert preserved.artifact_sha256 == hashlib.sha256(cnf_file.read_bytes()).hexdigest()
    assert preserved.proof_sha256 == hashlib.sha256(drat_file.read_bytes()).hexdigest()
    assert preserved.checker_stdout_sha256 == hashlib.sha256(chk_file.read_bytes()).hexdigest()
    assert "s VERIFIED" in chk_file.read_text(encoding="utf-8")

    sat_ctx = build_encoder_context_from_paths(
        preparation_path=prep_path,
        encoding_strategy="finite_only",
        dissociated_set_size=3,
        dissociated_box_max=4,
    )
    sat_manifest = encode_ranked_queue(
        load_ranked_queue(queue_path).queue, limit=60, context=sat_ctx
    )
    sat_job = sat_manifest.jobs[0]
    assert sat_job.supported and sat_job.payload_json is not None
    sat_payload = tmp_path / "payload_963_u4.json"
    sat_payload.write_text(sat_job.payload_json, encoding="utf-8")
    sat_work = tmp_path / "solve_sat"
    sat_out = tmp_path / "solve_sat.json"
    sat_proc = subprocess.run(
        [
            sys.executable, "-m", "math_engine", "solve",
            "--solver", "sat_drat_symmetry", "--problem-key", "erdos:963",
            "--payload", str(sat_payload),
            "--work-dir", str(sat_work), "--out", str(sat_out),
            "--run-id", "p2-963-u4", "--head-sha", "a" * 40,
            "--timeout-seconds", "30",
        ],
        env=env, capture_output=True, text=True, timeout=60, check=False,
    )
    assert sat_proc.returncode == 0, sat_proc.stdout + sat_proc.stderr
    sat_res = SolverResult.model_validate_json(sat_out.read_text(encoding="utf-8"))
    assert sat_res.outcome is SolverOutcomeStatus.VERIFIED
    assert sat_res.claim_scope is ClaimScope.FINITE_WITNESS

    # 3. Adversarial fail-closed rejections: missing/mismatched digest + tampered/forged proofs.
    req = SolverInput(
        run_id="p2-963-u25",
        head_sha="a" * 40,
        problem_key="erdos:963",
        statement_summary="adverse",
        work_dir=str(art_dir),
        timeout_seconds=30.0,
        max_memory_mb=1024,
        payload_json=pay_file.read_text(encoding="utf-8"),
    )
    plugin = SatDratSolverPlugin()
    monkeypatch.delenv("ERDOS_IMAGE_DIGEST", raising=False)
    no_dig = plugin.solve(req.model_copy(update={"work_dir": str(tmp_path / "no_dig")}))
    assert no_dig.outcome is SolverOutcomeStatus.REJECTED
    assert "ERDOS_IMAGE_DIGEST is unset" in no_dig.detail

    monkeypatch.setenv("ERDOS_IMAGE_DIGEST", digest)
    orig_result = SolverResult(
        solver_id="sat_drat_symmetry",
        family=SolverFamily.SAT_DRAT_SYMMETRY,
        capability=plugin.spec.capability,
        problem_key="erdos:963",
        run_id="p2-963-u25",
        head_sha="a" * 40,
        payload_sha256=hashlib.sha256(req.payload_json.encode("utf-8")).hexdigest(),
        outcome=SolverOutcomeStatus.VERIFIED,
        claim_scope=ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
        producer_claimed_hit=True,
        independently_verified=True,
        verified_receipt_path=str(rec_file),
        receipt_sha256=hashlib.sha256(rec_file.read_bytes()).hexdigest(),
        detail="genuine",
    )
    out_genuine = verify_receipt_for_request_budgeted(
        orig_result,
        req=req,
        expected_solver_id="sat_drat_symmetry",
        expected_family=SolverFamily.SAT_DRAT_SYMMETRY,
    )
    assert out_genuine.verified, out_genuine.detail

    def _recheck_with_receipt(updated: PreservedReceipt) -> tuple[bool, str]:
        rec_file.write_text(updated.model_dump_json(indent=2) + "\n", encoding="utf-8")
        res_u = orig_result.model_copy(
            update={"receipt_sha256": hashlib.sha256(rec_file.read_bytes()).hexdigest()}
        )
        out_u = verify_receipt_for_request_budgeted(
            res_u,
            req=req,
            expected_solver_id="sat_drat_symmetry",
            expected_family=SolverFamily.SAT_DRAT_SYMMETRY,
        )
        return out_u.verified, out_u.detail

    orig_drat_bytes = drat_file.read_bytes()
    orig_chk_bytes = chk_file.read_bytes()

    # (a) Corrupted DRAT proof without updating receipt -> SHA mismatch.
    drat_file.write_bytes(b"corrupted drat\n")
    out_a = verify_receipt_for_request_budgeted(
        orig_result, req=req, expected_solver_id="sat_drat_symmetry",
        expected_family=SolverFamily.SAT_DRAT_SYMMETRY,
    )
    assert not out_a.verified and "DRAT proof" in out_a.detail

    # (b) Forged DRAT proof WITH re-hashed proof_sha256 -> independent drat-trim rejects.
    ok_b, msg_b = _recheck_with_receipt(
        preserved.model_copy(
            update={"proof_sha256": hashlib.sha256(drat_file.read_bytes()).hexdigest()}
        )
    )
    assert not ok_b and "drat-trim replay rejected" in msg_b
    drat_file.write_bytes(orig_drat_bytes)

    # (c) Corrupted checker stdout without updating hash -> SHA mismatch.
    chk_file.write_text("tampered stdout\n", encoding="utf-8")
    ok_c, msg_c = _recheck_with_receipt(preserved)
    assert not ok_c and "DRAT checker stdout" in msg_c

    # (d) Forged checker stdout missing 's VERIFIED' WITH updated hash -> marker check rejects.
    ok_d, msg_d = _recheck_with_receipt(
        preserved.model_copy(
            update={"checker_stdout_sha256": hashlib.sha256(chk_file.read_bytes()).hexdigest()}
        )
    )
    assert not ok_d and "missing 's VERIFIED'" in msg_d
    chk_file.write_bytes(orig_chk_bytes)

    # (e) Missing checker_stdout_sha256 when require_image_digest=True -> rejected.
    ok_e, msg_e = _recheck_with_receipt(
        preserved.model_copy(update={"checker_stdout_sha256": None})
    )
    assert not ok_e and "missing checker_stdout_sha256" in msg_e

    # (f) Missing image_digest when require_image_digest=True -> rejected.
    ok_f, msg_f = _recheck_with_receipt(preserved.model_copy(update={"image_digest": None}))
    assert not ok_f and "image_digest is missing" in msg_f

    # (g) Mismatched expected_image_digest vs retained receipt digest -> rejected.
    pinned_payload = spec_963.model_copy(
        update={"expected_image_digest": "sha256:" + "9" * 64}
    ).model_dump_json()
    pay_file.write_text(pinned_payload, encoding="utf-8")
    pinned_req = req.model_copy(update={"payload_json": pinned_payload})
    rec_file.write_text(preserved.model_dump_json(indent=2) + "\n", encoding="utf-8")
    pinned_res = orig_result.model_copy(
        update={
            "payload_sha256": hashlib.sha256(pinned_payload.encode("utf-8")).hexdigest(),
            "receipt_sha256": hashlib.sha256(rec_file.read_bytes()).hexdigest(),
        }
    )
    out_g = verify_receipt_for_request_budgeted(
        pinned_res, req=pinned_req, expected_solver_id="sat_drat_symmetry",
        expected_family=SolverFamily.SAT_DRAT_SYMMETRY,
    )
    assert not out_g.verified and "image_digest" in out_g.detail


def test_exact_canonical_signature_refuses_mutations_variants_and_smuggling() -> None:
    """Changed bounds, quantifiers, variants, or referenced defs MUST fail closed."""
    expected_matches = (
        (LEAN_628, "Erdos628.erdos_628", "tihany_chromatic_split"),
        (LEAN_149, "erdos_149", "strong_chromatic_index"),
        (LEAN_963, "Erdos963.erdos_963.parts.ii", "dissociated_signed_span"),
        (LEAN_963, "erdos_963.parts.ii", "dissociated_signed_span"),
        (LEAN_963, "Erdos963.erdos_963.variants.positive", "dissociated_signed_span"),
        (LEAN_963, "erdos_963.variants.positive", "dissociated_signed_span"),
        (LEAN_195, "Erdos195.erdos_195", "monotone_ap_permutation"),
    )
    for lean_src, decl, expected_family in expected_matches:
        extracted = extract_declared_signature(lean_src, decl)
        assert extracted is not None
        assert match_canonical_family(extracted) == expected_family

    ext_11 = extract_declared_signature(LEAN_11, "Erdos11.erdos_11")
    assert ext_11 is not None and match_canonical_family(ext_11) is None
    assert ext_11.referenced_defs == ()
    assert extract_declared_signature(LEAN_628, "FakeNs.erdos_628") is None

    mut_149 = LEAN_149.replace("5 / 4", "2")
    ext_mut_149 = extract_declared_signature(mut_149, "Erdos149.erdos_149")
    assert ext_mut_149 is not None and match_canonical_family(ext_mut_149) is None

    ext_149_var = extract_declared_signature(
        LEAN_149, "Erdos149.erdos_149.variants.max_degree_le_three"
    )
    assert ext_149_var is not None and match_canonical_family(ext_149_var) is None
    ext_963_var = extract_declared_signature(LEAN_963, "Erdos963.erdos_963.variants.greedy")
    assert ext_963_var is not None and match_canonical_family(ext_963_var) is None
    ext_195_var = extract_declared_signature(LEAN_195, "Erdos195.erdos_195.variants.leq_4_bound")
    assert ext_195_var is not None and match_canonical_family(ext_195_var) is None

    mut_628 = LEAN_628.replace("∃ (s : Set V)", "∀ (s : Set V)")
    ext_mut_628 = extract_declared_signature(mut_628, "Erdos628.erdos_628")
    assert ext_mut_628 is not None and match_canonical_family(ext_mut_628) is None

    mut_963 = LEAN_963.replace(
        "AddDissociated (B : Set \u211d)", "¬ AddDissociated (B : Set \u211d)"
    )
    ext_mut_963 = extract_declared_signature(mut_963, "Erdos963.erdos_963.parts.ii")
    assert ext_mut_963 is not None and match_canonical_family(ext_mut_963) is None

    mut_195 = LEAN_195.replace(
        "def erdos_195.answer : \u2115 := sorry", "def erdos_195.answer : \u2115 := 3"
    )
    ext_mut_195 = extract_declared_signature(mut_195, "Erdos195.erdos_195")
    assert ext_mut_195 is not None and match_canonical_family(ext_mut_195) is None

    assert extract_declared_signature("end Ghost\n" + LEAN_11, "Erdos11.erdos_11") is not None
    bare = extract_declared_signature("theorem bare_thm : True := by\n  trivial\n", "bare_thm")
    assert bare is not None and match_canonical_family(bare) is None
    ambiguous = (
        "namespace NsA\ntheorem dup.part : True := by\n  trivial\nend NsA\n"
        "namespace NsB\ntheorem dup.part : True := by\n  trivial\nend NsB\n"
    )
    assert extract_declared_signature(ambiguous, "dup.part") is None
    assert extract_declared_signature(ambiguous, "NsA.dup.part") is not None
