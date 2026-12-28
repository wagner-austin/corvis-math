"""Catalog->prepare->encode fixtures, registry loaders and fail-closed tamper refusals.

Holds the concrete candidate fixtures (#628, #149, #963, #195, #11) that
`tests/test_batch_screen_pipeline.py` drives through the canonical CLI, plus registry
loaders, tamper/forged refusals and strategy precedence.
"""

from __future__ import annotations

import hashlib
from pathlib import Path

import pytest

from erdos_verifier.lock import compute_sha256, create_statement_lock
from math_engine.adapters.venue_registry import PriorArtClassification, VenueStatus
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
from math_engine.catalog.pipeline import write_ranked_queue
from math_engine.encoders import (
    EncoderContext,
    LeanLockBinding,
    ReductionScope,
    SourceEquivalenceReceipt,
    build_default_encoder_registry,
    build_encoder_context_from_paths,
    load_verified_sources_from_locks,
    load_verified_sources_from_preparation,
    write_lean_lock_bindings,
)
from math_engine.encoders.source_prepare_models import (
    FC_RAW,
    CapturedSource,
    PreparationEntry,
    PreparationManifest,
    SourceSelection,
)

_LEAN_628 = """module
public import FormalConjecturesUtil
@[expose] public section
namespace Erdos628
open SimpleGraph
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

_LEAN_149 = """module
public import FormalConjecturesUtil
@[expose] public section
open Finset SimpleGraph
namespace Erdos149
@[category research open, AMS 5, question]
theorem erdos_149 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (G.strongChromaticIndex : \u211d) ≤ 5 / 4 * (G.maxDegree : \u211d) ^ 2 := by
  sorry
end Erdos149
"""

_LEAN_963 = """module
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
end Erdos963
"""

_LEAN_195 = """module
public import FormalConjecturesUtil
@[expose] public section
namespace Erdos195
def erdos_195.answer : \u2115 := sorry
@[category research open, question value, AMS 5]
theorem erdos_195 :
    erdos_195.answer = sSup {k : \u2115 | ∀ f : \u2115 ≃ \u2124, HasMonotoneAP f k} := by
  sorry
end Erdos195
"""

_LEAN_11 = """module
public import FormalConjecturesUtil
@[expose] public section
open Filter
namespace Erdos11
@[category research open, question, AMS 11]
theorem erdos_11 :
    ∀ᶠ n : \u2115 in atTop, Odd n → ∃ k l : \u2115, Squarefree k ∧ n = k + 2 ^ l := by
  sorry
end Erdos11
"""

_REV = "c89247af0123456789abcdef0123456789abcdef"
_HEAD_SHA = "a" * 40
_IMG_DIGEST = "sha256:" + ("1" * 64)


def _sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _make_problem(
    *,
    key: str,
    num: int,
    summary: str,
    raw_sha: str,
    catalog: CatalogId = CatalogId.ERDOS_PROBLEMS,
    declaration: str | None = None,
) -> PublicProblemProjection:
    return PublicProblemProjection(
        problem_key=key,
        catalog_id=catalog,
        source_id=str(num),
        source_url=f"https://www.erdosproblems.com/{num}",
        catalog_status=CatalogStatus.SOURCE_OPEN,
        claimed_resolution=False,
        independently_checked_resolution=False,
        requires_semantic_readback=True,
        formalization_available=(declaration is not None),
        title=f"Erdos #{num}",
        statement_summary=summary,
        domain_tags=("combinatorics",),
        lean_declaration=declaration,
        raw_body_sha256=raw_sha,
    )


def _write_preparation_fixture(
    base_dir: Path,
    specs: tuple[tuple[int, str, str, int, bool], ...],
) -> tuple[Path, Path, RankedCatalogQueue]:
    """Build a canonical `preparation.json`, `capture/*.raw`, and `queue.json`."""
    capture_dir = base_dir / "capture"
    capture_dir.mkdir(parents=True, exist_ok=True)
    entries: list[PreparationEntry] = []
    ranked_entries: list[RankedProblemEntry] = []

    for rank, (num, decl, lean_text, status_code, include_formal) in enumerate(specs, start=1):
        lean_bytes = lean_text.encode()
        lean_sha = _sha_bytes(lean_bytes)
        lean_file = f"erdos_{num}.raw"
        (capture_dir / lean_file).write_bytes(lean_bytes)

        inf_bytes = f"Informal page for Erdos #{num}\n".encode()
        inf_sha = _sha_bytes(inf_bytes)
        inf_file = f"erdos_{num}_informal.raw"
        (capture_dir / inf_file).write_bytes(inf_bytes)

        orig = _make_problem(
            key=f"erdos:{num}",
            num=num,
            summary=f"Erdos #{num} catalog entry",
            raw_sha=inf_sha,
        )
        formal = (
            _make_problem(
                key=f"fc:{decl}",
                num=num,
                summary=f"Formal Conjectures {decl}",
                raw_sha=lean_sha,
                catalog=CatalogId.FORMAL_CONJECTURES,
                declaration=decl,
            )
            if include_formal
            else None
        )
        sel = SourceSelection(
            problem_key=f"erdos:{num}",
            declaration=decl,
            lean=CapturedSource(
                url=f"{FC_RAW}/{_REV}/FormalConjectures/ErdosProblems/{num}.lean",
                status_code=status_code,
                body_file=lean_file,
                body_sha256=lean_sha,
                retrieved_utc="2026-12-15T05:00:00Z",
            ),
            informal=CapturedSource(
                url=f"https://www.erdosproblems.com/{num}",
                status_code=200,
                body_file=inf_file,
                body_sha256=inf_sha,
                retrieved_utc="2026-12-15T05:00:00Z",
            ),
        )
        entries.append(
            PreparationEntry(
                original=orig,
                selection=sel,
                formal=formal,
                status="prepared" if include_formal else "unsupported",
                reason="fixture prepared" if include_formal else "fixture capture only",
            )
        )
        chosen_proj = formal if formal is not None else orig
        ranked_entries.append(
            RankedProblemEntry(
                rank=rank,
                problem=chosen_proj,
                eligibility=EligibilityDecision(
                    problem_key=chosen_proj.problem_key,
                    catalog_id=chosen_proj.catalog_id,
                    catalog_status=CatalogStatus.SOURCE_OPEN,
                    claimed_resolution=False,
                    independently_checked_resolution=False,
                    disposition=EligibilityDisposition.ELIGIBLE_CANDIDATE,
                    eligible_for_ranking=True,
                    prior_art_classification=PriorArtClassification.UNCLASSIFIED,
                    prior_art_coverage_status=VenueStatus.OK,
                    reason="fixture eligible",
                ),
                total_score=100.0 - rank,
                recommended_primary_family=SolverFamily.SAT_DRAT_SYMMETRY,
                fallback_families=(SolverFamily.FINITE_COUNTEREXAMPLE,),
                route_template_id=f"route_{num}",
                signals=(
                    SignalScore(
                        family=SolverFamily.SAT_DRAT_SYMMETRY,
                        score=0.8,
                        weight=1.0,
                        weighted_score=0.8,
                        rationale="fixture signal",
                    ),
                ),
            )
        )

    queue = RankedCatalogQueue(
        generated_utc="2026-12-15T05:00:00Z",
        catalogs_queried=(CatalogId.ERDOS_PROBLEMS, CatalogId.FORMAL_CONJECTURES),
        total_harvested=len(ranked_entries),
        total_eligible_candidates=len(ranked_entries),
        total_excluded=0,
        entries=tuple(ranked_entries),
        queue_sha256=compute_queue_sha256(tuple(ranked_entries)),
    )
    queue_path = base_dir / "queue.json"
    write_ranked_queue(queue, queue_path)
    q_file_sha = _sha_bytes(queue_path.read_bytes())

    prep = PreparationManifest(
        input_queue_sha256=queue.queue_sha256,
        input_queue_file_sha256=q_file_sha,
        capture_bundle_sha256="c" * 64,
        upstream_revision=_REV,
        image_digest=_IMG_DIGEST,
        head_sha=_HEAD_SHA,
        prepared_queue_sha256=queue.queue_sha256,
        entries=tuple(entries),
    )
    prep_path = base_dir / "preparation.json"
    prep_path.write_text(prep.model_dump_json(indent=2) + "\n", encoding="utf-8")
    return prep_path, queue_path, queue


def _write_lock(
    stmt_root: Path,
    mod: str,
    prop: str,
    num: int,
    text: str,
    *,
    problem_key: str,
    declaration: str,
    manual_readback: bool = False,
) -> tuple[Path, Path]:
    lock_dir = stmt_root / mod
    lock_dir.mkdir(parents=True, exist_ok=True)
    stmt_file = lock_dir / "Statement.lean"
    stmt_file.write_text("def canonicalProp : Prop := True\n", encoding="utf-8")
    lock_path = lock_dir / "lock.json"
    lock = create_statement_lock(
        root_dir=lock_dir,
        problem_id=problem_key,
        variant=declaration,
        canonical_module="Statement",
        canonical_prop="canonicalProp",
        lean_toolchain="leanprover/lean4:v4.33.1",
        lake_manifest_sha256="a" * 64,
        relative_paths=("Statement.lean",),
        primary_source_url=f"https://www.erdosproblems.com/{num}",
        primary_source_locator=prop,
    )
    lock_path.write_text(lock.model_dump_json(indent=2) + "\n", encoding="utf-8")
    raw_sha = _sha_bytes(text.encode())
    rec_path = lock_dir / "source_equivalence_receipt.json"
    if manual_readback:
        rec = SourceEquivalenceReceipt(
            evidence_kind="manual_semantic_readback",
            problem_key=problem_key,
            source_declaration=declaration,
            source_url=f"https://www.erdosproblems.com/{num}",
            source_raw_body_sha256=raw_sha,
            encoder_id="formal_conjectures_encoder",
            encoder_version="1.0.0",
            upstream_env_dir="/opt/erdos-lean",
            upstream_env_revision="rev1",
            upstream_env_closure_sha256="b" * 64,
            statement_lock_sha256=compute_sha256(lock_path),
            statement_file_sha256=compute_sha256(stmt_file),
            lock_closure_sha256="c" * 64,
            readback_reviewer="independent-reviewer",
            readback_audit_path="audit/readback.json",
            readback_audit_sha256="d" * 64,
            lean_toolchain="leanprover/lean4:v4.33.1",
            prep_budget_seconds=10.0,
            prep_wall_ms=1.0,
        )
    else:
        up_file = lock_dir / "UpstreamSource.lean"
        up_file.write_text(text, encoding="utf-8")
        eq_file = lock_dir / "OrigEquivCheck.lean"
        eq_file.write_text("-- equiv\n", encoding="utf-8")
        rec = SourceEquivalenceReceipt(
            evidence_kind="kernel_upstream_env_rfl",
            problem_key=problem_key,
            source_declaration=declaration,
            source_url=f"https://www.erdosproblems.com/{num}",
            source_raw_body_sha256=raw_sha,
            encoder_id="formal_conjectures_encoder",
            encoder_version="1.0.0",
            upstream_env_dir="/opt/erdos-lean",
            upstream_env_revision="rev1",
            upstream_env_closure_sha256="b" * 64,
            statement_lock_sha256=compute_sha256(lock_path),
            statement_file_sha256=compute_sha256(stmt_file),
            lock_closure_sha256="c" * 64,
            upstream_source_path=up_file.name,
            equiv_check_lean_path=eq_file.name,
            equiv_check_lean_sha256=compute_sha256(eq_file),
            lean_toolchain="leanprover/lean4:v4.33.1",
            prep_budget_seconds=10.0,
            prep_wall_ms=1.0,
        )
    rec_path.write_text(rec.model_dump_json(indent=2) + "\n", encoding="utf-8")
    return lock_path, rec_path


def test_registry_loaders_tamper_refusals_and_strategy_precedence(tmp_path: Path) -> None:
    """Exercise preparation/lock loaders, all 3 strategies, and every tamper refusal."""
    prep_path, _queue_path, _queue = _write_preparation_fixture(
        tmp_path,
        (
            (628, "Erdos628.erdos_628", _LEAN_628, 200, False),
            (149, "Erdos149.erdos_149", _LEAN_149, 200, True),
            (963, "Erdos963.erdos_963.parts.ii", _LEAN_963, 200, False),
            (195, "Erdos195.erdos_195", _LEAN_195, 200, False),
            (11, "Erdos11.erdos_11", _LEAN_11, 200, True),
            (187, "Erdos187.erdos_187", "not found", 404, False),
        ),
    )
    loaded = load_verified_sources_from_preparation(prep_path)
    assert "erdos:628" in loaded
    assert "erdos:149" in loaded and "fc:Erdos149.erdos_149" in loaded
    assert "erdos:963" in loaded and "erdos:195" in loaded
    assert "erdos:11" in loaded and "fc:Erdos11.erdos_11" in loaded
    assert "erdos:187" not in loaded

    stmt_root = tmp_path / "locks"
    lock_11_path, rec_11_path = _write_lock(
        stmt_root,
        "Erdos11",
        "erdos_11",
        11,
        _LEAN_11,
        problem_key="fc:Erdos11.erdos_11",
        declaration="Erdos11.erdos_11",
    )
    lock_149_path, rec_149_path = _write_lock(
        stmt_root,
        "Erdos149",
        "erdos_149",
        149,
        _LEAN_149,
        problem_key="fc:Erdos149.erdos_149",
        declaration="Erdos149.erdos_149",
    )
    lock_man_path, rec_man_path = _write_lock(
        stmt_root,
        "Erdos11Man",
        "erdos_11",
        11,
        _LEAN_11,
        problem_key="fc:Erdos11.manual",
        declaration="Erdos11.erdos_11",
        manual_readback=True,
    )

    raw_11_sha = loaded["fc:Erdos11.erdos_11"].source_raw_body_sha256
    raw_149_sha = loaded["fc:Erdos149.erdos_149"].source_raw_body_sha256
    b11 = LeanLockBinding(
        problem_key="fc:Erdos11.erdos_11",
        lock_path=str(lock_11_path),
        statement_root=str(lock_11_path.parent),
        proof_module="Erdos11.Proof",
        proof_declaration="erdos_11",
        initial_proof_source="theorem erdos_11 := by sorry",
        source_raw_body_sha256=raw_11_sha,
        lock_sha256=compute_sha256(lock_11_path),
        source_declaration="Erdos11.erdos_11",
        source_equivalence_receipt_path=str(rec_11_path),
        source_equivalence_receipt_sha256=compute_sha256(rec_11_path),
    )
    b149 = LeanLockBinding(
        problem_key="fc:Erdos149.erdos_149",
        lock_path=str(lock_149_path),
        statement_root=str(lock_149_path.parent),
        proof_module="Erdos149.Proof",
        proof_declaration="erdos_149",
        initial_proof_source="theorem erdos_149 := by sorry",
        source_raw_body_sha256=raw_149_sha,
        lock_sha256=compute_sha256(lock_149_path),
        source_declaration="Erdos149.erdos_149",
        source_equivalence_receipt_path=str(rec_149_path),
        source_equivalence_receipt_sha256=compute_sha256(rec_149_path),
    )
    b_man = LeanLockBinding(
        problem_key="fc:Erdos11.manual",
        lock_path=str(lock_man_path),
        statement_root=str(lock_man_path.parent),
        proof_module="Erdos11.Proof",
        proof_declaration="erdos_11",
        initial_proof_source="theorem erdos_11 := by sorry",
        source_raw_body_sha256=raw_11_sha,
        lock_sha256=compute_sha256(lock_man_path),
        source_declaration="Erdos11.erdos_11",
        source_equivalence_receipt_path=str(rec_man_path),
        source_equivalence_receipt_sha256=compute_sha256(rec_man_path),
    )
    locks_json = tmp_path / "lean_locks.json"
    write_lean_lock_bindings((b11, b149), locks_json)

    from_locks = load_verified_sources_from_locks(
        {"fc:Erdos11.erdos_11": b11, "fc:Erdos11.manual": b_man}
    )
    assert from_locks["fc:Erdos11.erdos_11"].source_kind == "statement_lock"
    assert from_locks["fc:Erdos11.erdos_11"].source_file_path.endswith("UpstreamSource.lean")
    assert "fc:Erdos11.manual" not in from_locks

    # Receipt metadata mismatch and upstream_source_path traversal MUST fail loud.
    bad_meta_rec = SourceEquivalenceReceipt.model_validate_json(
        rec_11_path.read_text(encoding="utf-8")
    ).model_copy(update={"source_declaration": "Wrong.decl"})
    bad_meta_path = tmp_path / "bad_meta_rec.json"
    bad_meta_path.write_text(bad_meta_rec.model_dump_json() + "\n", encoding="utf-8")
    b_bad_meta = b11.model_copy(
        update={
            "source_equivalence_receipt_path": str(bad_meta_path),
            "source_equivalence_receipt_sha256": compute_sha256(bad_meta_path),
        }
    )
    with pytest.raises(ValueError, match="metadata mismatch"):
        load_verified_sources_from_locks({"fc:Erdos11.erdos_11": b_bad_meta})

    bad_trav_rec = SourceEquivalenceReceipt.model_validate_json(
        rec_11_path.read_text(encoding="utf-8")
    ).model_copy(update={"upstream_source_path": "../escape.lean"})
    bad_trav_path = tmp_path / "bad_trav_rec.json"
    bad_trav_path.write_text(bad_trav_rec.model_dump_json() + "\n", encoding="utf-8")
    b_bad_trav = b11.model_copy(
        update={
            "source_equivalence_receipt_path": str(bad_trav_path),
            "source_equivalence_receipt_sha256": compute_sha256(bad_trav_path),
        }
    )
    with pytest.raises(ValueError, match="lock-dir filename"):
        load_verified_sources_from_locks({"fc:Erdos11.erdos_11": b_bad_trav})

    reg = build_default_encoder_registry()
    p11 = _make_problem(
        key="fc:Erdos11.erdos_11",
        num=11,
        summary="Formal #11",
        raw_sha=raw_11_sha,
        catalog=CatalogId.FORMAL_CONJECTURES,
        declaration="Erdos11.erdos_11",
    )
    p149 = _make_problem(
        key="fc:Erdos149.erdos_149",
        num=149,
        summary="Formal #149",
        raw_sha=raw_149_sha,
        catalog=CatalogId.FORMAL_CONJECTURES,
        declaration="Erdos149.erdos_149",
    )

    ctx_lf = build_encoder_context_from_paths(
        lean_locks_path=locks_json, preparation_path=prep_path, encoding_strategy="lock_first"
    )
    assert reg.encode(p149, context=ctx_lf).solver_id == "sat_drat_symmetry"
    assert not reg.encode(p11, context=ctx_lf).supported

    ctx_ff = build_encoder_context_from_paths(
        lean_locks_path=locks_json, preparation_path=prep_path, encoding_strategy="finite_first"
    )
    j149_ff = reg.encode(p149, context=ctx_ff)
    assert j149_ff.supported and j149_ff.solver_id == "sat_drat_symmetry"
    assert j149_ff.statement_contract.reduction_scope is ReductionScope.BOUNDED_OBSTRUCTION_CHECK
    assert not reg.encode(p11, context=ctx_ff).supported

    ctx_ff_nolock = build_encoder_context_from_paths(
        preparation_path=prep_path, encoding_strategy="finite_first"
    )
    j11_ff_nolock = reg.encode(p11, context=ctx_ff_nolock)
    assert not j11_ff_nolock.supported
    assert "Erdos11.erdos_11" in (j11_ff_nolock.unsupported_reason or "")

    ctx_ff_onlylock = EncoderContext(
        lean_locks={"fc:Erdos11.erdos_11": b11}, encoding_strategy="finite_first"
    )
    assert not reg.encode(p11, context=ctx_ff_onlylock).supported

    ctx_fo = build_encoder_context_from_paths(
        lean_locks_path=locks_json, preparation_path=prep_path, encoding_strategy="finite_only"
    )
    j11_fo = reg.encode(p11, context=ctx_fo)
    assert not j11_fo.supported
    assert j11_fo.statement_contract.reduction_scope is ReductionScope.UNSUPPORTED

    for num in (628, 149, 963, 195):
        meta_prob = _make_problem(
            key=f"erdos:{num}", num=num, summary=f"Erdos #{num} metadata only", raw_sha="f" * 64
        )
        for strat in ("finite_only", "finite_first"):
            res = reg.encode(meta_prob, context=EncoderContext(encoding_strategy=strat))
            assert not res.supported
            assert res.statement_contract.reduction_scope is ReductionScope.UNSUPPORTED

    ctx_root = EncoderContext(
        verified_sources=loaded, encoding_strategy="finite_only", strong_edge_colors=5
    )
    j149_root = reg.encode(p149, context=ctx_root)
    assert j149_root.supported
    assert "exact root-bound check" in j149_root.statement_contract.parameter_bounds

    # Integrity failure in finite_first MUST NOT fall back to lock.
    bad_key_src = loaded["fc:Erdos149.erdos_149"].model_copy(update={"problem_key": "erdos:other"})
    j_bad_key = reg.encode(
        p149,
        context=EncoderContext(
            lean_locks={"fc:Erdos149.erdos_149": b149},
            verified_sources={"fc:Erdos149.erdos_149": bad_key_src},
            encoding_strategy="finite_first",
        ),
    )
    assert not j_bad_key.supported
    assert "problem_key mismatch" in (j_bad_key.unsupported_reason or "")

    bad_raw_src = loaded["fc:Erdos149.erdos_149"].model_copy(
        update={"source_raw_body_sha256": "0" * 64}
    )
    j_bad_raw = reg.encode(
        p149, context=EncoderContext(verified_sources={"fc:Erdos149.erdos_149": bad_raw_src})
    )
    assert not j_bad_raw.supported and "source_raw_body_sha256 mismatch" in (
        j_bad_raw.unsupported_reason or ""
    )

    bad_decl_src = loaded["fc:Erdos149.erdos_149"].model_copy(
        update={"source_declaration": "Erdos149.wrong"}
    )
    j_bad_decl = reg.encode(
        p149, context=EncoderContext(verified_sources={"fc:Erdos149.erdos_149": bad_decl_src})
    )
    assert not j_bad_decl.supported and "source_declaration mismatch" in (
        j_bad_decl.unsupported_reason or ""
    )

    missing_src = loaded["fc:Erdos149.erdos_149"].model_copy(
        update={"source_file_path": str(tmp_path / "nope.lean")}
    )
    j_miss = reg.encode(
        p149, context=EncoderContext(verified_sources={"fc:Erdos149.erdos_149": missing_src})
    )
    assert not j_miss.supported and "missing or symlinked" in (j_miss.unsupported_reason or "")

    sym_path = tmp_path / "sym_149.lean"
    sym_path.symlink_to(Path(loaded["fc:Erdos149.erdos_149"].source_file_path))
    sym_src = loaded["fc:Erdos149.erdos_149"].model_copy(update={"source_file_path": str(sym_path)})
    j_sym = reg.encode(
        p149, context=EncoderContext(verified_sources={"fc:Erdos149.erdos_149": sym_src})
    )
    assert not j_sym.supported and "missing or symlinked" in (j_sym.unsupported_reason or "")

    bad_sha_src = loaded["fc:Erdos149.erdos_149"].model_copy(
        update={"source_file_sha256": "9" * 64}
    )
    j_bad_sha = reg.encode(
        p149, context=EncoderContext(verified_sources={"fc:Erdos149.erdos_149": bad_sha_src})
    )
    assert not j_bad_sha.supported and "SHA-256 mismatch on disk" in (
        j_bad_sha.unsupported_reason or ""
    )

    no_thm_path = tmp_path / "empty_decl.lean"
    no_thm_path.write_text("namespace Erdos149\nend Erdos149\n", encoding="utf-8")
    no_thm_src = loaded["fc:Erdos149.erdos_149"].model_copy(
        update={
            "source_file_path": str(no_thm_path),
            "source_file_sha256": _sha_bytes(no_thm_path.read_bytes()),
        }
    )
    j_no_thm = reg.encode(
        p149, context=EncoderContext(verified_sources={"fc:Erdos149.erdos_149": no_thm_src})
    )
    assert not j_no_thm.supported and "not found in verified Lean source" in (
        j_no_thm.unsupported_reason or ""
    )

    p628 = _make_problem(
        key="erdos:628", num=628, summary="#628", raw_sha=loaded["erdos:628"].source_raw_body_sha256
    )
    p963 = _make_problem(
        key="erdos:963", num=963, summary="#963", raw_sha=loaded["erdos:963"].source_raw_body_sha256
    )
    p195 = _make_problem(
        key="erdos:195", num=195, summary="#195", raw_sha=loaded["erdos:195"].source_raw_body_sha256
    )
    assert not reg.encode(
        p628, context=EncoderContext(verified_sources=loaded, tihany_vertices=2)
    ).supported
    assert not reg.encode(
        p149, context=EncoderContext(verified_sources=loaded, strong_edge_colors=99)
    ).supported
    assert not reg.encode(
        p963, context=EncoderContext(verified_sources=loaded, dissociated_set_size=2)
    ).supported
    assert not reg.encode(
        p195, context=EncoderContext(verified_sources=loaded, monotone_ap_n=3)
    ).supported

    cap_628 = tmp_path / "capture" / "erdos_628.raw"
    cap_628.write_text("-- tampered\n", encoding="utf-8")
    with pytest.raises(ValueError, match="SHA-256 mismatch"):
        load_verified_sources_from_preparation(prep_path)
    cap_628.unlink()
    with pytest.raises(ValueError, match="missing or symlinked"):
        load_verified_sources_from_preparation(prep_path)
