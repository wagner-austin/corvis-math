"""Preparation boundaries, retained source identity and real-process CLI integration."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest
from pydantic import ValidationError

from math_engine.adapters.venue_registry import PriorArtClassification, VenueStatus
from math_engine.catalog.models import (
    CatalogId,
    CatalogStatus,
    EligibilityDecision,
    EligibilityDisposition,
    OpenProblemRecord,
    RankedCatalogQueue,
    RankedProblemEntry,
    SignalScore,
    SolverFamily,
    compute_queue_sha256,
    to_public_projection,
)
from math_engine.catalog.pipeline import load_ranked_queue, write_ranked_queue
from math_engine.encoders import source_prepare
from math_engine.encoders.models import LeanLockBinding
from math_engine.encoders.source_prepare_models import (
    CapturedSource,
    PreparationManifest,
    SourceCaptureBundle,
    SourceSelection,
    erdos_source_path,
)

ROOT = Path(__file__).resolve().parents[1]
SYNTHETIC_UPSTREAM_REV = "c" * 40
SYNTHETIC_IMAGE_DIGEST = "sha256:" + "d" * 64
SIMPLE_SOURCE = (
    "module\npublic import FormalConjecturesUtil\n"
    "@[category research open, AMS 11]\n"
    "theorem erdos_9001 (n : Nat) : n = n := by sorry\n"
)


def _ranked_entries(
    pairs: tuple[tuple[OpenProblemRecord, EligibilityDecision], ...],
) -> tuple[RankedProblemEntry, ...]:
    return tuple(
        RankedProblemEntry(
            rank=idx,
            problem=to_public_projection(record),
            eligibility=decision,
            recommended_primary_family=SolverFamily.MATHLIB_LEAN_PROXIMITY,
            total_score=0.5,
            signals=(
                SignalScore(
                    family=SolverFamily.MATHLIB_LEAN_PROXIMITY,
                    score=0.5,
                    weight=1.0,
                    weighted_score=0.5,
                    rationale="synthetic",
                ),
            ),
        )
        for idx, (record, decision) in enumerate(pairs, start=1)
    )


def _inputs(
    root: Path, source: str = SIMPLE_SOURCE, number: str = "9001",
) -> tuple[Path, Path]:
    root.mkdir(parents=True, exist_ok=True)
    raw_sha = hashlib.sha256(b"catalog metadata").hexdigest()
    record = OpenProblemRecord(
        problem_key=f"erdos:{number}", catalog_id=CatalogId.ERDOS_PROBLEMS, source_id=number,
        title="Synthetic boundary problem", statement_summary="Catalog metadata only",
        source_url=f"https://www.erdosproblems.com/{number}",
        catalog_status=CatalogStatus.SOURCE_OPEN,
        raw_body_sha256=raw_sha, harvested_utc="2026-12-15T00:00:00Z", status_evidence="open",
    )
    decision = EligibilityDecision(
        problem_key=record.problem_key, catalog_id=record.catalog_id,
        catalog_status=record.catalog_status, claimed_resolution=False,
        independently_checked_resolution=False,
        disposition=EligibilityDisposition.ELIGIBLE_CANDIDATE,
        eligible_for_ranking=True, prior_art_classification=PriorArtClassification.UNCLASSIFIED,
        prior_art_coverage_status=VenueStatus.OK, reason="Synthetic fixture",
    )
    entries = _ranked_entries(((record, decision),))
    queue = RankedCatalogQueue(
        generated_utc=record.harvested_utc, catalogs_queried=(record.catalog_id,),
        total_harvested=1, total_eligible_candidates=1, total_excluded=0,
        entries=entries, queue_sha256=compute_queue_sha256(entries),
    )
    queue_path = root / "queue.json"
    write_ranked_queue(queue, queue_path)
    revision = SYNTHETIC_UPSTREAM_REV
    (root / "lean.raw").write_text(source)
    (root / "informal.raw").write_text("Synthetic original statement: every n equals itself.")
    captured = CapturedSource(
        url=f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{revision}/"
            f"FormalConjectures/ErdosProblems/{number}.lean",
        status_code=200, body_file="lean.raw",
        body_sha256=hashlib.sha256(source.encode()).hexdigest(), retrieved_utc=record.harvested_utc,
    )
    informal = captured.model_copy(update={
        "url": record.source_url, "body_file": "informal.raw",
        "body_sha256": hashlib.sha256((root / "informal.raw").read_bytes()).hexdigest(),
    })
    bundle = SourceCaptureBundle(
        upstream_revision=revision,
        queue_file_sha256=hashlib.sha256(queue_path.read_bytes()).hexdigest(),
        selections=(
            SourceSelection(
                problem_key=record.problem_key,
                declaration=f"erdos_{number}",
                lean=captured,
                informal=informal,
            ),
        ),
    )
    capture = root / "bundle.json"
    capture.write_text(bundle.model_dump_json())
    pinned = root / "upstream"
    (pinned / ".git").mkdir(parents=True)
    (pinned / ".git/HEAD").write_text(revision)
    (pinned / "lake-manifest.json").write_text('{"version": "1.1.0", "packages": []}\n')
    (pinned / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n")
    (pinned / ".lake/build/lib/lean").mkdir(parents=True)
    (pinned / ".lake/packages").mkdir(parents=True)
    target = pinned / f"FormalConjectures/ErdosProblems/{number}.lean"
    target.parent.mkdir(parents=True)
    target.write_text(source)
    return queue_path, capture


def _run(queue: Path, capture: Path, output: Path) -> PreparationManifest:
    return source_prepare.prepare_sources(
        queue_path=queue, capture_path=capture, output_dir=output, head_sha="a" * 40,
        upstream_env_dir=capture.parent / "upstream",
    )


def _change_bundle(path: Path, field: str, value: object) -> None:
    data = json.loads(path.read_text())
    data[field] = value
    path.write_text(json.dumps(data))


REFUSAL_CLASS_BY_FAILURE = {
    "lean_http": "lean_source_unavailable",
    "informal_http": "original_page_unavailable",
    "revision": "pinned_environment_mismatch",
    "declaration": "declaration_selection_required",
    "resolved": "not_source_open",
    "prefix": "extractor_unsupported",
    "no_colon": "extractor_unsupported",
    "lean_error": "lean_check_failed",
    "ineligible": "catalog_ineligible",
    "pinned_drift": "pinned_environment_mismatch",
    "pinned_missing": "pinned_environment_mismatch",
    "unresolved_value": "unresolved_value",
}


def _lean_rejecting_builder(
    *, problem: object, lean_text: str, lock_dir: Path, lean_base_dir: Path,
    upstream_env_dir: Path, budget: object, workspace_prefix_dir: Path,
) -> tuple[LeanLockBinding | None, str]:
    # The form of formal_conjectures_lock's elaboration failure; only its classification is new.
    return None, "Statement.lean failed Lean 4.33.1 elaboration: unknown identifier"


@pytest.mark.parametrize("failure", sorted(REFUSAL_CLASS_BY_FAILURE))
def test_unsupported_is_retained_without_payload(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, failure: str,
) -> None:
    monkeypatch.setenv("ERDOS_IMAGE_DIGEST", SYNTHETIC_IMAGE_DIGEST)
    source = SIMPLE_SOURCE
    if failure == "resolved":
        source = source.replace("research open", "research solved")
    if failure == "prefix":
        source = "axiom hidden : Nat\n" + source
    if failure == "no_colon":
        source = source.replace("(n : Nat) : n = n", "(n : Nat)")
    if failure == "lean_error":
        monkeypatch.setattr(
            source_prepare, "build_verified_formal_conjecture_lock", _lean_rejecting_builder,
        )
    if failure == "unresolved_value":
        source = (
            "module\npublic import FormalConjecturesUtil\n"
            "def erdos_9001.answer : Nat := sorry\n"
            "@[category research open, question value, AMS 11]\n"
            "theorem erdos_9001 : erdos_9001.answer = 1 := by sorry\n"
        )
    queue, capture = _inputs(tmp_path / "input", source)
    data = json.loads(capture.read_text())
    if failure in {"lean_http", "informal_http"}:
        data["selections"][0][failure.removesuffix("_http")]["status_code"] = 404
    elif failure == "revision":
        old = data["upstream_revision"]
        data["upstream_revision"] = "b" * 40
        data["selections"][0]["lean"]["url"] = data["selections"][0]["lean"]["url"].replace(
            old, "b" * 40,
        )
    elif failure == "declaration":
        data["selections"][0]["declaration"] = "other_theorem"
    elif failure == "ineligible":
        q = load_ranked_queue(queue).queue
        entry = q.entries[0]
        entry = entry.model_copy(update={
            "eligibility": entry.eligibility.model_copy(update={"eligible_for_ranking": False}),
        })
        write_ranked_queue(q.model_copy(update={
            "entries": (entry,), "queue_sha256": compute_queue_sha256((entry,)),
        }), queue)
        data["queue_file_sha256"] = hashlib.sha256(queue.read_bytes()).hexdigest()
    elif failure in {"pinned_drift", "pinned_missing"}:
        pinned = capture.parent / "upstream/FormalConjectures/ErdosProblems/9001.lean"
        if failure == "pinned_drift":
            pinned.write_text("different source at same claimed revision")
        else:
            pinned.unlink()
    capture.write_text(json.dumps(data))
    result = _run(queue, capture, tmp_path / "result")
    assert result.entries[0].status == "unsupported"
    assert result.entries[0].reason != "Not prepared"
    assert result.entries[0].refusal_kind == REFUSAL_CLASS_BY_FAILURE[failure]
    if failure == "unresolved_value":
        assert result.entries[0].refusal_kind == "unresolved_value"
        q_out = load_ranked_queue(tmp_path / "result/queue.json").queue
        assert q_out.excluded_by_disposition == {
            "preparation_unsupported": 0,
            "preparation_unresolved_value": 1,
        }
    assert json.loads((tmp_path / "result/encoded.json").read_text())["supported_count"] == 0
    assert not (tmp_path / "result/statements").exists()


@pytest.mark.parametrize("failure", [
    "digest", "queue_hash", "queue_file", "source_hash", "source_symlink", "missing_key",
    "wrong_catalog", "bad_head", "bad_diff", "bad_image",
])
def test_refusals_preserve_surrounding_state(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, failure: str,
) -> None:
    monkeypatch.setenv("ERDOS_IMAGE_DIGEST", SYNTHETIC_IMAGE_DIGEST)
    queue, capture = _inputs(tmp_path / "input")
    output = tmp_path / "parent/result"
    output.parent.mkdir()
    sentinel = output.parent / "sentinel"
    sentinel.write_bytes(b"must survive")
    if failure == "digest":
        monkeypatch.delenv("ERDOS_IMAGE_DIGEST", raising=False)
    elif failure == "bad_image":
        monkeypatch.setenv("ERDOS_IMAGE_DIGEST", "broken")
    elif failure == "queue_hash":
        data = json.loads(queue.read_text())
        data["queue_sha256"] = "0" * 64
        queue.write_text(json.dumps(data))
    elif failure == "queue_file":
        queue.write_text(queue.read_text() + " ")
    elif failure == "source_hash":
        (capture.parent / "lean.raw").write_text("changed")
    elif failure == "source_symlink":
        original = capture.parent / "lean.raw"
        original.rename(capture.parent / "saved.raw")
        original.symlink_to(capture.parent / "saved.raw")
    elif failure in {"missing_key", "wrong_catalog"}:
        q = load_ranked_queue(queue).queue
        entry = q.entries[0]
        if failure == "missing_key":
            problem = entry.problem.model_copy(update={"problem_key": "erdos:9002"})
        else:
            problem = entry.problem.model_copy(update={"catalog_id": CatalogId.ARXIV_CONJECTURES})
        entries = (entry.model_copy(update={"problem": problem}),)
        write_ranked_queue(q.model_copy(update={
            "entries": entries, "queue_sha256": compute_queue_sha256(entries),
        }), queue)
        _change_bundle(capture, "queue_file_sha256", hashlib.sha256(queue.read_bytes()).hexdigest())
    with pytest.raises((ValueError, ValidationError)):
        source_prepare.prepare_sources(
            queue_path=queue, capture_path=capture, output_dir=output,
            head_sha="bad" if failure == "bad_head" else "a" * 40,
            source_diff_sha256="bad" if failure == "bad_diff" else None,
            upstream_env_dir=capture.parent / "upstream",
        )
    assert sentinel.read_bytes() == b"must survive" and not output.exists()


def test_capture_contract_rejects_cross_problem_and_duplicate_identity(tmp_path: Path) -> None:
    _, capture = _inputs(tmp_path)
    bundle = SourceCaptureBundle.model_validate_json(capture.read_text())
    assert erdos_source_path("erdos:85").endswith("/85.lean")
    with pytest.raises(ValueError, match="numbered Erdos"):
        erdos_source_path("../85")
    for change in ("duplicate", "lean", "informal"):
        data = json.loads(bundle.model_dump_json())
        if change == "duplicate":
            data["selections"].append(data["selections"][0])
        else:
            data["selections"][0][change]["url"] += "wrong"
        with pytest.raises(ValidationError):
            SourceCaptureBundle.model_validate_json(json.dumps(data))


def test_publish_failure_and_concurrent_output_preserve_sentinel(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("ERDOS_IMAGE_DIGEST", SYNTHETIC_IMAGE_DIGEST)
    queue, capture = _inputs(tmp_path / "input")
    output = tmp_path / "result"

    def racing_builder(
        *, problem: object, lean_text: str, lock_dir: Path, lean_base_dir: Path,
        upstream_env_dir: Path, budget: object, workspace_prefix_dir: Path,
    ) -> tuple[LeanLockBinding | None, str]:
        output.mkdir()
        (output / "sentinel").write_bytes(b"another writer")
        return None, "simulated concurrent publication"

    monkeypatch.setattr(source_prepare, "build_verified_formal_conjecture_lock", racing_builder)
    with pytest.raises(FileExistsError, match="appeared"):
        _run(queue, capture, output)
    assert (output / "sentinel").read_bytes() == b"another writer"
