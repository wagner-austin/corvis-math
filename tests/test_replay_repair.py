"""Replay of retained queues and canonical solver examples at their public boundaries."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from math_engine import cli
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
from math_engine.catalog.pipeline import (
    RankedQueueRefusalError,
    load_ranked_queue,
    write_ranked_queue,
)

ROOT = Path(__file__).resolve().parents[1]
HEX64 = "a" * 64


def _compact_entry_digest(entries: list[object]) -> str:
    digest = hashlib.sha256()
    for entry in entries:
        digest.update(json.dumps(entry, separators=(",", ":"), ensure_ascii=False).encode())
        digest.update(b"\n")
    return digest.hexdigest()


def _synthetic_entry(rank: int, key: str) -> RankedProblemEntry:
    proj = PublicProblemProjection(
        problem_key=key,
        catalog_id=CatalogId.ERDOS_PROBLEMS,
        source_id=key,
        title=f"Synthetic problem {key}",
        statement_summary=f"Synthetic statement for {key}",
        source_url=f"https://example.test/{key}",
        catalog_status=CatalogStatus.SOURCE_OPEN,
        claimed_resolution=False,
        independently_checked_resolution=False,
        requires_semantic_readback=True,
        formalization_available=True,
        raw_body_sha256=HEX64,
    )
    elig = EligibilityDecision(
        problem_key=key,
        catalog_id=CatalogId.ERDOS_PROBLEMS,
        catalog_status=CatalogStatus.SOURCE_OPEN,
        claimed_resolution=False,
        independently_checked_resolution=False,
        disposition=EligibilityDisposition.ELIGIBLE_CANDIDATE,
        eligible_for_ranking=True,
        prior_art_classification=PriorArtClassification.UNCLASSIFIED,
        prior_art_coverage_status=VenueStatus.OK,
        reason="source_open",
    )
    sig = SignalScore(
        family=SolverFamily.SAT_DRAT_SYMMETRY,
        score=0.7,
        weight=0.25,
        weighted_score=0.175,
        rationale="synthetic",
    )
    return RankedProblemEntry(
        rank=rank,
        problem=proj,
        eligibility=elig,
        total_score=0.7,
        recommended_primary_family=SolverFamily.SAT_DRAT_SYMMETRY,
        signals=(sig,),
    )


def _fresh_queue(tmp_path: Path) -> Path:
    entries = (_synthetic_entry(1, "erdos:1"), _synthetic_entry(2, "erdos:2"))
    queue = RankedCatalogQueue(
        generated_utc="2026-12-28T00:00:00Z",
        catalogs_queried=(CatalogId.ERDOS_PROBLEMS,),
        total_harvested=2,
        total_eligible_candidates=2,
        total_excluded=0,
        entries=entries,
        queue_sha256=compute_queue_sha256(entries),
    )
    path = tmp_path / "queue.json"
    write_ranked_queue(queue, path)
    return path


def test_fresh_queue_identity_matches_persisted_bytes(tmp_path: Path) -> None:
    path = _fresh_queue(tmp_path)
    stored = json.loads(path.read_text(encoding="utf-8"))
    assert _compact_entry_digest(stored["entries"]) == stored["queue_sha256"]
    assert load_ranked_queue(path).defaulted_fields == ()


def _mutate(path: Path, mutation: str) -> None:
    data = json.loads(path.read_text(encoding="utf-8"))
    entry = data["entries"][0]
    if mutation == "zero_digest":
        data["queue_sha256"] = "0" * 64
    elif mutation == "statement":
        entry["problem"]["statement_summary"] += " (edited)"
    elif mutation == "dropped_default":
        del entry["eligibility"]["external_claims"]
    else:
        entry["rank"] = 99
    path.write_text(json.dumps(data, indent=2), encoding="utf-8")


@pytest.mark.parametrize("mutation", ["zero_digest", "statement", "dropped_default", "rank"])
def test_altered_queue_refuses_at_the_shared_loader(tmp_path: Path, mutation: str) -> None:
    path = _fresh_queue(tmp_path)
    _mutate(path, mutation)
    with pytest.raises(RankedQueueRefusalError) as altered:
        load_ranked_queue(path)
    assert altered.value.code == "QUEUE_IDENTITY_MISMATCH" and altered.value.action


def test_default_written_into_legacy_queue_breaks_its_identity(tmp_path: Path) -> None:
    path = _fresh_queue(tmp_path)
    data = json.loads(path.read_text(encoding="utf-8"))
    for entry in data["entries"]:
        del entry["eligibility"]["external_claims"]
    data["queue_sha256"] = _compact_entry_digest(data["entries"])
    legacy_path = tmp_path / "legacy_queue.json"
    legacy_path.write_text(json.dumps(data, indent=2), encoding="utf-8")
    verified = load_ranked_queue(legacy_path)
    assert "entries[].eligibility.external_claims" in verified.defaulted_fields
    data["entries"][0]["eligibility"]["external_claims"] = []
    mutated_path = tmp_path / "mutated_legacy.json"
    mutated_path.write_text(json.dumps(data, indent=2), encoding="utf-8")
    with pytest.raises(RankedQueueRefusalError, match="QUEUE_IDENTITY_MISMATCH"):
        load_ranked_queue(mutated_path)


def test_unreadable_queue_refuses_with_schema_code(tmp_path: Path) -> None:
    path = _fresh_queue(tmp_path)
    data = json.loads(path.read_text(encoding="utf-8"))
    data["entries"][0]["unknown_future_field"] = 1
    path.write_text(json.dumps(data), encoding="utf-8")
    with pytest.raises(RankedQueueRefusalError) as unreadable:
        load_ranked_queue(path)
    assert unreadable.value.code == "QUEUE_SCHEMA_UNSUPPORTED"
    assert "unknown_future_field" in unreadable.value.detail


def test_queue_consumers_refuse_altered_queue_without_traceback(tmp_path: Path) -> None:
    path = _fresh_queue(tmp_path)
    _mutate(path, "statement")
    args = [
        "prepare", "--queue", str(path), "--capture", str(tmp_path / "absent.json"),
        "--out-dir", str(tmp_path / "out"), "--head-sha", "a" * 40,
    ]
    env = {**os.environ, "ERDOS_IMAGE_DIGEST": "sha256:" + "d" * 64}
    result = subprocess.run(
        [sys.executable, "-m", "math_engine", *args],
        cwd=ROOT, capture_output=True, text=True, check=False, env=env,
    )
    assert result.returncode == 2
    assert "QUEUE_REFUSED code=QUEUE_IDENTITY_MISMATCH" in result.stderr
    assert "Traceback" not in result.stderr and not (tmp_path / "out").exists()
    assert len(result.stderr.strip().splitlines()) == 1, result.stderr


def test_queue_that_is_not_utf8_refuses_as_one_line_schema_refusal(tmp_path: Path) -> None:
    path = tmp_path / "queue.json"
    path.write_bytes(b'{"entries": "\xff\xfe"}')
    env = {**os.environ, "ERDOS_IMAGE_DIGEST": "sha256:" + "d" * 64}
    result = subprocess.run(
        [
            sys.executable, "-m", "math_engine", "prepare", "--queue", str(path),
            "--capture", str(tmp_path / "absent.json"), "--out-dir", str(tmp_path / "out"),
            "--head-sha", "a" * 40,
        ],
        cwd=ROOT, capture_output=True, text=True, check=False, env=env,
    )
    assert result.returncode == 2 and "Traceback" not in result.stderr, result.stderr
    assert result.stderr.startswith("QUEUE_REFUSED code=QUEUE_SCHEMA_UNSUPPORTED")
    assert len(result.stderr.strip().splitlines()) == 1, result.stderr


def test_cli_main_reports_queue_refusal_in_process(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setenv("ERDOS_IMAGE_DIGEST", "sha256:" + "d" * 64)
    path = _fresh_queue(tmp_path)
    _mutate(path, "zero_digest")
    rc = cli.main([
        "prepare", "--queue", str(path), "--capture", str(tmp_path / "absent.json"),
        "--out-dir", str(tmp_path / "out"), "--head-sha", "a" * 40,
    ])
    err = capsys.readouterr().err
    assert rc == 2 and "QUEUE_REFUSED code=QUEUE_IDENTITY_MISMATCH" in err and "action=" in err
    assert not (tmp_path / "out").exists()


def _solve(
    tmp_path: Path, solver_id: str, payload: Path, *, timeout_seconds: int = 30,
) -> tuple[int, str, dict[str, object]]:
    out = tmp_path / "solver_result.json"
    result = subprocess.run(
        [sys.executable, "-m", "math_engine", "solve", "--solver", solver_id,
         "--problem-key", f"replay-{solver_id}", "--payload", str(payload),
         "--work-dir", str(tmp_path / "work"), "--out", str(out), "--run-id", "replay",
         "--head-sha", "a" * 40, "--timeout-seconds", str(timeout_seconds)],
        cwd=ROOT, capture_output=True, text=True, check=False,
    )
    assert out.is_file(), result.stdout + result.stderr
    loaded: dict[str, object] = json.loads(out.read_text(encoding="utf-8"))
    return result.returncode, result.stdout, loaded


@pytest.mark.parametrize("solver_id", ["native_cpp_combinatorial"])
def test_canonical_example_verifies_with_replay_at_default_limits(
    tmp_path: Path, solver_id: str,
) -> None:
    payload = ROOT / "receipts" / "solver_examples" / f"{solver_id}.json"
    rc, stdout, result = _solve(tmp_path, solver_id, payload)
    assert rc == 0 and "outcome=verified verified=True" in stdout, stdout
    assert result["independently_verified"] is True


@pytest.mark.parametrize(("solver_id", "payload", "detail"), [
    ("native_cpp_combinatorial", "native_cpp_combinatorial_hn_no_witness", "found no witness"),
])
def test_retired_examples_stay_honest_no_witness_regressions(
    tmp_path: Path, solver_id: str, payload: str, detail: str,
) -> None:
    """The pre-repair examples have no finite witness (M10); they finish typed, never OOM."""
    path = ROOT / "receipts" / "solver_regressions" / f"{payload}.json"
    rc, _, result = _solve(tmp_path, solver_id, path)
    assert rc == 1 and result["outcome"] == "dispatched_inconclusive"
    assert result["independently_verified"] is False
    assert detail in str(result["detail"])
