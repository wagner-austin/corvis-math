"""Prepare selected Erdos formalizations through the existing compiler-verified lock path."""

from __future__ import annotations

import hashlib
import re
import shutil
import tempfile
from pathlib import Path

from erdos_verifier.lock import compute_sha256
from math_engine.catalog.models import (
    CatalogId,
    CatalogStatus,
    OpenProblemRecord,
    RankedCatalogQueue,
    RankedProblemEntry,
    compute_queue_sha256,
    to_public_projection,
)
from math_engine.catalog.pipeline import load_ranked_queue, write_ranked_queue
from math_engine.encoders.env_closure import resolve_upstream_env_revision
from math_engine.encoders.fc_source import EXTRACTOR_REFUSAL_PREFIX, UNRESOLVED_VALUE_PREFIX
from math_engine.encoders.formal_conjectures_lock import build_verified_formal_conjecture_lock
from math_engine.encoders.models import EncoderContext, LeanLockBinding
from math_engine.encoders.registry import (
    encode_ranked_queue,
    write_encoded_manifest,
    write_lean_lock_bindings,
)
from math_engine.encoders.source_prepare_models import (
    DIFF_SHA256_RE,
    HEAD_SHA_RE,
    CapturedSource,
    PreparationEntry,
    PreparationManifest,
    RefusalKind,
    SourceCaptureBundle,
    SourceSelection,
    erdos_source_path,
)
from math_engine.solvers.contracts import MonotonicBudget
from math_engine.solvers.image_digest import resolve_runtime_image_digest

_CAT_DECL_RE = re.compile(
    r"(?:/--(?P<doc>.*?)-/\s*)?"
    r"@\[(?P<attrs>[^\]]*category[^\]]*)\]\s*"
    r"(?:theorem|lemma|def)\s+(?P<name>[A-Za-z0-9_'.]+)",
    re.DOTALL,
)
_AMS_RE = re.compile(r"\bAMS\s+([0-9 ]+)")
_ERDOS_NUM_RE = re.compile(r"\b(?:erdos|erdős)[\s_#-]*(\d{1,4})\b", re.IGNORECASE)
_ANSWER_SORRY_RE = re.compile(r"\banswer\b[^=\n]*:=\s*sorry\b")


def parse_formal_conjecture_lean(
    *,
    rel_path: str,
    lean_text: str,
    raw_sha: str,
    harvested_utc: str,
    source_revision: str = "main",
) -> tuple[OpenProblemRecord, ...]:
    """Parse per-declaration source status without asserting semantic equivalence or novelty."""
    subdir = rel_path.split("/")[1] if "/" in rel_path else "General"
    source_url = (
        "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/"
        f"{source_revision}/{rel_path}"
    )
    records: list[OpenProblemRecord] = []
    for m in _CAT_DECL_RE.finditer(lean_text):
        attrs = " ".join(m.group("attrs").split())
        lowered_attrs = attrs.lower()
        if "research open" in lowered_attrs:
            cat_status = CatalogStatus.SOURCE_OPEN
            claimed = False
        elif "research solved" in lowered_attrs:
            cat_status = CatalogStatus.SOURCE_RESOLVED
            claimed = True
        else:
            continue
        decl_name = m.group("name").strip()
        raw_doc = (m.group("doc") or "").strip()
        summary = " ".join(raw_doc.split()) if raw_doc else f"{rel_path} :: {decl_name}"
        ams_tags: list[str] = [subdir.lower()]
        m_ams = _AMS_RE.search(attrs)
        if m_ams is not None:
            ams_tags.extend(f"ams:{code}" for code in m_ams.group(1).split())
        aliases: list[str] = [decl_name.lower(), f"{rel_path}::{decl_name}".lower()]
        m_erdos = _ERDOS_NUM_RE.search(f"{rel_path} {decl_name}")
        if m_erdos is not None:
            aliases.append(f"erdos:{m_erdos.group(1)}")
        fidelity_warning: str | None = None
        if _ANSWER_SORRY_RE.search(lean_text) is not None:
            fidelity_warning = (
                "FormalConjectures file uses `answer := sorry` placeholder; verify exact "
                "value-question formulation before locking Statement.lean."
            )
        records.append(
            OpenProblemRecord(
                problem_key=f"formal_conjectures:{rel_path}::{decl_name}",
                catalog_id=CatalogId.FORMAL_CONJECTURES,
                source_id=f"{rel_path}::{decl_name}",
                statement_part_id=decl_name,
                statement_aliases=tuple(dict.fromkeys(aliases)),
                title=f"FormalConjectures {decl_name} ({subdir})",
                statement_summary=summary[:500],
                source_url=source_url,
                catalog_status=cat_status,
                claimed_resolution=claimed,
                independently_checked_resolution=False,
                domain_tags=tuple(dict.fromkeys(ams_tags)),
                formalization_available=True,
                lean_source_url=source_url,
                lean_declaration=decl_name,
                statement_locator=f"{rel_path}#{decl_name}",
                formalization_fidelity_warning=fidelity_warning,
                raw_body_sha256=raw_sha,
                harvested_utc=harvested_utc,
                status_evidence=f"Lean attribute @[{attrs[:180]}]",
            )
        )
    return tuple(records)


def _read_capture(source: CapturedSource, root: Path) -> bytes:
    path = root / source.body_file
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"Captured source must be a regular file: {path}")
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != source.body_sha256:
        raise ValueError(f"Captured source hash mismatch: {source.url}")
    return data


def _prepare_entry(
    *,
    queue: RankedCatalogQueue,
    selection: SourceSelection,
    bundle: SourceCaptureBundle,
    capture_root: Path,
    stage: Path,
    final_root: Path,
    lean_base_dir: Path,
    upstream_env_dir: Path,
    budget: MonotonicBudget,
) -> tuple[PreparationEntry, LeanLockBinding | None]:
    matches = [e for e in queue.entries if e.problem.problem_key == selection.problem_key]
    if len(matches) != 1:
        raise ValueError(f"Selected problem must occur once in queue: {selection.problem_key}")
    entry = matches[0]
    original = entry.problem
    record = PreparationEntry(
        original=original, selection=selection, status="unsupported", reason="Not prepared"
    )

    def refuse(reason: str, kind: RefusalKind) -> tuple[PreparationEntry, None]:
        return record.model_copy(update={"reason": reason, "refusal_kind": kind}), None

    lean_bytes = _read_capture(selection.lean, capture_root)
    _read_capture(selection.informal, capture_root)
    if not entry.eligibility.eligible_for_ranking or original.claimed_resolution:
        return refuse("Catalog eligibility refuses preparation", "catalog_ineligible")
    if original.catalog_id is not CatalogId.ERDOS_PROBLEMS:
        raise ValueError("Preparation requires an Erdos catalog entry")
    if selection.lean.status_code != 200:
        return refuse("Lean source unavailable; retrieve exact source", "lean_source_unavailable")
    if selection.informal.status_code != 200:
        return refuse(
            "Original problem page unavailable; retry capture", "original_page_unavailable",
        )
    if resolve_upstream_env_revision(lean_base_dir, upstream_env_dir) != bundle.upstream_revision:
        return refuse(
            "Pinned upstream environment revision mismatch", "pinned_environment_mismatch",
        )
    pinned_source = upstream_env_dir / erdos_source_path(selection.problem_key)
    if not pinned_source.is_file() or compute_sha256(pinned_source) != selection.lean.body_sha256:
        return refuse(
            "Captured Lean bytes differ from pinned upstream; recapture exact revision",
            "pinned_environment_mismatch",
        )
    source_text = lean_bytes.decode("utf-8")
    records = parse_formal_conjecture_lean(
        rel_path=erdos_source_path(selection.problem_key),
        lean_text=source_text,
        raw_sha=selection.lean.body_sha256,
        harvested_utc=selection.lean.retrieved_utc,
        source_revision=bundle.upstream_revision,
    )
    selected = [r for r in records if r.lean_declaration == selection.declaration]
    if len(selected) != 1:
        return refuse(
            "Selected declaration missing or ambiguous; specify an exact research declaration",
            "declaration_selection_required",
        )
    formal = to_public_projection(selected[0])
    record = record.model_copy(update={"formal": formal})
    if formal.catalog_status is not CatalogStatus.SOURCE_OPEN:
        return refuse("Selected formal declaration is not source-open", "not_source_open")
    relative = Path("statements") / selection.problem_key.replace(":", "-")
    binding, detail = build_verified_formal_conjecture_lock(
        problem=formal,
        lean_text=source_text,
        lock_dir=stage / relative,
        lean_base_dir=lean_base_dir,
        upstream_env_dir=upstream_env_dir,
        budget=budget,
        workspace_prefix_dir=final_root / relative,
    )
    if binding is None:
        # Every static extractor refusal starts "Rejected"; the rest failed in Lean itself.
        if detail.startswith(UNRESOLVED_VALUE_PREFIX):
            return refuse(detail, "unresolved_value")
        if detail.startswith(EXTRACTOR_REFUSAL_PREFIX):
            return refuse(detail, "extractor_unsupported")
        return refuse(detail, "lean_check_failed")
    return record.model_copy(update={
        "status": "prepared",
        "reason": "Compiler and upstream equivalence passed; readback pending",
        "lock_directory": relative.as_posix(),
    }), binding


def prepare_sources(
    *,
    queue_path: Path,
    capture_path: Path,
    output_dir: Path,
    head_sha: str,
    source_dirty: bool = False,
    source_diff_sha256: str | None = None,
    timeout_seconds: float = 120.0,
    lean_base_dir: Path = Path("/opt/erdos-lean"),
    upstream_env_dir: Path = Path("/opt/formal-conjectures"),
) -> PreparationManifest:
    """Publish one immutable preparation, leaving prior outputs intact on every failure."""
    digest, valid, detail = resolve_runtime_image_digest(
        expected_image_digest=None, require_image_digest=True,
    )
    if not valid or digest is None:
        raise ValueError(f"Preparation requires pinned runtime: {detail}")
    if HEAD_SHA_RE.fullmatch(head_sha) is None:
        raise ValueError(f"Preparation head_sha must be a 40-hex commit SHA, got {head_sha!r}")
    if source_diff_sha256 is not None and DIFF_SHA256_RE.fullmatch(source_diff_sha256) is None:
        raise ValueError(
            f"Preparation source_diff_sha256 must be a 64-hex digest, got {source_diff_sha256!r}"
        )
    if output_dir.exists() or output_dir.is_symlink():
        raise FileExistsError(f"Preparation output already exists: {output_dir}")
    verified_queue = load_ranked_queue(queue_path)
    queue = verified_queue.queue
    bundle = SourceCaptureBundle.model_validate_json(capture_path.read_text(encoding="utf-8"))
    if compute_sha256(queue_path) != bundle.queue_file_sha256:
        raise ValueError("Capture bundle belongs to a different input queue")
    budget = MonotonicBudget.start(timeout_seconds)
    output_dir.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".prepare-", dir=output_dir.parent) as temp:
        stage = Path(temp) / "result"
        stage.mkdir()
        evidence = stage / "capture"
        evidence.mkdir()
        bindings: list[LeanLockBinding] = []
        prepared: list[PreparationEntry] = []
        for selection in bundle.selections:
            record, binding = _prepare_entry(
                queue=queue, selection=selection, bundle=bundle,
                capture_root=capture_path.parent, stage=stage, final_root=output_dir,
                lean_base_dir=lean_base_dir, upstream_env_dir=upstream_env_dir, budget=budget,
            )
            prepared.append(record)
            for source in (selection.lean, selection.informal):
                shutil.copyfile(capture_path.parent / source.body_file, evidence / source.body_file)
            if binding is not None:
                bindings.append(binding)
        # A new FC queue preserves the original queue separately; YAML and Lean hashes never mix.
        entries: list[RankedProblemEntry] = []
        original_by_key = {e.problem.problem_key: e for e in queue.entries}
        for record in prepared:
            if record.status != "prepared" or record.formal is None:
                continue
            old = original_by_key[record.original.problem_key]
            eligibility = old.eligibility.model_copy(update={
                "problem_key": record.formal.problem_key,
                "catalog_id": CatalogId.FORMAL_CONJECTURES,
                "reason": "Source-linked formalization; independent novelty and readback pending",
                "evidence_snapshot_hashes": (
                    record.original.raw_body_sha256, record.formal.raw_body_sha256,
                ),
            })
            entries.append(old.model_copy(update={
                "rank": len(entries) + 1, "problem": record.formal, "eligibility": eligibility,
            }))
        unresolved_count = sum(
            r.status != "prepared" and r.refusal_kind == "unresolved_value" for r in prepared
        )
        other_unsupported = len(prepared) - len(entries) - unresolved_count
        excluded_counts: dict[str, int] = {"preparation_unsupported": other_unsupported}
        if unresolved_count:
            excluded_counts["preparation_unresolved_value"] = unresolved_count
        prepared_queue = queue.model_copy(update={
            "catalogs_queried": (CatalogId.FORMAL_CONJECTURES,), "entries": tuple(entries),
            "queue_sha256": compute_queue_sha256(tuple(entries)),
            "total_harvested": len(prepared), "total_eligible_candidates": len(entries),
            "total_excluded": len(prepared) - len(entries),
            "excluded_by_disposition": excluded_counts,
            "trace": None,
        })
        write_ranked_queue(prepared_queue, stage / "queue.json")
        write_lean_lock_bindings(tuple(bindings), stage / "lean_locks.json")
        encoded = encode_ranked_queue(prepared_queue, limit=len(entries), context=EncoderContext(
            lean_locks={b.problem_key: b for b in bindings},
        ))
        write_encoded_manifest(encoded, stage / "encoded.json")
        shutil.copyfile(queue_path, stage / "input_queue.json")
        shutil.copyfile(capture_path, evidence / "bundle.json")
        manifest = PreparationManifest(
            input_queue_sha256=queue.queue_sha256,
            input_queue_file_sha256=bundle.queue_file_sha256,
            input_queue_defaulted_fields=verified_queue.defaulted_fields,
            capture_bundle_sha256=compute_sha256(capture_path),
            upstream_revision=bundle.upstream_revision,
            image_digest=digest, head_sha=head_sha,
            source_dirty=source_dirty, source_diff_sha256=source_diff_sha256,
            prepared_queue_sha256=prepared_queue.queue_sha256, entries=tuple(prepared),
        )
        (stage / "preparation.json").write_text(manifest.model_dump_json(indent=2) + "\n")
        # The caller owns this new run directory; publication never replaces an existing run.
        if output_dir.exists() or output_dir.is_symlink():
            raise FileExistsError(f"Preparation output appeared during preparation: {output_dir}")
        stage.rename(output_dir)
    return manifest
