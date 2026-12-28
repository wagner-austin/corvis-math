"""Source capture and preparation records; availability never certifies a research claim."""

from __future__ import annotations

import re
from typing import Literal

from pydantic import BaseModel, Field, model_validator

from math_engine.catalog.models import PublicProblemProjection
from math_engine.exec_core.contracts import STRICT_CONFIG

FC_RAW = "https://raw.githubusercontent.com/google-deepmind/formal-conjectures"
ERDOS_KEY = re.compile(r"^erdos:([1-9][0-9]{0,4})$")
HEAD_SHA_RE = re.compile(r"^[0-9a-f]{40}$")
DIFF_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


def erdos_source_path(key: str) -> str:
    """Resolve a numbered catalog identity to its upstream file, never to a theorem claim."""
    match = ERDOS_KEY.fullmatch(key)
    if match is None:
        raise ValueError(f"Expected a numbered Erdos key, got {key!r}")
    return f"FormalConjectures/ErdosProblems/{match.group(1)}.lean"


class CapturedSource(BaseModel):
    """One archived HTTP body, with filename and digest checked again at consumption."""

    model_config = STRICT_CONFIG
    url: str
    status_code: int = Field(ge=0, le=599)
    body_file: str = Field(pattern=r"^[A-Za-z0-9_-]+\.raw$")
    body_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    retrieved_utc: str = Field(min_length=1)


class SourceSelection(BaseModel):
    """Explicit catalog-to-file selection; declaration choice is recorded, never guessed."""

    model_config = STRICT_CONFIG
    problem_key: str
    declaration: str = Field(pattern=r"^[A-Za-z_][A-Za-z0-9_'.]*$")
    lean: CapturedSource
    informal: CapturedSource


class SourceCaptureBundle(BaseModel):
    """Pinned host capture handed to the offline preparation consumer."""

    model_config = STRICT_CONFIG
    schema_version: Literal[1] = 1
    upstream_revision: str = Field(pattern=r"^[0-9a-f]{40}$")
    queue_file_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    selections: tuple[SourceSelection, ...] = Field(min_length=1)

    @model_validator(mode="after")
    def validate_selections(self) -> SourceCaptureBundle:
        keys = [s.problem_key for s in self.selections]
        if len(keys) != len(set(keys)):
            raise ValueError("Duplicate source selection")
        for selection in self.selections:
            rel = erdos_source_path(selection.problem_key)
            expected = f"{FC_RAW}/{self.upstream_revision}/{rel}"
            if selection.lean.url != expected:
                raise ValueError("Lean URL does not match selected problem and immutable revision")
            number = selection.problem_key.split(":")[1]
            if selection.informal.url != f"https://www.erdosproblems.com/{number}":
                raise ValueError("Informal URL does not match selected problem")
        return self


# Why preparation refused an entry, one class per refusal site, so coverage is reported by class.
# Permanent by upstream contract: not_source_open, unresolved_value (`@[question value]` answers
# are `sorry` by design). Selection: declaration_selection_required (multi-part problems name a
# declaration explicitly). Capture/environment: the two *_unavailable and the mismatch. Extractor:
# extractor_unsupported (the static grammar refused a construct). Lean: lean_check_failed.
RefusalKind = Literal[
    "catalog_ineligible",
    "lean_source_unavailable",
    "original_page_unavailable",
    "pinned_environment_mismatch",
    "declaration_selection_required",
    "not_source_open",
    "unresolved_value",
    "extractor_unsupported",
    "lean_check_failed",
]


class PreparationEntry(BaseModel):
    """Preserve both identities: linking sources is not an independent semantic readback."""

    model_config = STRICT_CONFIG
    original: PublicProblemProjection
    selection: SourceSelection
    formal: PublicProblemProjection | None = None
    status: Literal["prepared", "unsupported"]
    reason: str
    # Manifests written before the other classes existed carry None on those refusals.
    refusal_kind: RefusalKind | None = None
    lock_directory: str | None = None
    requires_semantic_readback: Literal[True] = True


class PreparationManifest(BaseModel):
    """Durable preparation evidence distinct from proof, novelty and original-statement GO."""

    model_config = STRICT_CONFIG
    schema_version: Literal[1] = 1
    input_queue_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    input_queue_file_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    # Current-schema queue fields absent from the retained input and filled with defaults.
    # Manifests written before this field existed verified the queue against the model dump,
    # which refused any defaulted field, so the empty default is exact for them.
    input_queue_defaulted_fields: tuple[str, ...] = ()
    capture_bundle_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    upstream_revision: str
    image_digest: str = Field(pattern=r"^sha256:[0-9a-f]{64}$")
    head_sha: str = Field(pattern=HEAD_SHA_RE.pattern)
    source_dirty: bool = False
    source_diff_sha256: str | None = Field(default=None, pattern=DIFF_SHA256_RE.pattern)
    prepared_queue_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    entries: tuple[PreparationEntry, ...]
    certifies_mathematics: Literal[False] = False
    certifies_novelty: Literal[False] = False
