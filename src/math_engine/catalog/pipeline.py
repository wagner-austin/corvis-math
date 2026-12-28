"""Verified ranked catalog queue persistence and fail-closed loading."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from pydantic import JsonValue, TypeAdapter, ValidationError

from math_engine.catalog.models import RankedCatalogQueue, compute_persisted_queue_sha256

_JSON_OBJECT: TypeAdapter[dict[str, JsonValue]] = TypeAdapter(dict[str, JsonValue])
_JSON_LIST: TypeAdapter[list[JsonValue]] = TypeAdapter(list[JsonValue])


def write_ranked_queue(queue: RankedCatalogQueue, out_path: Path) -> None:
    """Persist a clean-room RankedCatalogQueue as deterministic UTF-8 JSON."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(queue.model_dump_json(indent=2) + "\n", encoding="utf-8")


QueueRefusalCode = Literal["QUEUE_SCHEMA_UNSUPPORTED", "QUEUE_IDENTITY_MISMATCH"]


class RankedQueueRefusalError(ValueError):
    """Typed, actionable refusal of a retained queue that cannot be verified at this revision."""

    def __init__(self, code: QueueRefusalCode, detail: str, action: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code: QueueRefusalCode = code
        self.detail = detail
        self.action = action


@dataclass(frozen=True)
class VerifiedRankedQueue:
    """A queue whose persisted entry bytes match `queue_sha256`, with schema defaults disclosed.

    `defaulted_fields` lists dotted paths (`[]` marks list items) that the current schema
    filled with defaults because the retained file predates them; consumers must record them
    rather than present the defaults as metadata the original producer wrote.
    """

    queue: RankedCatalogQueue
    defaulted_fields: tuple[str, ...]


def _absent_paths(persisted: JsonValue, current: JsonValue, path: str, out: set[str]) -> None:
    if isinstance(persisted, dict) and isinstance(current, dict):
        for key, value in current.items():
            child = f"{path}.{key}" if path else key
            if key not in persisted:
                out.add(child)
            else:
                _absent_paths(persisted[key], value, child, out)
    elif isinstance(persisted, list) and isinstance(current, list):
        for old_item, new_item in zip(persisted, current, strict=True):
            _absent_paths(old_item, new_item, f"{path}[]", out)


def load_ranked_queue(path: Path) -> VerifiedRankedQueue:
    """The one queue loader: verify `queue_sha256` over the persisted entry bytes.

    Every consumer reads queues here, so entries edited after ranking are refused before use
    and the declared digest is never recomputed to authenticate the file that carries it.
    """
    raw = path.read_bytes()
    try:
        queue = RankedCatalogQueue.model_validate_json(raw)
    except ValidationError as exc:
        first = exc.errors()[0]
        raise RankedQueueRefusalError(
            "QUEUE_SCHEMA_UNSUPPORTED",
            f"{path} has {exc.error_count()} schema error(s); first at "
            f"{'.'.join(str(p) for p in first['loc'])}: {first['msg']}",
            "This revision cannot read the queue's schema; keep the file unchanged and replay "
            "it with the revision that produced it, or rank the catalog again under a new run.",
        ) from exc
    persisted = _JSON_OBJECT.validate_json(raw)
    observed = compute_persisted_queue_sha256(
        _JSON_LIST.validate_python(persisted.get("entries", []))
    )
    if observed != queue.queue_sha256:
        raise RankedQueueRefusalError(
            "QUEUE_IDENTITY_MISMATCH",
            f"{path} persisted entries hash to {observed}, file declares {queue.queue_sha256}",
            "The entries were altered after ranking; restore the retained original (compare "
            "its archived file SHA-256) or rank the catalog again under a new run.",
        )
    defaulted: set[str] = set()
    _absent_paths(
        persisted,
        _JSON_OBJECT.validate_python(queue.model_dump(mode="json")),
        "",
        defaulted,
    )
    return VerifiedRankedQueue(queue=queue, defaulted_fields=tuple(sorted(defaulted)))
