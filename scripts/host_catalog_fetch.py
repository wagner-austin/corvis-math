"""Host-side HTTP URL-to-cache helper writing content-addressed raw snapshots.

Stores raw HTTP bodies outside the git checkout so `--network=none` containers on local fleet
hosts can read captured sources without placing raw upstream text in git.
"""

from __future__ import annotations

import asyncio
import hashlib
import math
from collections.abc import Mapping
from datetime import UTC, datetime
from pathlib import Path
from typing import TypedDict

import httpx

USER_AGENT = "erdos-pilot-math-engine/1.0 (research-harvester)"


class CaptureMetadata(TypedDict):
    venue_id: str
    url: str
    status_code: int
    headers: dict[str, str]
    body_sha256: str
    body_file: str
    body_truncated: bool
    full_byte_length: int
    retrieved_utc: str


async def _fetch(
    url: str, headers: Mapping[str, str], timeout: float, max_bytes: int,
) -> tuple[int, dict[str, str], bytes]:
    async with (
        asyncio.timeout(timeout),
        httpx.AsyncClient(timeout=None, follow_redirects=False) as client,
        client.stream("GET", url, headers=headers) as response,
    ):
        body = bytearray()
        async for chunk in response.aiter_raw(chunk_size=65536):
            if len(body) + len(chunk) > max_bytes:
                raise ValueError(f"HTTP body exceeds {max_bytes} bytes")
            body.extend(chunk)
        return response.status_code, dict(response.headers), bytes(body)


def fetch_to_cache(
    *,
    venue_id: str,
    url: str,
    cache_dir: Path,
    timeout: float = 20.0,
    max_bytes: int = 8 * 1024 * 1024,
    extra_headers: Mapping[str, str] | None = None,
) -> tuple[CaptureMetadata, bytes]:
    """Capture bounded raw bytes without redirects; timeout or overflow leaves no snapshot."""
    if not math.isfinite(timeout) or timeout <= 0:
        raise ValueError("HTTP timeout must be positive and finite")
    if max_bytes <= 0:
        raise ValueError("HTTP byte limit must be positive")
    req_headers = {"User-Agent": USER_AGENT, "Accept-Encoding": "identity"}
    if extra_headers is not None:
        req_headers.update(extra_headers)
    retrieved = datetime.now(UTC).isoformat()
    try:
        status_code, headers, raw_bytes = asyncio.run(
            _fetch(url, req_headers, timeout, max_bytes)
        )
    except httpx.RequestError as err:
        raw_bytes = str(err).encode("utf-8")
        status_code = 0
        headers = {}

    if len(raw_bytes) > max_bytes:
        raise ValueError(f"HTTP body exceeds {max_bytes} bytes")
    sha = hashlib.sha256(raw_bytes).hexdigest()
    body_rel = f"{venue_id}_{sha[:16]}.raw"
    cache_dir.mkdir(parents=True, exist_ok=True)
    (cache_dir / body_rel).write_bytes(raw_bytes)
    entry: CaptureMetadata = {
        "venue_id": venue_id,
        "url": url,
        "status_code": status_code,
        "headers": headers,
        "body_sha256": sha,
        "body_file": body_rel,
        "body_truncated": False,
        "full_byte_length": len(raw_bytes),
        "retrieved_utc": retrieved,
    }
    return entry, raw_bytes
