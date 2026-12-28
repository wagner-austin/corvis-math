from __future__ import annotations

import hashlib
import http.server
import threading
import time
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

import pytest

from scripts.host_catalog_fetch import fetch_to_cache


@dataclass(frozen=True)
class Endpoint:
    url: str
    requests: list[tuple[str, str | None, str | None]]
    writes: list[float]


@pytest.fixture
def endpoint() -> Iterator[Endpoint]:
    requests: list[tuple[str, str | None, str | None]] = []
    writes: list[float] = []

    class Handler(http.server.BaseHTTPRequestHandler):
        def do_GET(self) -> None:
            requests.append((
                self.path, self.headers.get("Authorization"), self.headers.get("X-Api-Key"),
            ))
            if self.path == "/redirect":
                self.send_response(302)
                self.send_header("Location", f"http://localhost:{server.server_port}/target")
                self.end_headers()
                return
            self.send_response(429 if self.path == "/error" else 200)
            self.end_headers()
            if self.path == "/oversize":
                self.wfile.write(b"x" * 65536)
                self.wfile.flush()
                time.sleep(2)
            elif self.path == "/drip":
                for _ in range(100):
                    try:
                        self.wfile.write(b"x")
                        self.wfile.flush()
                    except (BrokenPipeError, ConnectionResetError):
                        return
                    writes.append(time.monotonic())
                    time.sleep(0.05)
            else:
                self.wfile.write(b"source body")

        def log_message(self, format: str, *args: object) -> None:
            return None

    with http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server:
        thread = threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.01})
        thread.start()
        try:
            yield Endpoint(f"http://127.0.0.1:{server.server_port}", requests, writes)
        finally:
            server.shutdown()
            thread.join()


def test_capture_bounds_success_and_error_bodies(endpoint: Endpoint, tmp_path: Path) -> None:
    cache = tmp_path / "oversize"
    with pytest.raises(ValueError, match="HTTP body exceeds 10 bytes"):
        fetch_to_cache(venue_id="fixture", url=endpoint.url + "/oversize",
                       cache_dir=cache, max_bytes=10, timeout=0.5)
    assert not cache.exists()
    for path in ("/ok", "/error"):
        cache = tmp_path / path.removeprefix("/")
        with pytest.raises(ValueError, match="HTTP body exceeds 10 bytes"):
            fetch_to_cache(venue_id="fixture", url=endpoint.url + path,
                           cache_dir=cache, max_bytes=10)
        assert not cache.exists()
        metadata, body = fetch_to_cache(
            venue_id="fixture", url=endpoint.url + path, cache_dir=cache, max_bytes=11,
        )
        assert body == b"source body"
        assert metadata["status_code"] == (429 if path == "/error" else 200)
        assert metadata["full_byte_length"] == 11
        assert metadata["body_sha256"] == hashlib.sha256(b"source body").hexdigest()
        assert (cache / metadata["body_file"]).read_bytes() == b"source body"


def test_capture_deadline_stops_continuous_body(endpoint: Endpoint, tmp_path: Path) -> None:
    cache = tmp_path / "capture"
    started = time.monotonic()
    with pytest.raises(TimeoutError):
        fetch_to_cache(venue_id="fixture", url=endpoint.url + "/drip", cache_dir=cache,
                       timeout=0.5)
    assert time.monotonic() - started < 2.5
    assert len(endpoint.writes) >= 2
    assert not cache.exists()


def test_capture_never_sends_key_to_redirect(endpoint: Endpoint, tmp_path: Path) -> None:
    metadata, body = fetch_to_cache(
        venue_id="fixture", url=endpoint.url + "/redirect", cache_dir=tmp_path,
        extra_headers={"Authorization": "Bearer synthetic", "X-Api-Key": "synthetic-key"},
    )
    assert metadata["status_code"] == 302
    assert body == b""
    assert endpoint.requests == [("/redirect", "Bearer synthetic", "synthetic-key")]
