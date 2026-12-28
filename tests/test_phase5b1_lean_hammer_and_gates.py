from __future__ import annotations

import os
from pathlib import Path

import pytest

from math_engine.solvers import write_text_atomic


def test_atomic_write_leaves_existing_sentinel_untouched_on_error(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    sentinel = tmp_path / "sentinel.json"
    orig_bytes = b'{"sentinel":"untouched-v1"}\n'
    sentinel.write_bytes(orig_bytes)

    def _bad_validator(_s: str) -> None:
        raise ValueError("bad payload")

    with pytest.raises(ValueError, match="bad payload"):
        write_text_atomic(sentinel, "{}", validator=_bad_validator)
    assert sentinel.read_bytes() == orig_bytes and list(tmp_path.glob(".*.tmp.*")) == []

    def _boom_replace(_s: Path | str, _d: Path | str) -> None:
        raise OSError("replace fail")

    monkeypatch.setattr(os, "replace", _boom_replace)
    with pytest.raises(OSError, match="replace fail"):
        write_text_atomic(sentinel, '{"new":1}\n')
    assert sentinel.read_bytes() == orig_bytes and list(tmp_path.glob(".*.tmp.*")) == []
