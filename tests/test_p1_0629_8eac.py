"""Independent source-meaning regressions for the P1 prefix extractor."""

from __future__ import annotations

import hashlib
from pathlib import Path

from math_engine.catalog.models import CatalogId
from math_engine.encoders import build_verified_formal_conjecture_lock
from tests.fc_fixtures import _proj


def test_qualified_unresolved_answer_cannot_fall_back(tmp_path: Path) -> None:
    source = (
        "import FormalConjecturesUtil\n"
        "namespace Library\ndef answer : Nat := 1\nend Library\n"
        "namespace Outer\nnamespace Library\ndef answer : Nat := sorry\nend Library\n"
        "@[category research open, AMS 5]\n"
        "theorem Target : Library.answer = 1 := by sorry\nend Outer\n"
    )
    problem = _proj(
        "formal_conjectures:Answer.lean::Target",
        catalog_id=CatalogId.FORMAL_CONJECTURES, lean_decl="Target",
        raw_sha=hashlib.sha256(source.encode()).hexdigest(),
    )
    binding, message = build_verified_formal_conjecture_lock(
        problem=problem, lean_text=source, lock_dir=tmp_path / "lock",
        lean_base_dir=Path("/opt/formal-conjectures"), timeout_seconds=150.0,
    )
    assert binding is None, "Removed unresolved Outer.Library.answer silently fell back: " + message
    assert "unresolved_value" in message
