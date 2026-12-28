"""Real native-driver boundary tests for locked statement infix declarations."""

from __future__ import annotations

import unicodedata
from pathlib import Path

from pydantic import BaseModel, ConfigDict

from erdos_verifier import lean_gate_cache

_STATEMENT = (
    "namespace Example\n"
    "def op (a b : Nat) : Nat := a + b\n"
    'infixl:65 " ◇ " => Example.op\n'
    "end Example\n"
    "def target : Prop := (1 ◇ 2) = 3\n"
)
_PROOF = "import Statement\ntheorem solved : (1 ◇ 2) = 3 := rfl\n"


class _SymbolRegistry(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)
    unicode_version: str
    ranges: tuple[tuple[int, int], ...]


def test_mixfix_symbol_ranges_match_pinned_unicode_categories() -> None:
    registry = _SymbolRegistry.model_validate_json(
        Path(lean_gate_cache.__file__).with_name("lean_mixfix_symbols.json").read_text(),
    )
    assert registry.unicode_version == unicodedata.unidata_version
    declared = {point for lo, hi in registry.ranges for point in range(lo, hi + 1)}
    expected = {
        point for point in range(0x110000)
        if unicodedata.category(chr(point)) in {"Sm", "So", "Sk", "Sc", "Pd", "Po", "Pc"}
        and point not in {34, 39, 96}
    }
    assert declared == expected
