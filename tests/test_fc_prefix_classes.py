"""Prefix classes that preparation keeps verbatim on both sides of the `rfl` source lock.

Each class below was refused before and is now prepared because `Statement.lean` and
`OrigEquivCheck.lean` carry it exactly as upstream wrote it: `open` of any namespace when the
upstream imports are kept, linter and resource `set_option`s, the `#{...}`/`#(...)`
cardinality notation, and upstream's own `formal_proof using formal_conjectures` metadata.
These cases are static. The kernel check, not the grammar, decides equivalence: the Lean case in
tests/test_fc_source.py::test_local_definition_kernel_equivalence_and_mismatch locks a source
with every class here and shows that a tampered Statement fails the retained replay.
"""

from __future__ import annotations

import pytest

from erdos_verifier.lean_audit import preflight_lean_source
from math_engine.encoders.fc_source import (
    StructuredEquivSpec,
    derive_expected_statement_and_equiv_spec,
)

HEADER = "module\npublic import FormalConjecturesUtil\n@[expose] public section\n"
TARGET = "@[category research open]\ntheorem Target : value = 2 := by sorry\n"
PALOMAR = "set_option linter.style.formal_proof_palomar false in\n"


def _derive(source: str) -> tuple[str | None, StructuredEquivSpec | None, str]:
    return derive_expected_statement_and_equiv_spec(lean_text=source, declaration="Target")


def test_any_namespace_opens_when_upstream_imports_are_kept() -> None:
    statement, equiv, message = _derive(
        HEADER + "open Cardinal EuclideanGeometry\ndef value : Nat := 2\n" + TARGET
    )
    assert statement is not None and equiv is not None, message
    assert equiv.signature_spec is not None
    assert "public import FormalConjecturesUtil" in statement
    assert "public import FormalConjecturesUtil" in equiv.signature_spec.header
    assert "open Cardinal EuclideanGeometry" in statement
    assert "open Cardinal EuclideanGeometry" in "\n".join(equiv.signature_spec.context_commands)
    # Without upstream imports, an open needs the import fc_import_rules pairs with it.
    refused, _, refusal = _derive("open Cardinal\ndef value : Nat := 2\n" + TARGET)
    assert refused is None and "unsupported open namespace(s): ['Cardinal']" in refusal


def test_command_scoped_lines_leave_statement_with_their_stripped_theorem() -> None:
    source = (
        HEADER + "def value : Nat := 2\n" + PALOMAR + "open Cardinal in\n"
        "@[category textbook, AMS 5, formal_proof using formal_conjectures at\n"
        '  "https://example.invalid/proof"]\n'
        "theorem helper : value = 2 := rfl\n" + PALOMAR + TARGET
    )
    statement, equiv, message = _derive(source)
    assert statement is not None and equiv is not None, message
    assert equiv.signature_spec is not None
    assert "helper" not in statement and "open Cardinal in" not in statement
    assert statement.count(PALOMAR.strip()) == 1  # the one before the target stays with it
    assert f"{PALOMAR}open Cardinal in\ntheorem helper : value = 2 := rfl" in "\n".join(
        equiv.signature_spec.context_commands
    )
    assert equiv.signature_spec.decl_prefixes == (
        "set_option linter.style.formal_proof_palomar false",
    )
    assert not preflight_lean_source("Statement.lean", statement).findings


@pytest.mark.parametrize("option", [
    "set_option autoImplicit true\n",
    "set_option pp.all true in\n",
    "set_option linter.unusedVariables 1\n",
    "set_option maxHeartbeats 0 in set_option autoImplicit true\n",
])
def test_options_that_can_change_elaboration_stay_refused(option: str) -> None:
    statement, _, message = _derive(HEADER + option + "def value : Nat := 2\n" + TARGET)
    assert statement is None and "positive whitelist grammar" in message


@pytest.mark.parametrize(("definition", "accepted"), [
    ("def value : Nat := #{i ∈ Finset.range 4 | i % 2 = 0}\n", True),
    ("def value : Nat := #(Finset.range 2)\n", True),
    ("def value : Nat := 2\n  #exit\n", False),
    ("def value : Nat := 2\n  #eval value\n", False),
    ("def value : Nat := #Finset.range 2\n", False),
])
def test_only_cardinality_notation_may_use_a_hash(definition: str, accepted: bool) -> None:
    statement, _, message = _derive(HEADER + "open Finset\n" + definition + TARGET)
    assert (statement is not None) is accepted, message


@pytest.mark.parametrize(("continuation", "accepted"), [
    ("    #{i ∈ Finset.range 3 | 0 < i} ≤ 2 := by\n  sorry\n", True),
    ("    True := by\n  sorry\n  #exit\n", False),
])
def test_a_stripped_theorem_may_continue_with_cardinality_notation(
    continuation: str, accepted: bool,
) -> None:
    stripped = "@[category API, AMS 5]\ntheorem helper :\n" + continuation
    statement, equiv, message = _derive(
        HEADER + "open Finset\n" + stripped + "def value : Nat := 2\n" + TARGET
    )
    assert (statement is not None) is accepted, message
    if equiv is not None:
        assert equiv.signature_spec is not None
        assert "#{i ∈ Finset.range 3 | 0 < i} ≤ 2" in "\n".join(
            equiv.signature_spec.context_commands
        )


def test_lean_identifiers_beyond_ascii_name_local_definitions() -> None:
    statement, equiv, message = _derive(
        HEADER + "noncomputable def δ₀ (k : Nat) : Nat := k + 1\ndef value : Nat := δ₀ 1\n" + TARGET
    )
    assert statement is not None and equiv is not None, message
    assert "noncomputable def δ₀ (k : Nat) : Nat := k + 1" in statement
    refused, _, _ = _derive(HEADER + "def _hidden : Nat := 2\ndef value : Nat := 2\n" + TARGET)
    assert refused is None


def test_prefix_trailing_comments_and_preflight_rejection() -> None:
    """Cover trailing comment trimming on stripped/answer/def blocks and prefix preflight."""
    src_with_comments = (
        HEADER
        + "@[category research open]\n"
        + "theorem sibling : True := by\n"
        + "  sorry\n"
        + "  /-- doc for next decl -/\n"
        + "def answer : Nat := by\n"
        + "  sorry\n"
        + "  -- trailing comment on answer\n"
        + "def value : Nat := 2\n"
        + "  -- trailing comment on def\n"
        + TARGET
    )
    statement, equiv, message = _derive(src_with_comments)
    assert statement is not None and equiv is not None, message
    assert equiv.signature_spec is not None
    assert not any(
        "/-- doc for next decl -/" in cmd for cmd in equiv.signature_spec.context_commands
    )
    assert "-- trailing comment on def" not in statement

    refused, _, ref_msg = _derive(HEADER + "def value : Nat := 2 -- \u200b\n" + TARGET)
    assert refused is None and "static audit" in ref_msg



