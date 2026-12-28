"""Fail-closed prefix extraction and independent Lean elaboration regressions."""

from __future__ import annotations

import hashlib
from pathlib import Path

import pytest

from erdos_verifier.lean_audit import preflight_lean_source
from math_engine.catalog.models import CatalogId
from math_engine.encoders import (
    StructuredEquivSpec,
    build_verified_formal_conjecture_lock,
    compute_upstream_env_closure_sha256,
    derive_expected_statement_and_equiv_spec,
)
from math_engine.encoders.equiv_replay import replay_source_equivalence_check
from math_engine.encoders.fc_source import (
    UNRESOLVED_VALUE_PREFIX,
    extract_statement_parts,
)
from math_engine.solvers.contracts import MonotonicBudget
from tests.fc_fixtures import _proj

TARGET = "@[category research open]\ntheorem Target : value = 2 := by sorry\n"


@pytest.mark.parametrize("prefix", [
    "def value : Nat := sorry\n",
    "def value : Nat := by admit\n",
    "axiom value : Nat\n",
    "unsafe def value : Nat := 2\n",
    "opaque value : Nat := 2\n",
    "meta def value : Nat := 2\n",
    "local instance : Inhabited Nat := ⟨2⟩\n",
    "def value : Nat := 2 axiom hidden : False\n",
    "def value : Nat := 2\n  opaque hidden : Nat := 3\n",
    "def value : Nat := 2\n  meta def hidden := 3\n",
    "def value : Nat := 2\n  local instance : Inhabited Nat := ⟨2⟩\n",
    "def value : Nat := 2\n  initialize pure ()\n",
    "def value : Nat := by native_decide\n",
    "def value : Nat := by exact 2\n",
    "def value : Nat := sorryAx Nat false\n",
    "def value : Nat\n",
    "namespace _root_\ndef value := 2\n",
    "def FCExtracted := 2\n",
    "variable (value : Nat)\n",
    "section Bound\nvariable (value : Nat)\n",
    "def value : Nat := 2\n  #eval IO.println 3\n",
    "def value : Nat := 2\n  @[simp] theorem hidden : True := by trivial\n",
])
def test_prefix_refusals(prefix: str) -> None:
    statement, equiv, message = derive_expected_statement_and_equiv_spec(
        lean_text=prefix + TARGET, declaration="Target",
    )
    assert statement is None and equiv is None
    assert "Rejected" in message or "audit rejected" in message


def test_comments_strings_and_scope_preservation() -> None:
    source = (
        "import Mathlib.Data.Nat.Basic -- retain import comment\n"
        "section Closed\nopen Nat\nend Closed\n"
        "namespace Outer\nnamespace Inner\n"
        'def text : String := "-- /- axiom sorry -/"\n'
        "def value : Nat := /- outer /- nested -/ -/ 2\n"
        "abbrev aliasValue := value\n"
        "open scoped Classical in\n" + TARGET
    )
    statement, equiv, message = derive_expected_statement_and_equiv_spec(
        lean_text=source, declaration="Target",
    )
    assert statement is not None and equiv is not None and message == "ok"
    assert equiv.signature_spec is not None
    sig_ctx = "\n".join(equiv.signature_spec.context_commands)
    assert "import Mathlib.Data.Nat.Basic -- retain import comment" in statement
    assert "import Mathlib.Data.Nat.Basic -- retain import comment" in equiv.signature_spec.header
    assert 'def text : String := "-- /- axiom sorry -/"' in statement
    assert 'def text : String := "-- /- axiom sorry -/"' in sig_ctx
    assert "section Closed\nopen Nat\nend Closed" in statement
    assert "section Closed\nopen Nat\nend Closed" in sig_ctx
    assert "abbrev aliasValue := value\nopen scoped Classical in" in statement
    assert "abbrev aliasValue := value" in sig_ctx
    assert equiv.signature_spec.decl_prefixes == ("open scoped Classical",)
    assert "FCExtracted.Outer.Inner.canonicalProp" in statement
    assert "end Inner\nend Outer\nend FCExtracted" in statement
    assert not preflight_lean_source("Statement.lean", statement).findings
    # Masking comments must not concatenate an untrusted command into a new identifier.
    assert extract_statement_parts(
        lean_text="def value := sor/- gap -/ry\n" + TARGET, declaration="Target",
    ).statement_source is not None  # Separate tokens; Lean rejects the unknown names.


@pytest.mark.parametrize("source", [
    "def text := \"escaped\\\nline\"\n" + TARGET,
    "@[category research open]\ntheorem Target.variant : True := by sorry\n",
    "@[category research open]\ntheorem target : True := by sorry\n",
    "@[category research open]\ntheorem Target : sorryAx Prop false := by sorry\n",
    "@[category research open]\ntheorem Target : (by exact True) := by sorry\n",
    "@[category research open]\ntheorem Target (/- ( -/ n : Nat) : n = n := by sorry\n",
])
def test_ambiguous_signature_refuses(source: str) -> None:
    statement, equiv, _ = derive_expected_statement_and_equiv_spec(
        lean_text=source, declaration="Target",
    )
    assert statement is None and equiv is None


@pytest.mark.parametrize("name", ["P\nmeta def hidden", "_root_.P", "P := True", "«P»"])
def test_canonical_name_is_data(name: str) -> None:
    statement, equiv, message = derive_expected_statement_and_equiv_spec(
        lean_text=TARGET, declaration="Target", canonical_prop_name=name,
    )
    assert statement is None and equiv is None
    assert "simple identifier" in message


def test_missing_upstream_toolchain_refuses(tmp_path: Path) -> None:
    source = "module\npublic import FormalConjecturesUtil\n" + TARGET
    problem = _proj(
        "formal_conjectures:Synthetic.lean::Target", catalog_id=CatalogId.FORMAL_CONJECTURES,
        lean_decl="Target", raw_sha=hashlib.sha256(source.encode()).hexdigest(),
    )
    upstream = tmp_path / "upstream"
    (upstream / ".lake/build/lib/lean").mkdir(parents=True)
    (upstream / "lake-manifest.json").write_text("{}")
    binding, message = build_verified_formal_conjecture_lock(
        problem=problem, lean_text=source, lock_dir=tmp_path / "lock",
        upstream_env_dir=upstream,
    )
    assert binding is None and "missing toolchain" in message
    assert not (tmp_path / "lock").exists()


def test_same_environment_closure_tracks_imports_with_comments(tmp_path: Path) -> None:
    library = tmp_path / ".lake/packages/synthetic/.lake/build/lib/lean"
    library.mkdir(parents=True)
    olean = library / "Synthetic.olean"
    olean.write_bytes(b"original dependency")
    plain = compute_upstream_env_closure_sha256(
        tmp_path, tmp_path, upstream_imports=("import Synthetic",),
    )
    commented = compute_upstream_env_closure_sha256(
        tmp_path, tmp_path, upstream_imports=("import Synthetic -- retained upstream",),
    )
    assert plain == commented
    olean.write_bytes(b"changed dependency")
    changed = compute_upstream_env_closure_sha256(
        tmp_path, tmp_path, upstream_imports=("import Synthetic -- retained upstream",),
    )
    assert changed != commented


@pytest.mark.parametrize("prefix", [
    "@[simp, category API, AMS 5]\ntheorem h : True := trivial\n",
    "@[instance, category API]\ntheorem h : True := trivial\n",
    "@[AMS 5]\ntheorem h : True := trivial\n",
    "@[category API\ndef value := 2\n",
    "@[category API\n",
    "@[category API [nested]]\ntheorem h : True := trivial\n",
    "@[category API]\n",
    "@[category API]\ndef value : Nat := 2\n",
    "@[category API]\naxiom evil : False\n",
    "@[category API, AMS 5]\ntheorem h : True := trivial\n  axiom evil : False\n",
    "@[category API, AMS 5]\ntheorem h : True\n",
    "@[category API, AMS 5]\ntheorem helper : True := trivial\ndef value := helper\n",
    "def helper.answer : Nat := 1 + sorry\n",
    "def helper.answer : Nat := sorry\n  axiom evil : False\n",
    "def helper.answer : Nat\n  axiom evil : False\n  := sorry\n",
    "def helper.answer : (by exact Nat) := sorry\n",
    "def _fc_u_1 : Nat := 2\n",
])
def test_adversarial_stripped_blocks_and_answer_stubs_refuse(prefix: str) -> None:
    statement, equiv, message = derive_expected_statement_and_equiv_spec(
        lean_text=prefix + TARGET, declaration="Target",
    )
    assert statement is None and equiv is None
    assert "Rejected" in message or "audit rejected" in message


def test_stripped_theorem_dependency_and_scoped_open_isolation() -> None:
    dep_source = (
        "@[category API, AMS 5]\n"
        "theorem helper : True := trivial\n"
        "@[category research open]\n"
        "theorem Target : helper = helper := by sorry\n"
    )
    dep = extract_statement_parts(lean_text=dep_source, declaration="Target")
    assert dep.statement_source is None
    assert "depends on stripped declaration 'helper'" in dep.message

    dot_dep_source = (
        "namespace Demo\n"
        "@[category API, AMS 5]\n"
        "theorem Foo.bar : True := trivial\n"
        "@[category research open]\n"
        "theorem Target (x : Nat) : x.bar = x.bar := by sorry\n"
    )
    dot_dep = extract_statement_parts(lean_text=dot_dep_source, declaration="Target")
    assert dot_dep.statement_source is None
    assert "depends on stripped declaration 'Demo.Foo.bar'" in dot_dep.message

    clean_source = (
        "module\npublic import Mathlib.Data.Nat.Basic\n@[expose] public section\n"
        "section Scratch\n"
        "namespace Alpha.Beta\n"
        "def value : Nat := 2\n"
        "open scoped Classical in\n"
        "@[category API, AMS 5 11,\n"
        '  formal_proof using lean4 at\n    "https://example.invalid/proof"]\n'
        "\n"
        "theorem helper_a : value = 2 := by\n  rfl\n"
        "@[category test] lemma helper_b : value = 2 := rfl\n"
        "open scoped Classical in\n"
        "def sibling.answer : Nat := by\n  sorry\n"
        + TARGET
    )
    stmt, equiv, msg = derive_expected_statement_and_equiv_spec(
        lean_text=clean_source, declaration="Target",
    )
    assert stmt is not None and equiv is not None and msg == "ok"
    assert equiv.signature_spec is not None
    assert "helper_a" not in stmt
    assert "helper_b" not in stmt
    assert "sibling.answer" not in stmt
    assert "open scoped Classical in" not in stmt
    equiv_ctx = "\n".join(equiv.signature_spec.context_commands)
    assert "theorem helper_a : value = 2 := by\n  rfl" in equiv_ctx
    assert "lemma helper_b : value = 2 := rfl" in equiv_ctx
    assert "def sibling.answer : Nat := by\n  sorry" in equiv_ctx
    assert "open scoped Classical in" in equiv_ctx
    assert not preflight_lean_source("Statement.lean", stmt).findings

    # Non-sorry `def *.answer` falls through to the standard transparent term-definition grammar.
    concrete_stmt, concrete_equiv, concrete_msg = derive_expected_statement_and_equiv_spec(
        lean_text="def concrete.answer : Nat := 2\n" + TARGET, declaration="Target",
    )
    assert concrete_stmt is not None and concrete_equiv is not None and concrete_msg == "ok"
    assert "def concrete.answer : Nat := 2" in concrete_stmt


@pytest.mark.parametrize("source", [
    "def erdos_x.answer : Nat := sorry\n@[category research open, question value, AMS 5]\n"
    "theorem Target : erdos_x.answer = 1 := by sorry\n",
    "def erdos_x.answer : Nat := by sorry\n@[category research open, AMS 5]\n"
    "theorem Target : erdos_x.answer = 1 := by sorry\n",
    "def erdos_x.answer : Nat := sorry\ndef proxy : Nat := erdos_x.answer\n"
    "@[category research open, AMS 5]\ntheorem Target : proxy = 1 := by sorry\n",
    "@[category research open]\ntheorem Target : answer(sorry) := by sorry\n",
    "def proxy : Prop := answer(True)\n@[category research open]\n"
    "theorem Target : proxy := by sorry\n",
])
def test_unresolved_value_classification_refuses_lock(source: str) -> None:
    extracted = extract_statement_parts(lean_text=source, declaration="Target")
    assert extracted.statement_source is None
    assert extracted.refusal_kind == "unresolved_value"
    assert extracted.message.startswith(UNRESOLVED_VALUE_PREFIX)


def test_structured_equiv_spec_variants_and_replay_defensive_branches(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Cover StructuredEquivSpec validation, trailing comment split, and equiv_replay failures."""
    import shutil as _shutil

    from pydantic import ValidationError

    from erdos_verifier.lean_frontend_models import SignatureEquivSpec
    from erdos_verifier.lock import compute_sha256, create_statement_lock
    from erdos_verifier.sat_verify import CommandResult
    from math_engine.encoders.equiv_replay import (
        run_structured_equiv_spec,
    )
    from math_engine.encoders.fc_source import _split_orig_context_and_prefixes

    sig_spec = SignatureEquivSpec(header="", signature=": True", canonical_name="canonicalProp")
    with pytest.raises(ValidationError, match="requires signature_spec"):
        StructuredEquivSpec(kind="signature_equiv")
    with pytest.raises(ValidationError, match="forbids upstream_module"):
        StructuredEquivSpec(
            kind="signature_equiv", signature_spec=sig_spec, upstream_module="Upstream"
        )
    with pytest.raises(ValidationError, match=r"must match signature_spec\.canonical_name"):
        StructuredEquivSpec(
            kind="signature_equiv", signature_spec=sig_spec, canonical_name="otherProp"
        )
    with pytest.raises(ValidationError, match="requires upstream_module and declaration"):
        StructuredEquivSpec(kind="original_constant")
    with pytest.raises(ValidationError, match="forbids signature_spec"):
        StructuredEquivSpec(
            kind="original_constant",
            upstream_module="Upstream",
            declaration="orig",
            signature_spec=sig_spec,
        )

    ctx, prefixes = _split_orig_context_and_prefixes(("def a := 1", "-- comment only"))
    assert ctx == ("def a := 1",) and prefixes == ()

    orig_spec = StructuredEquivSpec(
        kind="original_constant", upstream_module="Upstream", declaration="orig"
    )
    ok_orig, detail_orig = run_structured_equiv_spec(
        equiv_spec=orig_spec,
        work_dir=tmp_path,
        lean_path="",
        runner=lambda _cmd: CommandResult(1, "", "kernel rfl failed"),
    )
    assert ok_orig is False and "kernel rfl failed" in detail_orig

    lean_base = tmp_path / "lean_base"
    lean_base.mkdir()
    (lean_base / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
    manifest = lean_base / "lake-manifest.json"
    manifest.write_text('{"version": "1.1.0"}\n', encoding="utf-8")
    stmt_root = tmp_path / "stmt"
    stmt_root.mkdir()
    (stmt_root / "Statement.lean").write_text(
        "def canonicalProp : Prop := True\n", encoding="utf-8"
    )
    lock = create_statement_lock(
        root_dir=stmt_root,
        problem_id="fc:tamper",
        variant="default",
        canonical_module="Statement",
        canonical_prop="canonicalProp",
        lean_toolchain="leanprover/lean4:v4.33.1",
        lake_manifest_sha256=compute_sha256(manifest),
        relative_paths=("Statement.lean",),
        primary_source_url="https://example.invalid/fc",
        primary_source_locator="Statement.lean#canonicalProp",
    )
    real_copy2 = _shutil.copy2

    def _tamper(src: Path, dst: Path) -> Path:
        real_copy2(src, dst)
        if dst.name == "Statement.lean":
            dst.write_text("-- tampered\n", encoding="utf-8")
        return dst

    monkeypatch.setattr(_shutil, "copy2", _tamper)
    ok_rep, timed_out, rep_detail = replay_source_equivalence_check(
        statement_root=stmt_root,
        lock=lock,
        equiv_spec=orig_spec,
        lean_base_dir=lean_base,
        upstream_env_dir=lean_base,
        budget=MonotonicBudget.start(30.0),
        run_cmd=lambda _c: CommandResult(0, "", ""),
    )
    assert ok_rep is False and timed_out is False and "changed during copy" in rep_detail

