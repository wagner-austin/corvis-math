"""Behavioral unit tests for Lean 4 preflight auditing, axiom parsing, and gate cache pinning."""

from __future__ import annotations

import os
import tempfile
from pathlib import Path

import pytest
from pydantic import ValidationError

from erdos_verifier import lean_gate_cache as gate_cache
from erdos_verifier.lean_audit import (
    LeanAuditError,
    parse_axioms_output,
    preflight_lean_source,
    strip_lean_comments_and_strings,
)
from erdos_verifier.lean_syntax_filter import scan_invisible_and_control_chars
from math_engine import lean_source_safety as safety
from math_engine.adapters.lean_constant_audit import collect_campaign_forbidden_constants
from math_engine.campaign_models import CampaignTargetSpec


def test_strip_ignores_comments_nested_blocks_and_strings() -> None:
    source = (
        "-- sorry admit unsafe\n"
        "/- outer /- nested sorry native_decide -/ still comment\n"
        "   implemented_by -/\n"
        'def label : String := "sorry \\"native_decide\\" \\\nunsafe\nadmit"\n'
        "theorem ok : True := trivial\n"
    )
    stripped = strip_lean_comments_and_strings(source)
    assert "sorry" not in stripped
    assert "native_decide" not in stripped
    assert "unsafe" not in stripped
    assert "theorem ok : True := trivial" in stripped
    assert stripped.count("\n") == source.count("\n")
    assert preflight_lean_source("Clean.lean", source).findings == ()


def test_parse_axioms_output_strictness_and_anti_spoofing() -> None:
    clean = parse_axioms_output(
        declaration="_erdos_verifier_target",
        lean_stdout=(
            "ERDOS_SENTINEL_ABCD1234\n"
            "'_erdos_verifier_target' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        ),
        sentinel="ERDOS_SENTINEL_ABCD1234",
    )
    assert clean.passed is True
    assert clean.axioms == ("propext", "Classical.choice", "Quot.sound")
    assert clean.disallowed_axioms == ()

    # Spoofed line BEFORE the sentinel is ignored, real sorryAx AFTER sentinel is caught.
    spoofed_before = parse_axioms_output(
        declaration="_erdos_verifier_target",
        lean_stdout=(
            "'_erdos_verifier_target' does not depend on any axioms\n"
            "ERDOS_SENTINEL_ABCD1234\n"
            "'_erdos_verifier_target' depends on axioms: [propext, sorryAx]\n"
        ),
        sentinel="ERDOS_SENTINEL_ABCD1234",
    )
    assert spoofed_before.passed is False
    assert spoofed_before.disallowed_axioms == ("sorryAx",)

    zero = parse_axioms_output(
        declaration="_erdos_verifier_target",
        lean_stdout="'_erdos_verifier_target' does not depend on any axioms\n",
    )
    assert zero.passed is True
    assert zero.axioms == ()

    with pytest.raises(LeanAuditError, match="Ambiguous"):
        parse_axioms_output(
            declaration="_erdos_verifier_target",
            lean_stdout=(
                "'_erdos_verifier_target' does not depend on any axioms\n"
                "'_erdos_verifier_target' depends on axioms: [propext, sorryAx]\n"
            ),
        )

    with pytest.raises(LeanAuditError, match="Expected verifier sentinel"):
        parse_axioms_output(
            declaration="_erdos_verifier_target",
            lean_stdout="'_erdos_verifier_target' does not depend on any axioms\n",
            sentinel="ERDOS_SENTINEL_MISSING",
        )

    with pytest.raises(LeanAuditError, match="Missing '#print axioms"):
        parse_axioms_output(declaration="_erdos_verifier_target", lean_stdout="no axioms line here")


def test_lean_syntax_filter_char_and_interp_edge_cases() -> None:
    """Cover char-literal escapes, EOF edges, raw strings, and interp `!` in lexical stripper."""
    clean_edges = (
        "def c1 : Char := '\\u{1F600}'\n"
        "def c2 : Char := '\\u0041'\n"
        "def c3 : Char := '\\n'\n"
        "def c4 : Bool := !true && (1 != 2)\n"
        "def c5 : Char := '\\u{12'\n"
        "def c6 : Char := '\\u00'\n"
        "def c7 : Char := '\\z\n"
        "def c8 : Char := 'ab\n"
        "def c_empty := ''\n"
        'def s_hash := s!#"interp {1 + 1} \\"ok\\""#\n'
        'def s_raw := r#"secret_raw "str""#\n'
        'def s_plain := "a\\\nb\\n"\n'
        'def s_interp_esc := s!"hi \\n { {1} }"\n'
        "def s_comment := -- line\n /- outer /- inner -/ -/ 1\n"
        "def g_ok := \u00abok\u00bb\n"
        "def g_open := \u00abunclosed\n"
        "def c9 := '"
    )
    stripped = strip_lean_comments_and_strings(clean_edges)
    assert "secret_raw" not in stripped and "outer" not in stripped and "1 + 1" in stripped
    assert strip_lean_comments_and_strings("def eof_bs := '\\").startswith("def eof_bs")
    assert strip_lean_comments_and_strings('def s := "unclosed\n').startswith("def s")
    assert strip_lean_comments_and_strings('def s := r#"unclosed\n').startswith("def s")
    assert strip_lean_comments_and_strings('def s := s!"unclosed\n').startswith("def s")
    assert strip_lean_comments_and_strings("def c := '\\x41'").strip() == "def c :="
    assert strip_lean_comments_and_strings("def c := '\\x4").startswith("def c")
    assert strip_lean_comments_and_strings("def x := 'a'").strip() == "def x :="
    assert strip_lean_comments_and_strings("def x' := 1").strip() == "def x' := 1"
    for gap in (" ", "\t\n", "/- outer /- inner -/ comment -/", "-- comment\n"):
        source = 'def t := s!' + gap + '"hidden {live_expression}"'
        masked = strip_lean_comments_and_strings(source)
        assert "live_expression" in masked and "hidden" not in masked
        assert len(masked) == len(source) and masked.count("\n") == source.count("\n")
    for tail in ("-- eof", "/- unclosed", "  ", " #", " word"):
        assert strip_lean_comments_and_strings("s!" + tail).startswith("s")
    assert strip_lean_comments_and_strings('def xr := x\u00bbr#"a"#') != ""
    assert strip_lean_comments_and_strings('def r := bar#"a"#').endswith("bar#   #")
    assert scan_invisible_and_control_chars("a\nb\rc\td") == []
    assert scan_invisible_and_control_chars("I\u200bO")[0][0] == "FORBIDDEN_INVISIBLE_CHAR"


def test_b1_synthetic_manifest_target_derivation_and_empty_forbidden_refusal() -> None:
    """Synthetic mathlib_prereg and v3 locks derive target decls; empty model specs refuse."""
    synthetic_locks = (
        (
            {
                "problem_id": "mathlib_prereg:synthetic_alpha_lemma",
                "variant": "Nat.SyntheticAlpha.demo_lemma",
                "primary_source_url": "mathlib://v4.33.1/Mathlib/Data/Nat/SyntheticAlpha.lean",
                "primary_source_locator": (
                    "Mathlib/Data/Nat/SyntheticAlpha.lean#Nat.SyntheticAlpha.demo_lemma@sha256:0000"
                ),
                "canonical_prop": "canonicalProp",
            },
            "Nat.SyntheticAlpha.demo_lemma",
        ),
        (
            {
                "problem_id": "mathlib_prereg_v3:synthetic_beta_lemma",
                "variant": "Nat.SyntheticBeta.demo_lemma",
                "primary_source_url": "mathlib://v4.33.1/Mathlib/Data/Nat/SyntheticBeta.lean",
                "primary_source_locator": (
                    "Mathlib/Data/Nat/SyntheticBeta.lean#Nat.SyntheticBeta.demo_lemma@sha256:1111"
                ),
                "canonical_prop": "canonicalProp",
            },
            "Nat.SyntheticBeta.demo_lemma",
        ),
    )
    for raw_lk, expected_decl in synthetic_locks:
        got_f = collect_campaign_forbidden_constants(
            problem_id=raw_lk["problem_id"],
            excluded_premises=None,
            variant=raw_lk["variant"],
            primary_source_url=raw_lk["primary_source_url"],
            primary_source_locator=raw_lk["primary_source_locator"],
            canonical_prop=raw_lk["canonical_prop"],
        )
        assert got_f == (expected_decl,)

    with pytest.raises(ValidationError, match="non-empty forbidden_constants set"):
        CampaignTargetSpec(
            slug="empty_forb",
            problem_id="non_mathlib_demo",
            variant="calibration",
            statement_summary="P",
            calibration_mode=True,
            canonical_writer_host="worker-a",
            canonical_module="Statement",
            canonical_prop="P",
            statement_relative_paths=("Statement.lean",),
            primary_source_url="https://example.test/s",
            primary_source_locator="L",
            prior_art_query="q",
            proposer_id="model_sketch_proposer",
        )

def test_lean_gate_cache_pinning_rebuild_tamper_and_safety_error_paths(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """Cover pinned toolchain binary checks, fd-verified cache rebuild/tamper, and host safety."""
    monkeypatch.setattr(gate_cache, "_LEAN_BASE_DIR", tmp_path / "missing_base")
    with pytest.raises(gate_cache.LeanParserGateError, match="unavailable"):
        gate_cache.resolve_pinned_lean()

    base = tmp_path / "base"
    base.mkdir()
    monkeypatch.setattr(gate_cache, "_LEAN_BASE_DIR", base)
    monkeypatch.setattr(gate_cache, "_HAMMER_BASE_DIR", tmp_path / "missing_hammer")
    with pytest.raises(gate_cache.LeanParserGateError, match="lean-toolchain"):
        gate_cache.resolve_pinned_lean()

    tc = base / "lean-toolchain"
    tc.write_text("leanprover/lean4:v4.0.0\n", encoding="utf-8")
    with pytest.raises(gate_cache.LeanParserGateError, match="Unpinned lean-toolchain"):
        gate_cache.resolve_pinned_lean()

    tc.write_text(gate_cache.PINNED_LEAN_TOOLCHAIN + "\n", encoding="utf-8")
    fake_dir = tmp_path / "dir_not_file"
    fake_dir.mkdir()
    monkeypatch.setattr(gate_cache, "_PINNED_TOOLCHAIN_LEAN_BIN", fake_dir)
    with pytest.raises(gate_cache.LeanParserGateError, match="missing or symlink"):
        gate_cache.resolve_pinned_lean()

    fake_bin = tmp_path / "lean"
    fake_bin.write_bytes(b"wrong-binary")
    monkeypatch.setattr(gate_cache, "_PINNED_TOOLCHAIN_LEAN_BIN", fake_bin)
    with pytest.raises(gate_cache.LeanParserGateError, match="Unpinned lean"):
        gate_cache.resolve_pinned_lean()

    assert gate_cache.lean_lib_path() == ""
    (base / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
    assert str(base / ".lake" / "build" / "lib" / "lean") == gate_cache.lean_lib_path()

    # open_verified_gate_binary: missing leanc, build fail, cache hit, artifact invalidation, tamper
    fake_bin_dir = tmp_path / "tc" / "bin"
    fake_bin_dir.mkdir(parents=True)
    fake_lean = fake_bin_dir / "lean"
    fake_lean.write_text("#!/bin/sh\nexit 1\n", encoding="utf-8")
    fake_lean.chmod(0o700)
    with pytest.raises(gate_cache.LeanParserGateError, match="C compiler"):
        gate_cache.open_verified_gate_binary(str(fake_lean))
    fake_leanc = fake_bin_dir / "leanc"
    fake_leanc.write_text("#!/bin/sh\nexit 1\n", encoding="utf-8")
    fake_leanc.chmod(0o700)
    with pytest.raises(gate_cache.LeanParserGateError, match="build"):
        gate_cache.open_verified_gate_binary(str(fake_lean))

    ok_tmp = tmp_path / "gate_cache"
    ok_tmp.mkdir()
    monkeypatch.setattr(tempfile, "gettempdir", lambda: str(ok_tmp))
    fake_lean.write_text(
        '#!/bin/sh\nwhile [ "$#" -gt 0 ]; do\n'
        'case "$1" in -c|-o) shift; touch "$1";; esac\nshift\ndone\n',
        encoding="utf-8",
    )
    fake_leanc.write_text(
        '#!/bin/sh\nfor a in "$@"; do last="$a"; done\ntouch "$last"\n',
        encoding="utf-8",
    )
    fd1, built_bin, sysroot = gate_cache.open_verified_gate_binary(str(fake_lean))
    os.close(fd1)
    assert Path(built_bin).is_file() and sysroot == str(tmp_path / "tc")
    fd2, built_bin2, sysroot2 = gate_cache.open_verified_gate_binary(str(fake_lean))
    os.close(fd2)
    assert (built_bin2, sysroot2) == (built_bin, sysroot)

    seen_bins = {built_bin}
    for attr in (
        "_GATE_AST_FILE",
        "_GATE_EMIT_FILE",
        "_FRONTEND_FILE",
        "_GATE_MIXFIX_FILE",
        "_GATE_SYMBOLS_FILE",
        "_GATE_REGISTRY_FILE",
    ):
        original = getattr(gate_cache, attr)
        assert isinstance(original, Path)
        copied = tmp_path / f"changed_{original.name}"
        copied.write_bytes(original.read_bytes() + b"\n")
        with monkeypatch.context() as mp:
            mp.setattr(gate_cache, attr, copied)
            fd_a, changed_bin, _ = gate_cache.open_verified_gate_binary(str(fake_lean))
            os.close(fd_a)
            assert changed_bin not in seen_bins
            seen_bins.add(changed_bin)

    # Tampered binary mode, hash, missing sha256 -> rebuilds cleanly
    Path(built_bin).chmod(0o755)
    fd3, built_bin3, sysroot3 = gate_cache.open_verified_gate_binary(str(fake_lean))
    os.close(fd3)
    assert (built_bin3, sysroot3) == (built_bin, sysroot)
    assert (Path(built_bin).lstat().st_mode & 0o777) == 0o700
    Path(built_bin).write_bytes(b"tampered")
    fd4, built_bin4, sysroot4 = gate_cache.open_verified_gate_binary(str(fake_lean))
    os.close(fd4)
    assert (built_bin4, sysroot4) == (built_bin, sysroot)
    assert Path(built_bin).read_bytes() == b""
    Path(built_bin + ".sha256").unlink()
    fd4b, _, _ = gate_cache.open_verified_gate_binary(str(fake_lean))
    os.close(fd4b)

    # Bad cache_dir mode (0755) or symlink -> refuses reuse and builds in fresh 0700 dir
    cache_dir = Path(built_bin).parent
    cache_dir.chmod(0o755)
    fd5, fresh_bin, _ = gate_cache.open_verified_gate_binary(str(fake_lean))
    os.close(fd5)
    assert Path(fresh_bin).parent != cache_dir
    assert (Path(fresh_bin).parent.lstat().st_mode & 0o777) == 0o700
    cache_dir.chmod(0o700)
    sym_tmp = tmp_path / "sym_cache"
    sym_tmp.mkdir()
    (sym_tmp / f"corvis_lean_gate_{os.getuid()}").symlink_to(cache_dir)
    monkeypatch.setattr(tempfile, "gettempdir", lambda: str(sym_tmp))
    fd6, sym_fresh_bin, _ = gate_cache.open_verified_gate_binary(str(fake_lean))
    os.close(fd6)
    assert Path(sym_fresh_bin).parent != cache_dir
    assert (Path(sym_fresh_bin).parent.lstat().st_mode & 0o777) == 0o700

    monkeypatch.setattr(gate_cache, "_open_verified_cached_bin", lambda *_a: None)
    with pytest.raises(gate_cache.LeanParserGateError, match="Failed to verify rebuilt"):
        gate_cache.open_verified_gate_binary(str(fake_lean))

    # Host-side lean_source_safety guards (imports, single-line prop, invisible chars)
    with pytest.raises(safety.LeanSourceSafetyError, match="newlines"):
        safety.validate_allowed_lean_import("Mathlib\nInit")
    with pytest.raises(safety.LeanSourceSafetyError, match="Invalid"):
        safety.validate_allowed_lean_import("bad_lower")
    with pytest.raises(safety.LeanSourceSafetyError, match="forbidden namespace"):
        safety.validate_allowed_lean_import("Mathlib.Util.AddRelatedDecl")
    with pytest.raises(safety.LeanSourceSafetyError, match="not in allow-list"):
        safety.validate_allowed_lean_import("RoguePkg.Evil")
    with pytest.raises(safety.LeanSourceSafetyError, match="cannot contain comments"):
        safety.validate_single_line_statement_prop("True -- trailing")
    with pytest.raises(safety.LeanSourceSafetyError):
        safety.validate_single_line_statement_prop("   ")
    with pytest.raises(safety.LeanSourceSafetyError):
        safety.validate_single_line_statement_prop("a\nb")
    with pytest.raises(safety.LeanSourceSafetyError):
        safety.validate_single_line_statement_prop("True\u200b")
    assert safety.validate_single_line_statement_prop("True") == "True"
    assert (
        safety.find_forbidden_lean_construct("def x := I\u200bO.println")
        == "FORBIDDEN_INVISIBLE_CHAR"
    )
    assert safety.find_forbidden_lean_construct("theorem t : True := trivial\n") is None
    with pytest.raises(safety.LeanSourceSafetyError):
        safety.validate_untrusted_assembly_source(
            "import Lean\ntheorem t : True := trivial\n", allowed_lemma_modules=frozenset()
        )
    with pytest.raises(safety.LeanSourceSafetyError):
        safety.validate_untrusted_assembly_source(
            "import Statement\ntheorem t : True := trivial\u200b\n",
            allowed_lemma_modules=frozenset(),
        )
    safety.validate_untrusted_assembly_source(
        "import Statement\nimport Mathlib.Tactic\ntheorem t : True := trivial\n",
        allowed_lemma_modules=frozenset(),
    )
