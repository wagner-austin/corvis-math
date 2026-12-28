"""Exhaustive unit tests for Lean AST policy evaluation, config allowlist, and immutables."""

from __future__ import annotations

import hashlib
import inspect
from pathlib import Path

import pytest
from pydantic import ValidationError

from erdos_verifier import lean_frontend, lean_parser_policy
from erdos_verifier.lean_config_allowlist import classify_tactic_config_flag
from erdos_verifier.lean_frontend_models import FrontendRequest
from erdos_verifier.lean_parser_models import (
    ALLOWED_UNTRUSTED_ATTRIBUTES,
    LockedLeanSource,
    ParsedAttr,
    ParsedCommand,
    ParsedConfigFlag,
    ParsedLeanSyntax,
    ParsedTactic,
)
from erdos_verifier.lean_parser_policy import evaluate_parsed_lean_syntax
from erdos_verifier.lean_syntax_payload import WireSyntax
from erdos_verifier.lean_term_allowlist import TERM_KIND_INVENTORY, TermKindInventory


def _cmd(
    *,
    kind: str = "Lean.Parser.Command.declaration",
    decl_kind: str = "Lean.Parser.Command.theorem",
    modifiers: tuple[str, ...] = (),
    attrs: tuple[ParsedAttr, ...] = (),
    tactics: tuple[ParsedTactic, ...] = (),
    all_kinds: tuple[str, ...] = (),
    idents: tuple[str, ...] = (),
    term_kinds: tuple[str, ...] = (),
    mixfix_kinds: tuple[str, ...] = (),
    forbidden_scopes: tuple[str, ...] = (),
    text: str = "",
    set_options: tuple[str, ...] = (),
) -> ParsedLeanSyntax:
    return ParsedLeanSyntax(
        parse_errors=(),
        imports=(),
        commands=(
            ParsedCommand(
                term_kinds=term_kinds,
                kind=kind,
                decl_kind=decl_kind,
                modifiers=modifiers,
                attrs=attrs,
                tactics=tactics,
                all_kinds=all_kinds,
                idents=idents,
                mixfix_kinds=mixfix_kinds,
                forbidden_scopes=forbidden_scopes,
                text=text,
                set_options=set_options,
            ),
        ),
    )


def test_explicit_roles_contracts_and_immutable_verifier_hashes(tmp_path: Path) -> None:
    """Explicit role signatures, locked-source validation, and immutable verifier file tracking."""
    assert frozenset({"simp", "reducible"}) == ALLOWED_UNTRUSTED_ATTRIBUTES
    for entrypoint in (
        evaluate_parsed_lean_syntax,
        lean_frontend.compile_lean_source,
        lean_frontend.NativeFrontendProcess.run,
    ):
        assert inspect.signature(entrypoint).parameters["role"].default is inspect.Parameter.empty

    source = "def target : Prop := True\r\n"
    locked = LockedLeanSource(
        module="Statement", source=source, sha256=hashlib.sha256(source.encode()).hexdigest(),
    )
    assert LockedLeanSource.model_validate_json(locked.model_dump_json()) == locked
    req_src = "import Statement\n"
    request = FrontendRequest(
        request_id="a" * 32,
        module="Proof",
        source=req_src,
        source_sha256=hashlib.sha256(req_src.encode()).hexdigest(),
        role="proof",
        output="/dev/null",
        local_imports=("Statement",),
        operation="advice",
    )
    assert FrontendRequest.model_validate_json(request.model_dump_json()) == request
    with pytest.raises(ValidationError, match="hash mismatch"):
        LockedLeanSource(module="Statement", source=source, sha256="0" * 64)
    with pytest.raises(ValidationError, match="role"):
        FrontendRequest.model_validate_json(
            '{"request_id":"' + "a" * 32 + '","module":"Proof","source":"",'
            '"source_sha256":"' + hashlib.sha256(b"").hexdigest() + '",'
            '"output":"/dev/null","local_imports":[],"operation":"advice"}',
        )

    # TermKindInventory rejects duplicates and extra fields.
    with pytest.raises(ValidationError):
        TermKindInventory.model_validate_json('{"baseline": [], "reviewed": [], "extra": 0}')
    for field, duplicate_items in (
        ("reviewed", (*TERM_KIND_INVENTORY.reviewed, TERM_KIND_INVENTORY.reviewed[0])),
        (
            "percent_tokens",
            (*TERM_KIND_INVENTORY.percent_tokens, TERM_KIND_INVENTORY.percent_tokens[0]),
        ),
        (
            "scoped_review",
            (*TERM_KIND_INVENTORY.scoped_review, TERM_KIND_INVENTORY.scoped_review[0]),
        ),
    ):
        dup = TERM_KIND_INVENTORY.model_copy(update={field: duplicate_items})
        with pytest.raises(ValidationError, match="Duplicate"):
            TermKindInventory.model_validate_json(dup.model_dump_json())


def test_lean_parser_policy_exhaustive_branches(monkeypatch: pytest.MonkeyPatch) -> None:
    """Cover every allow-list, config flag, term/mixfix/scope, and refusal branch."""
    # Term-policy attribute, command, and declaration refusals, plus allowed calc tactic
    term_with_attr = _cmd(
        kind="Lean.Parser.Command.declaration",
        decl_kind="Lean.Parser.Command.definition",
        attrs=(ParsedAttr("Lean.Parser.Attr.simple", "init", "init"),),
    )
    assert evaluate_parsed_lean_syntax(
        term_with_attr, role="proof", policy="term"
    )[0][0] == "FORBIDDEN_ATTRIBUTE"
    assert evaluate_parsed_lean_syntax(
        _cmd(kind="Lean.Parser.Command.check", decl_kind=""), role="proof", policy="term"
    )[0][0] == "FORBIDDEN_COMMAND"
    assert evaluate_parsed_lean_syntax(
        _cmd(kind="Lean.Parser.Command.declaration", decl_kind="Lean.Parser.Command.theorem"),
        role="proof",
        policy="term",
    )[0][0] == "FORBIDDEN_DECLARATION"

    tac_extra = _cmd(tactics=(ParsedTactic("Lean.calcTactic", "calc", ("Lean.calcTactic",)),))
    assert evaluate_parsed_lean_syntax(tac_extra, role="proof", policy="untrusted") == ()

    # Hammer / duper / unknown / custom tactic kinds
    smt_ok = _cmd(tactics=(ParsedTactic("Lean.Parser.Tactic.unknown", "smt", (), "smt [*]"),))
    assert evaluate_parsed_lean_syntax(
        smt_ok, role="proof", policy="untrusted"
    )[0][0] == "FORBIDDEN_TACTIC"
    assert evaluate_parsed_lean_syntax(
        smt_ok, role="proof", policy="untrusted", allow_hammer_tactics=True
    ) == ()

    ham_trust = _cmd(
        tactics=(ParsedTactic("Lean.Parser.Tactic.unknown", "hammer", (), "hammer { smt.trust }"),)
    )
    assert evaluate_parsed_lean_syntax(
        ham_trust, role="proof", policy="core"
    )[0][0] == "FORBIDDEN_SMT_TRUST"
    ham_ok = _cmd(tactics=(ParsedTactic("Lean.Parser.Tactic.unknown", "duper", (), "duper"),))
    assert evaluate_parsed_lean_syntax(
        ham_ok, role="proof", policy="untrusted"
    )[0][0] == "FORBIDDEN_TACTIC"
    assert evaluate_parsed_lean_syntax(ham_ok, role="proof", policy="core") == ()

    unk = _cmd(tactics=(ParsedTactic("Lean.Parser.Tactic.unknown", "mystery", ()),))
    assert evaluate_parsed_lean_syntax(unk, role="proof", policy="core")[0][0] == "FORBIDDEN_TACTIC"
    custom = _cmd(tactics=(ParsedTactic("Evil.customTactic", "evil", ()),))
    assert evaluate_parsed_lean_syntax(
        custom, role="proof", policy="core"
    )[0][0] == "FORBIDDEN_TACTIC"

    # has_do refusal on any tactic kind & benign decide config flag
    tac_do = _cmd(
        tactics=(ParsedTactic("Lean.Parser.Tactic.skip", "skip", (), has_do=True),)
    )
    assert evaluate_parsed_lean_syntax(
        tac_do, role="proof", policy="core"
    )[0][0] == "FORBIDDEN_META_EXEC"
    tac_benign_cfg = _cmd(
        tactics=(
            ParsedTactic(
                "Lean.Parser.Tactic.decide",
                "decide",
                (),
                config_flags=(ParsedConfigFlag("kernel", "ident:true"),),
            ),
        )
    )
    assert evaluate_parsed_lean_syntax(tac_benign_cfg, role="proof", policy="untrusted") == ()

    # Config flag trust + non-literal refusal branches
    for flags, expected_rule in (
        ((ParsedConfigFlag("trust", "ident:true"),), "FORBIDDEN_SMT_TRUST"),
        ((ParsedConfigFlag("maxSteps", "<non_literal>"),), "FORBIDDEN_TACTIC_CONFIG"),
    ):
        syn = _cmd(
            tactics=(ParsedTactic("Lean.Parser.Tactic.simp", "simp", (), config_flags=flags),)
        )
        assert evaluate_parsed_lean_syntax(
            syn, role="proof", policy="untrusted"
        )[0][0] == expected_rule

    # Direct allowlist unit branches
    assert classify_tactic_config_flag(
        "Lean.Parser.Tactic.rfl", "maxSteps", "num", is_smt=False
    ) == ("FORBIDDEN_TACTIC_CONFIG", "tactic_config")
    assert classify_tactic_config_flag(
        "Lean.Parser.Tactic.decide", "native", "ident:false", is_smt=False
    ) is None
    assert classify_tactic_config_flag(
        "Smt.Tactic.smt", "trust", "ident:false", is_smt=True
    ) is None
    assert classify_tactic_config_flag(
        "Smt.Tactic.smt", "native", "ident:true", is_smt=True
    ) == ("FORBIDDEN_SMT_NATIVE", "+native")
    assert classify_tactic_config_flag(
        "Lean.Parser.Tactic.simp", "maxSteps", "num", is_smt=False
    ) is None

    # Benign core instance, unlisted tactic config + meta-syntax, unclosed literal, mixfix/term
    benign_core_inst = _cmd(
        decl_kind="Lean.Parser.Command.instance",
        idents=("Inhabited", "Nat"),
    )
    assert evaluate_parsed_lean_syntax(benign_core_inst, role="proof", policy="core") == ()

    unlisted_tac_cfg = _cmd(
        tactics=(
            ParsedTactic(
                "Lean.Parser.Tactic.tacticRfl",
                "rfl",
                (),
                config_flags=(ParsedConfigFlag("maxSteps", "num"),),
            ),
        ),
        all_kinds=("Custom.Simproc.hook",),
    )
    unlisted_res = evaluate_parsed_lean_syntax(unlisted_tac_cfg, role="proof", policy="untrusted")
    assert {r[0] for r in unlisted_res} == {"FORBIDDEN_TACTIC_CONFIG", "FORBIDDEN_META_SYNTAX"}

    core_unclosed = ParsedLeanSyntax(
        parse_errors=("unterminated string literal",), imports=(), commands=()
    )
    assert evaluate_parsed_lean_syntax(
        core_unclosed, role="proof", policy="core"
    )[0][0] == "FORBIDDEN_UNCLOSED_LITERAL"

    mixfix_err = ParsedLeanSyntax(
        parse_errors=("FORBIDDEN_MIXFIX_ROLE",), imports=(), commands=()
    )
    assert evaluate_parsed_lean_syntax(
        mixfix_err, role="proof", policy="core"
    )[0][0] == "FORBIDDEN_MIXFIX_ROLE"

    # Unreviewed term kind & missing mixfix_kinds refusal
    unreviewed_term = _cmd(term_kinds=("Unreviewed",))
    assert evaluate_parsed_lean_syntax(
        unreviewed_term, role="proof", policy="untrusted"
    )[0][0] == "FORBIDDEN_TERM_SYNTAX"
    admitted_mixfix = _cmd(
        term_kinds=("ErdosVerifier.Mixfix.op",),
        mixfix_kinds=("ErdosVerifier.Mixfix.op",),
    )
    assert evaluate_parsed_lean_syntax(admitted_mixfix, role="statement", policy="core") == ()
    unverified_mixfix = _cmd(term_kinds=("ErdosVerifier.Mixfix.op",), mixfix_kinds=())
    assert evaluate_parsed_lean_syntax(
        unverified_mixfix, role="statement", policy="core"
    )[0][0] == "FORBIDDEN_TERM_SYNTAX"

    # Non-axiom disallowed decl kind, smt.trust set_option, non-unsafe/partial modifier, admit
    struct_decl = _cmd(decl_kind="Lean.Parser.Command.structure")
    assert evaluate_parsed_lean_syntax(
        struct_decl, role="proof", policy="untrusted"
    )[0][0] == "FORBIDDEN_DECLARATION"
    smt_opt = _cmd(kind="Lean.Parser.Command.set_option", text="set_option auto.smt.trust true")
    assert evaluate_parsed_lean_syntax(
        smt_opt, role="proof", policy="core"
    )[0][0] == "FORBIDDEN_SMT_TRUST"
    bad_mod = _cmd(modifiers=("Lean.Parser.Command.meta",))
    assert evaluate_parsed_lean_syntax(
        bad_mod, role="proof", policy="core"
    )[0][0] == "FORBIDDEN_MODIFIER"
    admit_ident = _cmd(decl_kind="Lean.Parser.Command.definition", idents=("Foo.admit",))
    assert evaluate_parsed_lean_syntax(
        admit_ident, role="proof", policy="core"
    )[0][0] == "FORBIDDEN_ADMIT"
    bare_root = _cmd(decl_kind="Lean.Parser.Command.definition", idents=("_root_",))
    assert evaluate_parsed_lean_syntax(bare_root, role="proof", policy="core") == ()

    # Parse errors always refused even under allow_hammer_tactics=True
    for pe in (
        ParsedLeanSyntax(parse_errors=("unexpected token",), imports=(), commands=()),
        ParsedLeanSyntax(parse_errors=("unknown tactic",), imports=(), commands=unk.commands),
    ):
        assert evaluate_parsed_lean_syntax(
            pe, role="proof", policy="untrusted", allow_hammer_tactics=True
        )[0][0] == "FORBIDDEN_PARSE_ERROR"

    # Aesop (add unsafe [h]) allowed ONLY when allow_hammer_tactics=True and no tactic clause
    aesop_prem = _cmd(
        tactics=(
            ParsedTactic(
                "Aesop.Frontend.Parser.aesopTactic",
                "aesop",
                (
                    "Aesop.Frontend.Parser.aesopTactic",
                    "Aesop.Frontend.Parser.«tactic_clause(Add_)»",
                ),
                "aesop (add unsafe [h])",
            ),
        )
    )
    assert evaluate_parsed_lean_syntax(
        aesop_prem, role="proof", policy="untrusted"
    )[0][0] == "FORBIDDEN_TACTIC"
    assert evaluate_parsed_lean_syntax(
        aesop_prem, role="proof", policy="untrusted", allow_hammer_tactics=True
    ) == ()
    aesop_tac_txt = _cmd(
        tactics=(
            ParsedTactic(
                "Aesop.Frontend.Parser.aesopTactic",
                "aesop",
                (
                    "Aesop.Frontend.Parser.aesopTactic",
                    "Aesop.Frontend.Parser.«tactic_clause(Add_)»",
                ),
                "aesop (add safe tactic t)",
            ),
        )
    )
    assert evaluate_parsed_lean_syntax(
        aesop_tac_txt, role="proof", policy="untrusted", allow_hammer_tactics=True
    )[0][0] == "FORBIDDEN_TACTIC"

    # Command-level set_option fallback when set_options tuple is empty
    safe_opt_cmd = _cmd(kind="Lean.Parser.Command.set_option", text="set_option autoImplicit false")
    assert evaluate_parsed_lean_syntax(safe_opt_cmd, role="proof", policy="untrusted") == ()

    # Strict WireSyntax rejects malformed term/scope/mixfix/locked payloads.
    bad_payloads: tuple[dict[str, object], ...] = (
        {
            "parse_errors": [], "imports": [], "header_kinds": [],
            "locked_syntax": None, "commands": [],
        },
        {
            "parse_errors": [], "imports": [], "header_kinds": [],
            "locked_syntax": ["bad"], "commands": [],
        },
        {
            "parse_errors": [], "imports": [], "header_kinds": [], "locked_syntax": [],
            "commands": [{"term_kinds": "bad"}],
        },
        {
            "parse_errors": [], "imports": [], "header_kinds": [], "locked_syntax": [],
            "commands": [{"forbidden_scopes": [1]}],
        },
        {
            "parse_errors": [], "imports": [], "header_kinds": [], "locked_syntax": [],
            "commands": [{"mixfix_kinds": [1]}],
        },
    )
    for bad_payload in bad_payloads:
        with pytest.raises(ValidationError):
            WireSyntax.model_validate(bad_payload)

    # Disconnecting ALLOWED_TERM_KINDS refuses real term kinds (broken-invariant check)
    monkeypatch.setattr(lean_parser_policy, "ALLOWED_TERM_KINDS", frozenset())
    real_norm = _cmd(term_kinds=("«term‖_‖»",))
    assert evaluate_parsed_lean_syntax(
        real_norm, role="proof", policy="core"
    )[0][0] == "FORBIDDEN_TERM_SYNTAX"


def test_signature_policy_and_locked_syntax_branches() -> None:
    """Cover lean_parser_policy signature policy and recursive locked_syntax branches."""
    # Nested locked_syntax recursively audited (line 340)
    bad_locked = _cmd(idents=("Lean.Elab",))
    outer = ParsedLeanSyntax((), (), (), locked_syntax=(bad_locked,))
    assert evaluate_parsed_lean_syntax(outer, role="proof", policy="core")[0][0] == (
        "FORBIDDEN_LEAN_META"
    )
    # Signature policy: set_option (line 198), wrong kind (418), modifier (420), attr (422),
    # allowed+forbidden tactics (423-426), openRenaming (428), local_instance (434).
    sig_bad = _cmd(
        kind="Lean.Parser.Command.declaration",
        decl_kind="",
        modifiers=("noncomputable",),
        attrs=(ParsedAttr("Lean.Parser.Attr.simple", "simp", "simp"),),
        set_options=("autoImplicit false",),
        tactics=(
            ParsedTactic("Lean.Parser.Tactic.tacticRfl", "rfl", ()),
            ParsedTactic("Lean.Parser.Tactic.runTac", "run_tac", ()),
        ),
        all_kinds=("Lean.Parser.Command.openRenaming", "Lean.Parser.Term.letI"),
        idents=("OfNat",),
    )
    rules = {
        hit[0]
        for hit in evaluate_parsed_lean_syntax(sig_bad, role="statement", policy="signature")
    }
    assert {
        "FORBIDDEN_SET_OPTION",
        "FORBIDDEN_COMMAND",
        "FORBIDDEN_MODIFIER",
        "FORBIDDEN_ATTRIBUTE",
        "FORBIDDEN_META_EXEC",
        "FORBIDDEN_INSTANCE",
    } <= rules


def test_approval_session_error_and_sequence_guards() -> None:
    """Cover every defensive branch in ApprovalSession.accept."""
    import hashlib
    import json

    from erdos_verifier.lean_frontend_models import (
        FrontendRequest,
        SignatureEquivRequest,
        signature_equiv_payload_sha256,
    )
    from erdos_verifier.lean_frontend_session import ApprovalSession

    src = "theorem t : True := trivial\n"
    req = FrontendRequest(
        request_id="0" * 32, module="Mod", source=src,
        source_sha256=hashlib.sha256(src.encode()).hexdigest(),
        role="proof", output="/tmp/Mod.olean", local_imports=(),
    )

    def _ev(
        r: FrontendRequest | SignatureEquivRequest, **over: object
    ) -> dict[str, object]:
        base: dict[str, object] = {
            "request_id": r.request_id, "module": r.module,
            "source_sha256": r.source_sha256, "role": r.role, "index": 0,
            "phase": "header", "ast": "hdr",
            "options": {"max_heartbeats": 400000, "async_elaboration": False, "trust_level": 0},
            "command_heartbeats": [], "out_of_budget": False, "diagnostics": [],
            "syntax": {"parse_errors": [], "imports": [], "header_kinds": [],
                       "commands": [], "locked_syntax": []},
        }
        base.update(over)
        return base

    def _empty_cmd() -> dict[str, object]:
        return {
            "kind": "Lean.Parser.Command.declaration", "decl_kind": "Lean.Parser.Command.theorem",
            "modifiers": [], "attrs": [], "tactics": [], "all_kinds": [], "idents": [],
            "term_kinds": [], "mixfix_kinds": [], "forbidden_scopes": [],
            "text": "theorem t : True := trivial", "line": 1, "set_options": [],
            "decl_names": ["t"], "local_binders": [], "has_open_in_config": False,
        }

    # Terminal at index 0 invalid (line 85), changed options (line 53), after completion (line 47)
    s1 = ApprovalSession(req, policy="untrusted", allowed_local_imports=frozenset(),
                         allow_hammer_tactics=False)
    with pytest.raises(ValueError, match="invalid state"):
        s1.accept(json.dumps(_ev(req, phase="done", ast="")))
    s1.accept(json.dumps(_ev(req)))
    with pytest.raises(ValueError, match="fixed compilation options"):
        s1.accept(json.dumps(_ev(
            req, index=1, phase="done", ast="",
            options={"max_heartbeats": 200000, "async_elaboration": False, "trust_level": 0},
        )))
    s1.accept(json.dumps(_ev(req, index=1, phase="done", ast="")))
    with pytest.raises(ValueError, match="after completion"):
        s1.accept(json.dumps(_ev(req, index=1, phase="done", ast="")))

    # Invalid command sequence, parse_errors in approval, empty cmd, header cmd
    s2 = ApprovalSession(req, policy="untrusted", allowed_local_imports=frozenset(),
                         allow_hammer_tactics=False)
    with pytest.raises(ValueError, match="command sequence"):
        s2.accept(json.dumps(_ev(req, ast="")))
    with pytest.raises(ValueError, match="errors or recursive"):
        s2.accept(json.dumps(_ev(req, syntax={
            "parse_errors": ["err"], "imports": [], "header_kinds": [],
            "commands": [], "locked_syntax": [],
        })))
    with pytest.raises(ValueError, match="header contains commands"):
        s2.accept(json.dumps(_ev(req, syntax={
            "parse_errors": [], "imports": [], "header_kinds": [],
            "commands": [_empty_cmd()], "locked_syntax": [],
        })))
    s2.accept(json.dumps(_ev(req)))
    with pytest.raises(ValueError, match="invalid header or empty AST"):
        s2.accept(json.dumps(_ev(req, index=1, phase="command", ast="c")))

    # SignatureEquivRequest signature phase invalid sequence (99) & invalid structure (108)
    sreq = SignatureEquivRequest(
        request_id="0" * 32, module="Sig", header="", context_commands=(), decl_prefixes=(),
        signature=": True", canonical_name="Target", universe_params=(),
        source_sha256=signature_equiv_payload_sha256(
            header="", context_commands=(), decl_prefixes=(), signature=": True",
            canonical_name="Target", universe_params=(),
        ),
        local_imports=(),
    )
    ss = ApprovalSession(sreq, policy="core", allowed_local_imports=frozenset(),
                         allow_hammer_tactics=False)
    ss.accept(json.dumps(_ev(sreq)))
    with pytest.raises(ValueError, match="signature sequence"):
        ss.accept(json.dumps(_ev(sreq, index=1, phase="signature", ast="")))
    with pytest.raises(ValueError, match="errors or invalid structure"):
        ss.accept(json.dumps(_ev(sreq, index=1, phase="signature", ast="sig")))

    # Cross-command FORBIDDEN_INSTANCE refused in both orders (OfNat->letI and letI->OfNat)
    cmd_ofnat = {**_empty_cmd(), "idents": ["OfNat"]}
    cmd_leti = {**_empty_cmd(), "all_kinds": ["Lean.Parser.Term.letI"]}
    for first, second in ((cmd_ofnat, cmd_leti), (cmd_leti, cmd_ofnat)):
        sx = ApprovalSession(
            req, policy="untrusted", allowed_local_imports=frozenset(), allow_hammer_tactics=False
        )
        sx.accept(json.dumps(_ev(req)))
        _, f1 = sx.accept(
            json.dumps(
                _ev(
                    req,
                    index=1,
                    phase="command",
                    ast="c1",
                    syntax={
                        "parse_errors": [],
                        "imports": [],
                        "header_kinds": [],
                        "commands": [first],
                        "locked_syntax": [],
                    },
                )
            )
        )
        assert not f1
        _, f2 = sx.accept(
            json.dumps(
                _ev(
                    req,
                    index=2,
                    phase="command",
                    ast="c2",
                    syntax={
                        "parse_errors": [],
                        "imports": [],
                        "header_kinds": [],
                        "commands": [second],
                        "locked_syntax": [],
                    },
                )
            )
        )
        assert any(rule == "FORBIDDEN_INSTANCE" for rule, _, _, _ in f2)

    # Term-policy session state machine: stray end before def, unclosed namespace, and balanced end
    cmd_ns = {**_empty_cmd(), "kind": "Lean.Parser.Command.namespace", "decl_kind": ""}
    cmd_end = {**_empty_cmd(), "kind": "Lean.Parser.Command.end", "decl_kind": ""}
    cmd_def = {**_empty_cmd(), "decl_kind": "Lean.Parser.Command.definition"}

    def _term_ev(idx: int, cmd: dict[str, object]) -> str:
        return json.dumps(
            _ev(
                req,
                index=idx,
                phase="command",
                ast=f"c{idx}",
                syntax={
                    "parse_errors": [],
                    "imports": [],
                    "header_kinds": [],
                    "commands": [cmd],
                    "locked_syntax": [],
                },
            )
        )

    s_stray = ApprovalSession(
        req, policy="term", allowed_local_imports=frozenset(), allow_hammer_tactics=False
    )
    s_stray.accept(json.dumps(_ev(req)))
    _, f_stray = s_stray.accept(_term_ev(1, cmd_end))
    assert any(rule == "FORBIDDEN_TERM_EXTRA_CMD" for rule, _, _, _ in f_stray)

    s_unclosed = ApprovalSession(
        req, policy="term", allowed_local_imports=frozenset(), allow_hammer_tactics=False
    )
    s_unclosed.accept(json.dumps(_ev(req)))
    assert not s_unclosed.accept(_term_ev(1, cmd_ns))[1]
    assert not s_unclosed.accept(_term_ev(2, cmd_def))[1]
    _, f_unclosed = s_unclosed.accept(
        json.dumps(_ev(req, index=3, phase="done", ast="", command_heartbeats=[1, 1]))
    )
    assert any(rule == "FORBIDDEN_TERM_MISSING_DEF" for rule, _, _, _ in f_unclosed)

    s_ok = ApprovalSession(
        req, policy="term", allowed_local_imports=frozenset(), allow_hammer_tactics=False
    )
    s_ok.accept(json.dumps(_ev(req)))
    assert not s_ok.accept(_term_ev(1, cmd_ns))[1]
    assert not s_ok.accept(_term_ev(2, cmd_def))[1]
    assert not s_ok.accept(_term_ev(3, cmd_end))[1]
    _, f_ok = s_ok.accept(
        json.dumps(_ev(req, index=4, phase="done", ast="", command_heartbeats=[1, 1, 1]))
    )
    assert not f_ok
