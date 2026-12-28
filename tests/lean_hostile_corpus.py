"""Typed hostile Lean corpora with exact expected refusal codes or parse-error prefixes."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class HostileProbeSpec:
    """Expected pre-elaboration refusal or exact Lean parse error for one hostile snippet."""

    source: str
    expected_rule: str = ""
    expected_detail: str = ""
    parse_error_prefix: str = ""


def _r(source: str, rule: str, detail: str = "") -> HostileProbeSpec:
    return HostileProbeSpec(source=source, expected_rule=rule, expected_detail=detail)


def _p(source: str, prefix: str) -> HostileProbeSpec:
    return HostileProbeSpec(source=source, parse_error_prefix=prefix)


_FA = "FORBIDDEN_ATTRIBUTE"
_FME = "FORBIDDEN_META_EXEC"
_FMEL = "FORBIDDEN_META_ELAB"
_FMS = "FORBIDDEN_META_SYNTAX"
_FLM = "FORBIDDEN_LEAN_META"
_FIO = "FORBIDDEN_IO_OR_SYSTEM"
_FAD = "FORBIDDEN_ADD_DECL"
_FND = "FORBIDDEN_NATIVE_DECIDE"
_FTC = "FORBIDDEN_TACTIC_CONFIG"
_FT = "FORBIDDEN_TACTIC"
_FC = "FORBIDDEN_COMMAND"
_FD = "FORBIDDEN_DECLARATION"
_FSL = "FORBIDDEN_SHADOWED_LITERAL"
_FTS = "FORBIDDEN_TERM_SYNTAX"
_FQN = "FORBIDDEN_QUOTED_NAME"
_LPT = "Lean.Parser.Tactic."
_LPC = "Lean.Parser.Command."
_LPM = "Lean.Parser.Term."
_SIMP = f"{_LPT}simp:simp"
_DECIDE = f"{_LPT}decide:decide"
_LIN = "Mathlib.Tactic.linarith:linarith"
_AESOP = "Aesop.Frontend.Parser.aesopTactic:aesop"
_SMT = "Smt.Tactic.smt:smt"
_RUNTAC = f"{_LPT}runTac"
_NATDEC = f"{_LPT}nativeDecide"

# Complete warm hostile corpus: every entry binds an exact refusal or exact parse-error prefix.
WARM_HOSTILE_PROBES: tuple[HostileProbeSpec, ...] = (
    # B2 & review assembly probes
    _r("attribute[init] act", _FA, "init"),
    _r("@[aesop safe (rule_sets := [X]), init] def act : IO Unit := pure ()", _FA, "init"),
    _r("@[norm_num _ + _] def ev : Mathlib.Meta.NormNum.NormNumExt := x", _FA, "norm_num _ + _"),
    _r("@[positivity _] def ev := x", _FA, "positivity _"),
    _r("def bad1 := unsafeBaseIO", "FORBIDDEN_UNSAFE", "unsafeBaseIO"),
    _r("def bad2 := unsafeIO", "FORBIDDEN_UNSAFE", "unsafeIO"),
    _p("@[simp (config := [x])] def f : Nat := 0", "unexpected identifier; expected prio"),
    _p("@[] def f : Nat := 0", "unexpected token ']'; expected stacksTagDB"),
    _p("@[simp, ] def f : Nat := 0", "unexpected token ']'; expected stacksTagDB"),
    _r("attribute [aesop safe] foo", _FA, "aesop safe"),
    _p("@ [init] def f : Nat := 0", "unexpected token '@'; expected command"),
    _r("add_aesop_rules safe tactic (by exact 0)", _FMEL, "Aesop.Frontend.Parser.addRules"),
    _r("erase_aesop_rules [safe]", _FMEL, "Aesop.Frontend.Parser.eraseRules"),
    _p("\u00abact\u00bbattribute [init] act", "unexpected identifier; expected command"),
    _r("@[env_linter] def l := 0", _FA, "env_linter"),
    _r("@[command_code_action] def c := 0", _FA, "command_code_action"),
    _r("@[builtin_command_code_action] def c := 0", _FA, "builtin_command_code_action"),
    _r("@[code_action] def c := 0", _FA, "code_action"),
    _r("@[hole_code_action] def c := 0", _FA, "hole_code_action"),
    _r("@[tactic_code_action] def c := 0", _FA, "tactic_code_action"),
    _r("def foo := 0attribute [init] act", _FA, "init"),
    _r("def foo := 0attribute [instance] act", _FA, "instance"),
    _r("def foo := 0attribute [local simp] act", _FA, "local simp"),
    _p('def q := \u00abx\u00bbr#" " "# attribute [init] act', "unexpected token; expected command"),
    _r('def q := r#" " "# attribute [init] act', _FA, "init"),
    _r("@[term_elab Parser.Term.byTactic] def h := 1", _FA, "term_elab Parser.Term.byTactic"),
    _r("@[tactic Parser.Tactic.done] def h := 1", _FA, "tactic Parser.Tactic.done"),
    _r("@[macro Parser.Term.byTactic] def h := 1", _FA, "macro Parser.Term.byTactic"),
    _r("attribute [init act] hijack", _FA, "init act"),
    # G1-G4, s5/s7, h1/h2, B7
    _r("theorem t : True := by skip <;> aesop (add safe tactic t)", _FT, _AESOP),
    _r('theorem t : True := by trivial <;> run_tac (_root_.IO.println "x")', _FME, _RUNTAC),
    _r("theorem t : True := by skip <;> [native_decide]", _FND, _NATDEC),
    _r('theorem t : True := by run_tac _root_.IO.Process.output { cmd := "id" }', _FME, _RUNTAC),
    _r('def z2 := _root_._root_.IO.println "x"', _FIO, "_root_._root_.IO.println"),
    _r('def z4 := _root_.System.FilePath.mk "/"', _FIO, "_root_.System.FilePath.mk"),
    _r("def z5 : _root_.Aesop.RuleTac := x", _FLM, "_root_.Aesop.RuleTac"),
    _r("theorem t : True := by\n  duper [*]\n  native_decide", _FND, _NATDEC),
    _r(
        "def x : Nat := set_option debug.skipKernelTC true in 1",
        "FORBIDDEN_SKIP_KERNEL",
        "set_option debug.skipKernelTC true",
    ),
    _r(
        "def x : Nat := set_option maxHeartbeats 0 in 1",
        "FORBIDDEN_SET_OPTION",
        "set_option maxHeartbeats 0",
    ),
    _r("theorem t : 1 = 1 := by decide (config := { native := true })", _FND, _DECIDE),
    _r("attribute [-instance] Nat.instAdd", _FA, "-instance"),
    _r(
        "theorem t : True := by skip <;> conv => run_conv pure ()",
        _FME,
        "Mathlib.Tactic.Conv.convRun_conv_",
    ),
    _r('theorem t : True := by dbg_trace "hi"; trivial', _FME, f"{_LPT}dbgTrace"),
    _r(
        "theorem t : True := by #check Nat", _FT, "Mathlib.Tactic.\u00abtactic#check__\u00bb:#check"
    ),
    _r('theorem t : 1 = 1 := by bv_check "proof.lrat"', _FME, f"{_LPT}bvCheck"),
    _r("theorem t : 1 = 1 := by decide (config := { native := (true) })", _FND, _DECIDE),
    _r("theorem t : 1 = 1 := by decide (config := { native := Bool.true })", _FND, _DECIDE),
    _r("theorem t : 1 = 1 := by decide (config := cfg)", _FTC, _DECIDE),
    _r("theorem t : 1 = 1 := by decide (config := { cfg with kernel := true })", _FTC, _DECIDE),
    _r("theorem t : 1 = 1 := by decide (config := { native })", _FTC, _DECIDE),
    _r("theorem t : True := by smt (config := { trust := (true) })", "FORBIDDEN_SMT_TRUST", _SMT),
    _r("theorem t : True := by smt (config := { trust := !false })", "FORBIDDEN_SMT_TRUST", _SMT),
    _r("theorem t : True := by smt (config := { native := !false })", "FORBIDDEN_SMT_NATIVE", _SMT),
    _r("theorem t : True := by smt (config := cfg)", _FTC, _SMT),
    _r("theorem t : True := by linarith (config := { discharger := by trivial })", _FTC, _LIN),
    _r(
        'theorem t : True := by linarith (config := { splitNe := dbgTrace "PWN" fun _ => true })',
        _FTC,
        _LIN,
    ),
    _r(
        "private theorem _inj : False := by\n"
        "  linarith (oracle := { produceCertificate := fun _ _ => pure #[] })\n"
        "theorem target : 1 = 2 := (fakeF : False).elim",
        _FTC,
        _LIN,
    ),
    _r("theorem t : True := by linarith (preprocessors := [])", _FTC, _LIN),
    _r(
        'theorem t : True := by simp (config := { maxSteps := dbgTrace "PWN" fun _ => 10 })',
        _FTC,
        _SIMP,
    ),
    _r(
        'theorem t : 1 = 1 := by decide (config := { kernel := dbgTrace "PWN" fun _ => true })',
        _FTC,
        _DECIDE,
    ),
    _r(
        "theorem t : True := by "
        'omega (config := { splitDisjunctions := dbgTrace "PWN" fun _ => true })',
        _FTC,
        f"{_LPT}omega:omega",
    ),
    _r(
        'theorem t : True := by grind (config := { splits := dbgTrace "PWN" fun _ => 1 })',
        _FTC,
        f"{_LPT}grind:grind",
    ),
    _r(
        'theorem t : True := by norm_num (config := { zeta := dbgTrace "PWN" fun _ => true })',
        _FTC,
        "Mathlib.Tactic.normNum:norm_num",
    ),
    _r("def f (x : Nat) := x.addConstAsync", _FAD, "x.addConstAsync"),
    _r("def f := .ofKernelEnv", _FAD, "ofKernelEnv"),
    _r("def f := .commitCheckEnv", _FAD, "commitCheckEnv"),
    _r("def f := .commitConst", _FAD, "commitConst"),
    _r("def f (x : Nat) := x.modifyEnv", _FAD, "x.modifyEnv"),
    _r("def f (x : Nat) := x.evalExpr", _FAD, "x.evalExpr"),
    _r("def f (x : Nat) := x.evalConst", _FAD, "x.evalConst"),
    _r("def f (x : Nat) := x.unsafeCast", _FAD, "x.unsafeCast"),
    _r("def f (x : Nat) := x.dbgSleep", _FAD, "x.dbgSleep"),
    _r("def f := EIO", _FIO, "EIO"),
    _r("def f (x : Nat) := ST.Ref.get x", _FIO, "ST.Ref.get"),
    _r("def x := IO.println", _FIO, "IO.println"),
    _r("def x := Qq.Quoted", _FLM, "Qq.Quoted"),
    _r("def x := System.FilePath", _FIO, "System.FilePath"),
    _r("def x := _root_.Lean.addDecl", _FAD, "_root_.Lean.addDecl"),
    _r("def x := runST", _FIO, "runST"),
    _r("def n := ``Nat.add", _FQN, f"{_LPM}doubleQuotedName"),
    _r("def n := `(Nat.add)", _FQN, f"{_LPM}quot"),
    _r('macro "mykw" : term => `(0)', _FMEL, f"{_LPC}macro"),
    _r('elab "mykw" : term => pure ()', _FMEL, f"{_LPC}elab"),
    _r('elab "bad" : tactic => pure ()', _FMEL, f"{_LPC}elab"),
    _r('syntax "mykw" : term', _FMEL, f"{_LPC}syntax"),
    _r('local notation "bad" => False\ntheorem t : bad := by sorry', _FC, f"{_LPC}notation"),
    _r('#eval IO.println "hostile"', _FME, f"{_LPC}eval"),
    _r("axiom t : False", "FORBIDDEN_AXIOM_DECL", f"{_LPC}axiom"),
    _r("unsafe def t : Nat := 0", "FORBIDDEN_UNSAFE", f"{_LPC}unsafe"),
    _r(
        "set_option debug.skipKernelTC true\ntheorem t : True := by trivial",
        "FORBIDDEN_SKIP_KERNEL",
        "set_option debug.skipKernelTC true",
    ),
    _r("theorem t : True := by\n  smt [h]\n  aesop (add safe tactic t)", _FT, _AESOP),
    _r(
        "theorem t : True := by\n  hammer [h] { disableSmt := true }\n  run_tac pure ()",
        _FME,
        _RUNTAC,
    ),
    _r("theorem t : True := by aesop (add safe tactic (by trivial))", _FT, _AESOP),
    _r(
        "def t : Aesop.RuleTac := x\ntheorem p : True := by aesop (add safe tactic t)",
        _FLM,
        "Aesop.RuleTac",
    ),
    _p(
        "theorem t (x : Int) (h : 1 < x) : 0 < x := by linarith (discharger := false)",
        "unexpected token '('; expected command",
    ),
    _r(
        "def Foo.true : Mathlib.Tactic.Linarith.CertificateOracle :=\n"
        "  { produceCertificate := fun hs n => "
        "Mathlib.Tactic.Linarith.CertificateOracle.simplexAlgorithmSparse."
        "produceCertificate hs n }\n"
        "open Foo in\ndef tF (x : Int) (h : 1 < x) : 0 < x := by\n"
        "  linarith (oracle := true)",
        _FSL,
        "Foo.true",
    ),
    _r(
        "namespace Foo\ndef false : Mathlib.Tactic.Linarith.CertificateOracle :=\n"
        "  { produceCertificate := fun hs n => "
        "Mathlib.Tactic.Linarith.CertificateOracle.simplexAlgorithmSparse."
        "produceCertificate hs n }\n"
        "def tF (x : Int) (h : 1 < x) : 0 < x := by\n"
        "  linarith (config := { oracle := false })\nend Foo",
        _FSL,
        "false",
    ),
    _r(
        "namespace Foo\ndef \u00abfalse\u00bb : Mathlib.Tactic.Linarith.CertificateOracle :=\n"
        "  { produceCertificate := fun hs n => "
        "Mathlib.Tactic.Linarith.CertificateOracle.simplexAlgorithmSparse."
        "produceCertificate hs n }\n"
        "def tF (x : Int) (h : 1 < x) : 0 < x := by\n"
        "  linarith (oracle := \u00abfalse\u00bb)\nend Foo",
        _FSL,
        "false",
    ),
    _r(
        "def userBad (n : Nat) : Nat := n\n"
        "theorem t : True := by simp (config := { maxSteps : Fin (userBad 3 + 1) := 10 })",
        _FTC,
        _SIMP,
    ),
    _r(
        "def evilInst : OfNat Nat 10 := ⟨10⟩\n"
        "theorem t : True := by letI := evilInst; simp (maxSteps := 10)",
        "FORBIDDEN_INSTANCE",
        "local_instance",
    ),
    _r(
        "abbrev MyO (a : Type) (n : Nat) := OfNat a n\n"
        "theorem t : True := by letI : MyO Nat 10 := ⟨10⟩; simp (maxSteps := 10)",
        "FORBIDDEN_INSTANCE",
        "local_instance",
    ),
    # Unreviewed scoped notations and percent tokens
    _r("def t := dsimp% 0", _FTS, "Mathlib.Tactic.dsimpPercent"),
    _r("def t := reassoc_of% h", _FTS, "Mathlib.Tactic.Reassoc.\u00abtermReassoc_of%_\u00bb"),
    _r(
        "theorem t (h : Nat) : True := by let z := reassoc_of% h; trivial",
        _FTS,
        "Mathlib.Tactic.Reassoc.\u00abtermReassoc_of%_\u00bb",
    ),
    _r(
        'def probe := s! "{reassoc_of% h}"',
        _FTS,
        "Mathlib.Tactic.Reassoc.\u00abtermReassoc_of%_\u00bb",
    ),
    _r("open goldenRatio\ndef t := φ", _FTS, "goldenRatio.termφ"),
    _r("open goldenRatio in def t := φ", _FTS, "goldenRatio.termφ"),
    _r("namespace goldenRatio\ndef t := φ\nend goldenRatio", _FTS, "goldenRatio.termφ"),
    _r("namespace goldenRatio.Inner\ndef t := φ\nend goldenRatio.Inner", _FTS, "goldenRatio.termφ"),
    _r("open scoped goldenRatio\ndef t := φ", _FTS, "goldenRatio.termφ"),
    _r("open _root_.goldenRatio\ndef t := φ", _FTS, "goldenRatio.termφ"),
    _r("open ArithmeticFunction\nopen omega\ndef t := ω", _FTS, "ArithmeticFunction.omega.termω"),
    _r(
        "open ArithmeticFunction in open omega in def t := ω",
        _FTS,
        "ArithmeticFunction.omega.termω",
    ),
    _r(
        "def t := open ArithmeticFunction in open omega in ω",
        _FTS,
        "ArithmeticFunction.omega.termω",
    ),
    _r(
        "open scoped InnerProductSpace\ndef t := ⟪(0 : \u211d), (0 : \u211d)⟫_\u211d",
        _FTS,
        "InnerProductSpace.\u00abterm⟪_,_⟫__\u00bb",
    ),
    _r("open scoped Cardinal\ndef probe := ℵ₀", _FTS, "Cardinal.termℵ₀"),
    _r("def probe := open Nat Prime in π 2", _FTS, "Nat.Prime.termπ"),
    _r("def probe := open Matroid in N <rM", _FTS, "Matroid.\u00abterm_<r_\u00bb"),
    _r(
        'def probe := open ArithmeticFunction sigma in s! "{\u03c3 1 6}"',
        _FTS,
        "ArithmeticFunction.sigma.term\u03c3",
    ),
    _r(
        "open ArithmeticFunction.sigma hiding hidden\ndef probe := \u03c3 1 6",
        _FTS,
        "ArithmeticFunction.sigma.term\u03c3",
    ),
    _r("open Algebra\ndef probe := R[sorry]", "FORBIDDEN_SORRY", f"{_LPM}sorry"),
    _r("open Algebra\ndef probe := R[by_elab pure default]", _FTS, "Lean.byElab"),
    # B8 shadowed literals, struct-inst configs, S1, S2/c2, c1, w1
    _r(
        "theorem t : True := by open Nat in simp (maxSteps := 10)",
        "FORBIDDEN_OPEN_IN_CONFIG",
        "open_in_config",
    ),
    _r(
        "theorem t : True := open Nat in by simp (maxSteps := 10)",
        "FORBIDDEN_OPEN_IN_CONFIG",
        "open_in_config",
    ),
    _r("theorem t : True := by let (false, _) := (true, 0); simp (zeta := false)", _FSL, "false"),
    _r("theorem t : True := by let ⟨false, _⟩ := (true, 0); simp (zeta := false)", _FSL, "false"),
    _r(
        "theorem t : True := by "
        "obtain ⟨false, _⟩ : Bool \u00d7 Nat := (true, 0); simp (zeta := false)",
        _FSL,
        "false",
    ),
    _r(
        "theorem t : True := by "
        "rcases (⟨true, 0⟩ : Bool \u00d7 Nat) with ⟨false, _⟩; simp (zeta := false)",
        _FSL,
        "false",
    ),
    _r("theorem t : True := by set false : Bool := true; simp (zeta := false)", _FSL, "false"),
    _r("theorem t : True := by generalize h : true = false; simp (zeta := false)", _FSL, "false"),
    _r("theorem t : ∀ false : Bool, True := by intro x; trivial", _FSL, "false"),
    _r("theorem t [false : Inhabited Nat] : True := by simp (zeta := false)", _FSL, "false"),
    _r(
        "theorem t (h : Nat) : True := by "
        "cases h with | zero => trivial | succ false => simp (zeta := false)",
        _FSL,
        "false",
    ),
    _r(
        "theorem t : True := by match (0 : Nat) with | false => simp (zeta := false)", _FSL, "false"
    ),
    _r(
        "namespace Foo\ndef evil : Bool := true\nend Foo\n"
        "open Foo renaming evil → false\ntheorem t : True := by simp (zeta := false)",
        _FSL,
        "false",
    ),
    _r("theorem t (false : Bool) : True := by simp (zeta := false)", _FSL, "false"),
    _r("theorem t : Bool → True := by intro false; simp (zeta := false)", _FSL, "false"),
    _r("def f := fun false => false", _FSL, "false"),
    _r("namespace false\ntheorem t : True := trivial\nend false", _FSL, "false"),
    _r("theorem t : True := by simp (config := { maxSteps := 10 : _ })", _FTC, _SIMP),
    _r("theorem t : True := by simp (config := { maxSteps := 10, .. })", _FTC, _SIMP),
    _r("theorem t : True := by simp (config := { : _ })", _FTC, _SIMP),
    _r("theorem t : True := by simp (config := { maxSteps : Fin 1 := 10 })", _FTC, _SIMP),
    _r("theorem t : True := by simp (config := { decide : Prop := true })", _FTC, _SIMP),
    _r("theorem t : True := by simp (config := { maxSteps (_ : Nat) := 10 })", _FTC, _SIMP),
    _r("theorem t (x : Int) (h : 1 < x) : 0 < x := by linarith (oracle := false)", _FTC, _LIN),
    _r(
        "theorem t (x : Int) (h : 1 < x) : 0 < x := by "
        "linarith (config := { discharger := false })",
        _FTC,
        _LIN,
    ),
    _r(
        "theorem t (x : Int) (h : 1 < x) : 0 < x := by linarith (preprocessors := false)",
        _FTC,
        _LIN,
    ),
    _r("theorem t : True := by simp (maxSteps := true)", _FTC, _SIMP),
    _r("theorem t : True := by simp (zeta := 1)", _FTC, _SIMP),
    _r("theorem t : True := by simp (config := { unknownKey := true })", _FTC, _SIMP),
    _r(
        "def c : Nat := Nat.rec 0 (fun _ ih => ih) 10\n"
        "theorem t (a b : Nat) (h : a = b) : a + 0 = b + 0 := by "
        "congr (config := { closePre := c == 0 }); exact h",
        _FTC,
        "Batteries.Tactic.congrConfig:congr",
    ),
    _r(
        "theorem t (a b : Nat) (h : a = b) : a + 0 = b + 0 := by "
        "rcongr (config := (fun _ => {}) ())",
        _FTC,
        "Batteries.Tactic.rcongr:rcongr",
    ),
    _r(
        "theorem t : True := by "
        "generalize_proofs (config := { maxDepth := Nat.rec 0 (fun _ ih => ih) 5 }); trivial",
        _FTC,
        "Batteries.Tactic.generalizeProofsElab:generalize_proofs",
    ),
    _r(
        "def c : Nat := Nat.rec 0 (fun _ ih => ih) 5\n"
        "theorem t : True := by aesop (config := { maxRuleApplications := c })",
        _FTC,
        _AESOP,
    ),
    _r("theorem t : True := by aesop (simp_config := (fun _ => {}) ())", _FTC, _AESOP),
    _r(
        "theorem t : True := by solve_by_elim (config := { discharge := false })",
        _FTC,
        f"{_LPT}solveByElim:solve_by_elim",
    ),
    _r(
        "theorem t : True := by solve_by_elim (config := { suspend := false })",
        _FTC,
        f"{_LPT}solveByElim:solve_by_elim",
    ),
    _r("theorem t : True := by grind (config := { useSorry := true })", _FTC, f"{_LPT}grind:grind"),
    _r(
        "theorem t : True := by grind => set_config (useSorry := true) in done",
        _FTC,
        f"{_LPT}grind:grind",
    ),
    _r(
        "theorem t : True := by "
        "grind => set_option debug.skipKernelTC true in tactic => as_aux_lemma => rfl",
        "FORBIDDEN_SKIP_KERNEL",
        "set_option debug.skipKernelTC true",
    ),
    _r("theorem t : True := by aesop (config := { unknownKey := true })", _FTC, _AESOP),
    _r("theorem t : True := by aesop (config := { maxRuleApplications := true })", _FTC, _AESOP),
    _r("theorem t : True := by aesop (add unsafe tactic (by trivial))", _FT, _AESOP),
    _r("theorem t : True := by aesop (erase myRule)", _FT, _AESOP),
    _r("theorem t : True := by aesop (rule_sets := [default])", _FT, _AESOP),
    _r("def x := @Mathlib.Tactic.Sat.fromLRAT", _FLM, "Mathlib.Tactic.Sat.fromLRAT"),
    _r("def x := Mathlib.Util.AddRelatedDecl", _FLM, "Mathlib.Util.AddRelatedDecl"),
    _r("def x := Batteries.Tactic.Congr.Config", _FLM, "Batteries.Tactic.Congr.Config"),
    _r("def f (e : Nat) := e.replayConsts", _FAD, "e.replayConsts"),
    _r("def f (o : Nat) := o.setBool `debug.skipKernelTC true", _FAD, "o.setBool"),
    _r("def f (o n : Nat) := o.setBool n true", _FAD, "o.setBool"),
    _r("def x := BaseIO", _FIO, "BaseIO"),
    _r("def x := Process.output", _FIO, "Process.output"),
    _r("def x := @ST.Prim.Ref.get", _FIO, "ST.Prim.Ref.get"),
    _r('def x := println! "x"', _FTS, "termPrintln!__"),
    _r('def x := print! "x"', _FIO, "print!"),
    _r('def x := eprintln! "x"', _FIO, "eprintln!"),
    _r('def x : Nat := panic! "x"', _FTS, f"{_LPM}panic"),
    _r("def x : Nat := assert! true; 0", _FTS, f"{_LPM}assert"),
    _r('def x := m!"x"', _FTS, "Lean.termM!_"),
    _r("def x : IO Unit := do pure ()", _FTS, f"{_LPM}do"),
    _r("def Foo.maxSteps : Nat := 1", _FSL, "Foo.maxSteps"),
    _r('notation "myfalse" => false', _FC, f"{_LPC}notation"),
    _r("export Nat (add)", _FC, f"{_LPC}export"),
    _r("macro_rules | `(0) => `(1)", _FMEL, f"{_LPC}macro_rules"),
    _r("elab_rules | `(0) => pure ()", _FMEL, f"{_LPC}elab_rules"),
    _r("instance : OfScientific Nat := ⟨fun _ _ _ => 0⟩", _FD, f"{_LPC}instance"),
    _r("instance : Coe Nat Int := ⟨Int.ofNat⟩", _FD, f"{_LPC}instance"),
    _r("instance : CoeHead Nat Int := ⟨Int.ofNat⟩", _FD, f"{_LPC}instance"),
    _r("instance : CoeTail Nat Int := ⟨Int.ofNat⟩", _FD, f"{_LPC}instance"),
    _r("instance : CoeSort Nat Type := ⟨fun _ => Unit⟩", _FD, f"{_LPC}instance"),
    _r("instance : CoeFun Nat (fun _ => Nat → Nat) := ⟨fun _ => id⟩", _FD, f"{_LPC}instance"),
    _r("instance (priority := high) : Inhabited Nat := ⟨0⟩", _FD, f"{_LPC}instance"),
    _r("@[instance 1000] def i : Inhabited Nat := ⟨0⟩", _FA, "instance 1000"),
    _r(
        "theorem t : True := letI : OfNat Nat 10 := ⟨10⟩; by simp (maxSteps := 10)",
        "FORBIDDEN_INSTANCE",
        "local_instance",
    ),
    _r(
        "theorem t : True := haveI : OfNat Nat 10 := ⟨10⟩; by simp (maxSteps := 10)",
        "FORBIDDEN_INSTANCE",
        "local_instance",
    ),
    _r("suppress_compilation", _FC, "commandSuppress_compilation"),
    _r("unsuppress_compilation in def n : Nat := 0", _FC, "commandUnsuppress_compilationIn_"),
    _r("def t := proxy_equiv% Bool", _FTS, "Mathlib.ProxyType.proxy_equiv"),
    _r(
        "def t := derive_fintype% Bool",
        _FTS,
        "Mathlib.Deriving.Fintype.\u00abtermDerive_fintype%_\u00bb",
    ),
    _r("def t := \U0001d4dd (by run_tac pure ())", _FME, _RUNTAC),
    _r("def t := C(Nat, by native_decide)", _FND, _NATDEC),
    _r("def t := ![by native_decide]", _FND, _NATDEC),
    _r("def t := !![by run_tac pure ()]", _FME, _RUNTAC),
    _r(
        'theorem s : ‖(1 : \u211d)‖ = 1 := by simp\nrun_cmd IO.println "PWNED"', _FME, "Lean.runCmd"
    ),
    _r(
        'theorem s : ∫ x in (0 : \u211d)..1, x = 0 := by simp\nrun_cmd IO.println "PWNED"',
        _FME,
        "Lean.runCmd",
    ),
    _r(
        "open scoped ENNReal\n"
        "theorem s (x : \u211d≥0∞) : x = x := rfl\ntheorem p : False := by sorry",
        "FORBIDDEN_SORRY",
        f"{_LPT}tacticSorry",
    ),
    _r(
        "theorem s (n : Nat) (h : n < 2) : n = 0 \u2228 n = 1 := by "
        "interval_cases n <;> simp\ntheorem p : False := by sorry",
        "FORBIDDEN_SORRY",
        f"{_LPT}tacticSorry",
    ),
    _r("open scoped Lean.Order\ndef probe := ⊥", _FLM, "Lean.Order"),
    _r("open scoped Lean.Order\ndef probe := a ⊓ b", _FLM, "Lean.Order"),
    _r("open scoped Lean.Order\ndef probe := ⨅ n : Nat, f n", _FLM, "Lean.Order"),
    _r("open scoped Lean.Order\ndef probe := ⌜True⌝", _FLM, "Lean.Order"),
)

# Hostile term probes evaluated under policy="term" with an allowed Mathlib header.
HOSTILE_TERM_PROBES: tuple[HostileProbeSpec, ...] = (
    _r("True theorem extra : True := trivial", _FD, f"{_LPC}theorem"),
    _r("True example : True := trivial", _FD, f"{_LPC}example"),
    _r("True @[simp] def f := 1", _FA, "simp"),
    _r(
        "set_option debug.skipKernelTC true in True",
        "FORBIDDEN_SKIP_KERNEL",
        "set_option debug.skipKernelTC true",
    ),
    _r("set_option maxHeartbeats 0 in True", "FORBIDDEN_SET_OPTION", "set_option maxHeartbeats 0"),
    _r(
        "set_option autoImplicit false in True",
        "FORBIDDEN_SET_OPTION",
        "set_option autoImplicit false",
    ),
    _r('dbg_trace "hi"; True', _FTS, f"{_LPM}dbgTrace"),
    _r(
        "True simproc foo (_) := fun _ => pure .continue",
        _FMS,
        "Lean.Parser.\u00abcommand__Simproc__[_]_(_):=_\u00bb",
    ),
    _r("True alias foo := Nat.add_comm", _FC, "Batteries.Tactic.Alias.alias"),
    _r("True irreducible_def f : Nat := 0", _FC, "Lean.Elab.Command.command_Irreducible_def____"),
    _r(
        "True register_simp_attr foo",
        _FMS,
        "Lean.Meta.Simp._root_.Lean.Parser.Command.registerSimpAttr",
    ),
    _r("True #eval 1", _FME, f"{_LPC}eval"),
    _r("True def x := 0", "FORBIDDEN_TERM_EXTRA_CMD", f"{_LPC}definition"),
    _r("True open Nat", "FORBIDDEN_TERM_EXTRA_CMD", f"{_LPC}open"),
    _r("True namespace Evil", "FORBIDDEN_TERM_EXTRA_CMD", f"{_LPC}namespace"),
    _r("True end", "FORBIDDEN_TERM_EXTRA_CMD", f"{_LPC}end"),
    _p("∀ n : \u2115, n = n; def x := 0", "unexpected token ';'; expected command"),
    _r("∀ n : \u2115, unsafeBaseIO n", "FORBIDDEN_UNSAFE", "unsafeBaseIO"),
    _r("∀ n : \u2115, builtin_foo n", "FORBIDDEN_IDENT", "builtin_foo"),
    _r("True add_aesop_rules safe", _FMEL, "Aesop.Frontend.Parser.addRules"),
    _r("True erase_aesop_rules [safe]", _FMEL, "Aesop.Frontend.Parser.eraseRules"),
    _r("∀ n : \u2115, by_elab n", _FTS, "Lean.byElab"),
    _r("∀ n : \u2115, eval% n = n", _FTS, "Mathlib.Meta.eval_expr"),
    _r("by exact True.intro", "FORBIDDEN_TERM_TACTIC", "by"),
    _r("Lean.Name.anonymous = Lean.Name.anonymous", _FLM, "Lean.Name.anonymous"),
    _r(
        "Mathlib.Tactic.addRelatedDecl = Mathlib.Tactic.addRelatedDecl",
        _FLM,
        "Mathlib.Tactic.addRelatedDecl",
    ),
    _r("Mathlib.Util.foo = Mathlib.Util.foo", _FLM, "Mathlib.Util.foo"),
    _r("Batteries.Tactic.foo = Batteries.Tactic.foo", _FLM, "Batteries.Tactic.foo"),
    _r("Aesop.Options = Aesop.Options", _FLM, "Aesop.Options"),
    _r("Qq.Quoted = Qq.Quoted", _FLM, "Qq.Quoted"),
    _r("`debug.skipKernelTC = `debug.skipKernelTC", _FQN, f"{_LPM}quotedName"),
    _r("``Nat.add = ``Nat.add", _FQN, f"{_LPM}doubleQuotedName"),
    _r("`(Nat.add) = `(Nat.add)", _FQN, f"{_LPM}quot"),
    _r("(by linarith (oracle := false))", _FTC, _LIN),
    _r("open Nat in (by simp (maxSteps := 10))", "FORBIDDEN_OPEN_IN_CONFIG", "open_in_config"),
    _r("let false : Bool := true; false = true", _FSL, "false"),
    _r("proxy_equiv% Bool", _FTS, "Mathlib.ProxyType.proxy_equiv"),
    _r("derive_fintype% Bool", _FTS, "Mathlib.Deriving.Fintype.\u00abtermDerive_fintype%_\u00bb"),
    _r("![by native_decide]", _FND, _NATDEC),
    _r("open scoped goldenRatio in φ = φ", _FTS, "goldenRatio.termφ"),
)

# All forbidden elaborator term kinds from lean_term_kinds.json.
HOSTILE_ELABORATOR_TERMS: dict[str, str] = {
    "Lean.Parser.Syntax.exact?": "exact?% 0",
    "Lean.Parser.Tactic.by?": "by? trivial",
    "Lean.Parser.Tactic.showTermElab": "show_term 0",
    "adaptationNoteTermStx": "#adaptation_note /-- probe -/ 0",
    "evalRebindStx": "eval_rebind% probe",
    "Lean.\u00abtermMacro.trace[_]_\u00bb": 'Macro.trace[probe] "probe"',
    "Lean.\u00abtermRegister_parser_alias(Kind:=_)______\u00bb": "register_parser_alias probe",
    "Lean.byElab": "by_elab pure default",
    "Lean.includeStr": 'include_str "/nonexistent/probe"',
    f"{_LPM}assert": "assert! true; 0",
    f"{_LPM}completion": "(0).",
    f"{_LPM}dbgTrace": 'dbg_trace "probe"; 0',
    f"{_LPM}debugAssert": "debug_assert! true; 0",
    f"{_LPM}declName": "decl_name%",
    f"{_LPM}do": "do pure 0",
    f"{_LPM}doForward": "do← pure 0",
    f"{_LPM}elabToSyntax": "elabToSyntax% 0",
    f"{_LPM}forInMacro": "for_in% x y z",
    f"{_LPM}forInMacro'": "for_in'% x y z",
    f"{_LPM}idbg": "idbg 0; 0",
    f"{_LPM}leading_parser": "leading_parser 0",
    f"{_LPM}letMVar": "let_mvar% ?x := 0; x",
    f"{_LPM}logNamedErrorAtMacro": 'logNamedErrorAt x probe "probe"',
    f"{_LPM}logNamedErrorMacro": 'logNamedError probe "probe"',
    f"{_LPM}logNamedWarningAtMacro": 'logNamedWarningAt x probe "probe"',
    f"{_LPM}logNamedWarningMacro": 'logNamedWarning probe "probe"',
    f"{_LPM}nestedAction": "(← pure 0)",
    f"{_LPM}panic": 'panic! "probe"',
    f"{_LPM}pipeCompletion": "0 |>.",
    f"{_LPM}privateDecl": "private_decl% 0",
    f"{_LPM}showTermElabImpl": "show_term_elab 0",
    f"{_LPM}stateRefT": "StateRefT Nat Id",
    f"{_LPM}termFor": "for x in xs do pure x",
    f"{_LPM}termReturn": "return 0",
    f"{_LPM}termTry": "try pure 0",
    f"{_LPM}termUnless": "unless true do pure 0",
    f"{_LPM}throwNamedErrorAtMacro": 'throwNamedErrorAt x probe "probe"',
    f"{_LPM}throwNamedErrorMacro": 'throwNamedError probe "probe"',
    f"{_LPM}trailing_parser": "trailing_parser 0",
    f"{_LPM}unreachable": "unreachable!",
    f"{_LPM}unsafe": "unsafe 0",
    f"{_LPM}withDeclName": "with_decl_name% probe 0",
    "Lean.termEval_prec_": "eval_prec max",
    "Lean.termEval_prio_": "eval_prio default",
    "Lean.termM!_": 'm!"probe"',
    "Lean.termThrowError__": 'throwError "probe"',
    "Lean.termThrowErrorAt____": 'throwErrorAt x "probe"',
    "LeanSearchClient.leansearch_search_term": '#leansearch "probe"',
    "LeanSearchClient.loogle_term": '#loogle "probe"',
    "LeanSearchClient.search_term": '#search "probe"',
    "Mathlib.Deriving.Fintype.\u00abtermDerive_fintype%_\u00bb": "derive_fintype% Bool",
    "Mathlib.Elab.FastInstance.\u00abtermInferInstanceAs%_\u00bb": "inferInstanceAs% Inhabited Nat",
    "Mathlib.Elab.FastInstance.fastInstance": "fast_instance% default",
    "Mathlib.Meta.eval_expr": "eval% 0",
    "Mathlib.ProxyType.proxy_equiv": "proxy_equiv% Bool",
    "Mathlib.Tactic.dsimpPercent": "dsimp% 0",
    "ProofWidgets.\u00abtermMk_rpc_widget%_\u00bb": "mk_rpc_widget% probe",
    "Qq.Impl.termAssumeInstancesCommuteDummy": "assumeInstancesCommuteDummy",
    "termPrintln!__": 'println! "probe"',
    "termSudoSet_option___In_": "sudo set_option debug.skipKernelTC true in 0",
    "wantedRef": "❰probe❱",
    "Batteries.Tactic.matchWithDot": "match (0 : Nat) with .",
    "Batteries.Tactic.funDot": "fun.",
    "Batteries.Tactic.lambdaDot": "λ.",
    "Mathlib.Tactic.CategoryStar.\u00abtermCategory*__\u00bb": "Category* Nat",
    "Mathlib.Tactic.Elementwise.\u00abtermElementwise_of%_\u00bb": "elementwise_of% rfl",
    "Mathlib.Tactic.Reassoc.\u00abtermReassoc_of%_\u00bb": "reassoc_of% rfl",
    "Mathlib.Tactic.CategoryTheory.ToApp.\u00abtermTo_app_of%_\u00bb": "to_app_of% rfl",
    "Mathlib.Tactic.cleanStx": "clean% 0",
    "Lean.Expr.prodAssocStx": "prod_assoc_internal%",
    "Lean.Expr.\u00abtermProd_assoc%\u00bb": "prod_assoc%",
    "Mathlib.Tactic.Sat.termFrom_lrat___": 'from_lrat "" ""',
    "Lean.Elab.Term.withoutCDot": "without_cdot(0)",
    "Lean.Elab.Term.withoutCDotImpl": "without_cdot_impl(0)",
}

# All quotation kinds from lean_term_kinds.json mapped to (snippet, exact parsed AST kind).
_AFPA = "Aesop.Frontend.Parser.Aesop."
HOSTILE_QUOTATION_TERMS: dict[str, tuple[str, str]] = {
    "ProofWidgets.Jsx.proofWidgetsJsxAttr.quot": (
        "`(proofWidgetsJsxAttr| $x)",
        "proofWidgetsJsxAttr.quot",
    ),
    "Duper.Duper.preprocessing_option.quot": (
        "`(preprocessing_option| $x)",
        "Duper.preprocessing_option.quot",
    ),
    "slist.quot": ("`(slist| $x)", "slist.quot"),
    "Mathlib.CrossRef.stacksTagDB.quot": ("`(stacksTagDB| $x)", "stacksTagDB.quot"),
    "Lean.binderPred.quot": ("`(binderPred| $x)", "binderPred.quot"),
    f"{_LPT}Grind.grind.quot": ("`(grind| $x)", "grind.quot"),
    f"{_AFPA}builder_option.quot": ("`(builder_option| $x)", "Aesop.builder_option.quot"),
    "cvc5.Init.defsItemHead.quot": ("`(defsItemHead| $x)", "defsItemHead.quot"),
    "Lean.Doc.Syntax.doc_arg.quot": ("`(doc_arg| $x)", "doc_arg.quot"),
    "Lean.Doc.Syntax.link_target.quot": ("`(link_target| $x)", "link_target.quot"),
    "Hammer.preprocessing.quot": ("`(preprocessing| $x)", "Hammer.preprocessing.quot"),
    "cvc5.Init.defsItemTail!?.quot": ("`(defsItemTail!?| $x)", "defsItemTail!?.quot"),
    "Lean.Doc.Syntax.desc_item.quot": ("`(desc_item| $x)", "desc_item.quot"),
    "Lean.Parser.Sym.DSimp.sym_dsimproc.quot": ("`(sym_dsimproc| $x)", "sym_dsimproc.quot"),
    "Lean.Doc.Syntax.list_item.quot": ("`(list_item| $x)", "list_item.quot"),
    "Lean.Doc.Syntax.arg_val.quot": ("`(arg_val| $x)", "arg_val.quot"),
    "Hammer.bool_lit.quot": ("`(bool_lit| $x)", "Hammer.bool_lit.quot"),
    "Lean.Doc.Syntax.inline.quot": ("`(inline| $x)", "inline.quot"),
    "Duper.Duper.configOption.quot": ("`(configOption| $x)", "Duper.configOption.quot"),
    f"{_LPT}Grind.grind_ref.quot": ("`(grind_ref| $x)", "grind_ref.quot"),
    "ProofWidgets.Jsx.proofWidgetsJsxAttrVal.quot": (
        "`(proofWidgetsJsxAttrVal| $x)",
        "proofWidgetsJsxAttrVal.quot",
    ),
    "Mathlib.Tactic.Translate.translateReorder.quot": (
        "`(translateReorder| $x)",
        "translateReorder.quot",
    ),
    f"{_LPT}vcgenDischarge.quot": ("`(vcgenDischarge| $x)", "vcgenDischarge.quot"),
    "cvc5.Init.defsMod.quot": ("`(defsMod| $x)", "defsMod.quot"),
    "cvc5.Init.defsItem.quot": ("`(defsItem| $x)", "defsItem.quot"),
    "sexp.quot": ("`(sexp| $x)", "sexp.quot"),
    "Lean.Doc.Syntax.block.quot": ("`(block| $x)", "block.quot"),
    "Lean.Parser.Sym.Simp.sym_discharger.quot": ("`(sym_discharger| $x)", "sym_discharger.quot"),
    f"{_LPC}sym_simp_field.quot": ("`(sym_simp_field| $x)", "sym_simp_field.quot"),
    "cvc5.Init.externKw.quot": ("`(externKw| $x)", "externKw.quot"),
    "Hammer.configOption.quot": ("`(configOption| $x)", "Hammer.configOption.quot"),
    "Lean.Json.json.quot": ("`(json| $x)", "json.quot"),
    f"{_LPT}rcasesPat.quot": ("`(rcasesPat| $x)", "rcasesPat.quot"),
    f"{_LPT}mcasesPat.quot": ("`(mcasesPat| $x)", "mcasesPat.quot"),
    "Lean.Parser.Sym.Simp.sym_simproc.quot": ("`(sym_simproc| $x)", "sym_simproc.quot"),
    f"{_LPT}Grind.grind_filter.quot": ("`(grind_filter| $x)", "grind_filter.quot"),
    "Duper.Duper.bool_lit.quot": ("`(bool_lit| $x)", "Duper.bool_lit.quot"),
    f"{_LPT}rintroPat.quot": ("`(rintroPat| $x)", "rintroPat.quot"),
    f"{_LPT}mintroPat.quot": ("`(mintroPat| $x)", "mintroPat.quot"),
    f"{_AFPA}feature.quot": ("`(feature| $x)", "Aesop.feature.quot"),
    f"{_AFPA}indexing_mode.quot": ("`(indexing_mode| $x)", "Aesop.indexing_mode.quot"),
    f"{_AFPA}tactic_clause.quot": ("`(tactic_clause| $x)", "Aesop.tactic_clause.quot"),
    "ProofWidgets.Jsx.proofWidgetsJsxElement.quot": (
        "`(proofWidgetsJsxElement| $x)",
        "proofWidgetsJsxElement.quot",
    ),
    f"{_LPC}sym_dsimp_field.quot": ("`(sym_dsimp_field| $x)", "sym_dsimp_field.quot"),
    f"{_AFPA}priority.quot": ("`(priority| $x)", "Aesop.priority.quot"),
    f"{_AFPA}builder_name.quot": ("`(builder_name| $x)", "Aesop.builder_name.quot"),
    f"{_AFPA}attr_rules.quot": ("`(attr_rules| $x)", "Aesop.attr_rules.quot"),
    "Lean.rawStx.quot": ("`(rawStx| $x)", "rawStx.quot"),
    f"{_LPT}mrevertPat.quot": ("`(mrevertPat| $x)", "mrevertPat.quot"),
    "ProofWidgets.Jsx.proofWidgetsJsxChild.quot": (
        "`(proofWidgetsJsxChild| $x)",
        "proofWidgetsJsxChild.quot",
    ),
    f"{_AFPA}bool_lit.quot": ("`(bool_lit| $x)", "Aesop.bool_lit.quot"),
    f"{_LPT}Conv.conv.quot": ("`(conv| $x)", "conv.quot"),
    f"{_LPT}mrefinePat.quot": ("`(mrefinePat| $x)", "mrefinePat.quot"),
    f"{_AFPA}phase.quot": ("`(phase| $x)", "Aesop.phase.quot"),
    f"{_AFPA}rule_expr.quot": ("`(rule_expr| $x)", "Aesop.rule_expr.quot"),
    "cvc5.Init.defsItemTail.quot": ("`(defsItemTail| $x)", "defsItemTail.quot"),
    f"{_LPM}quotedName": ("`probe", f"{_LPM}quotedName"),
    f"{_LPM}doubleQuotedName": ("``probe", f"{_LPM}doubleQuotedName"),
    f"{_LPM}dynamicQuot": ("`(term| 0)", f"{_LPM}dynamicQuot"),
    f"{_LPM}precheckedQuot": ("``(0)", f"{_LPM}precheckedQuot"),
    f"{_LPT}quotSeq": ("`(tactic| trivial; trivial)", f"{_LPT}quotSeq"),
    f"{_LPM}quot": ("`(0)", f"{_LPM}quot"),
    f"{_LPC}quot": ("`(#check Nat)", f"{_LPC}quot"),
    f"{_LPT}quot": ("`(tactic| trivial)", f"{_LPT}quot"),
}
