"""Single canonical per-tactic config allowlist and structural Lean namespace/syntax rules.

Condition c3: this module is the ONLY config/namespace policy table; `lean_frontend.lean` and
`lean_syntax_emit.lean` emit raw AST facts (node kinds, keys, raw literal tokens) with zero second
allow/deny table.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Final, Literal

__all__ = [
    "ALLOWED_AESOP_HAMMER_SUBKINDS",
    "ALLOWED_CORE_STATEMENT_IMPORTS",
    "ALLOWED_HAMMER_IMPORT_ROOTS",
    "ALLOWED_UNTRUSTED_IMPORT_ROOTS",
    "ALL_CONFIG_KEYS",
    "FORBIDDEN_CONFIG_KEYS",
    "FORBIDDEN_HEADER_KINDS_ALL",
    "FORBIDDEN_HEADER_KINDS_UNTRUSTED",
    "FORBIDDEN_INSTANCE_CLASS_LEAVES",
    "FORBIDDEN_NAMESPACE_ROOTS",
    "FORBIDDEN_NAMESPACE_TWO_PART",
    "FORBIDDEN_UNTRUSTED_IMPORT_PREFIXES",
    "QUOTED_NAME_AND_SYNTAX_KINDS",
    "TACTIC_CONFIG_ALLOWLIST",
    "ConfigLiteralKind",
    "classify_tactic_config_flag",
    "is_forbidden_instance_class_leaf",
    "is_forbidden_namespace_parts",
    "is_quoted_or_syntax_kind",
]

ConfigLiteralKind = Literal["bool", "nat", "false_only"]

_BOOL_RAW_TOKENS: Final[frozenset[str]] = frozenset(
    {"+", "-", "ident:true", "ident:false", "bool_lit:true", "bool_lit:false"}
)
_FALSE_ONLY_RAW_TOKENS: Final[frozenset[str]] = frozenset(
    {"-", "ident:false", "bool_lit:false"}
)
_NAT_RAW_TOKENS: Final[frozenset[str]] = frozenset({"num"})

# Keys refused outright on EVERY tactic regardless of literal value (B8, SolveByElim, Grind).
FORBIDDEN_CONFIG_KEYS: Final[frozenset[str]] = frozenset(
    {
        "oracle",
        "discharger",
        "preprocessors",
        "using_discharger",
        "proc",
        "discharge",
        "suspend",
        "useSorry",
        "config",
    }
)

_SIMP_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "maxSteps": "nat",
    "maxDischargeDepth": "nat",
    "contextual": "bool",
    "memoize": "bool",
    "singlePass": "bool",
    "zeta": "bool",
    "zetaDelta": "bool",
    "zetaHave": "bool",
    "zetaUnused": "bool",
    "beta": "bool",
    "eta": "bool",
    "iota": "bool",
    "proj": "bool",
    "decide": "bool",
    "arith": "bool",
    "autoUnfold": "bool",
    "dsimp": "bool",
    "failIfUnchanged": "bool",
    "ground": "bool",
    "unfoldPartialApp": "bool",
    "index": "bool",
    "instances": "bool",
    "locals": "bool",
    "letToHave": "bool",
    "bitVecOfNat": "bool",
    "congrConsts": "bool",
    "implicitDefEqProofs": "bool",
    "catchRuntime": "bool",
    "suggestions": "bool",
    "warnExponents": "bool",
}
_DSIMP_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "zeta": "bool",
    "zetaDelta": "bool",
    "zetaHave": "bool",
    "zetaUnused": "bool",
    "beta": "bool",
    "eta": "bool",
    "iota": "bool",
    "proj": "bool",
    "decide": "bool",
    "autoUnfold": "bool",
    "failIfUnchanged": "bool",
    "unfoldPartialApp": "bool",
    "index": "bool",
    "instances": "bool",
    "locals": "bool",
}
_DECIDE_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "kernel": "bool",
    "revert": "bool",
    "native": "false_only",
}
_OMEGA_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "splitDisjunctions": "bool",
    "splitNatAbs": "bool",
    "splitMinMax": "bool",
    "splitNatSub": "bool",
}
_GRIND_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "splits": "nat",
    "ematch": "nat",
    "gen": "nat",
    "genLocal": "nat",
    "instances": "nat",
    "canonHeartbeats": "nat",
    "ringSteps": "nat",
    "ringMaxDegree": "nat",
    "liaSteps": "nat",
    "acSteps": "nat",
    "exp": "nat",
    "min": "nat",
    "detailed": "nat",
    "lax": "bool",
    "locals": "bool",
    "matchEqs": "bool",
    "splitMatch": "bool",
    "splitIte": "bool",
    "splitIndPred": "bool",
    "splitImp": "bool",
    "ext": "bool",
    "extAll": "bool",
    "etaStruct": "bool",
    "funext": "bool",
    "lookahead": "bool",
    "verbose": "bool",
    "clean": "bool",
    "qlia": "bool",
    "mbtc": "bool",
    "zetaDelta": "bool",
    "zeta": "bool",
    "ring": "bool",
    "linarith": "bool",
    "lia": "bool",
    "ac": "bool",
    "abstractProof": "bool",
    "inj": "bool",
    "order": "bool",
    "revert": "bool",
    "funCC": "bool",
    "reducible": "bool",
    "markInstances": "bool",
    "suggestions": "bool",
}
_CONGR_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "closePre": "bool",
    "closePost": "bool",
}
_GENPROOFS_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "maxDepth": "nat",
    "abstract": "bool",
}
_LINARITH_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "minimize": "bool",
    "exfalso": "bool",
    "splitHypotheses": "bool",
    "splitNe": "bool",
}
_PUSH_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "distrib": "bool",
    "distribNotAnd": "bool",
}
_RING_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "zetaDelta": "bool",
    "contextual": "bool",
    "recursive": "bool",
}
_FUN_PROP_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "maxSteps": "nat",
    "maxTransitionDepth": "nat",
}
_APPLY_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "approx": "bool",
    "synthAssignedInstances": "bool",
    "allowSynthFailures": "bool",
}
_SOLVE_BY_ELIM_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "maxDepth": "nat",
    "exfalso": "bool",
    "symm": "bool",
    "commitIndependentGoals": "bool",
    "constructor": "bool",
    "intro": "bool",
    "backtracking": "bool",
    "suggestions": "bool",
    "approx": "bool",
    "synthAssignedInstances": "bool",
    "allowSynthFailures": "bool",
}
_REWRITE_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "offsetCnstrs": "bool",
    "useRewrite": "bool",
    "implicationHyp": "bool",
    "useKAbstract": "bool",
}
_EXTRACT_LETS_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "underBinder": "bool",
    "proofs": "bool",
    "lift": "bool",
    "usedOnly": "bool",
    "useContext": "bool",
    "onlyGivenNames": "bool",
    "types": "bool",
    "preserveBinderNames": "bool",
    "implicits": "bool",
    "merge": "bool",
    "descend": "bool",
}
_CONTRADICTION_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "searchFuel": "nat",
    "useDecide": "bool",
    "genDiseq": "bool",
    "emptyType": "bool",
}
_SMT_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "trust": "false_only",
    "native": "false_only",
    "model": "bool",
    "showQuery": "bool",
    "normalize": "bool",
    "intros": "bool",
    "mono": "bool",
    "embeddings": "bool",
}
_AESOP_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "maxRuleApplications": "nat",
    "maxRuleApplicationDepth": "nat",
    "maxSafePrefixRuleApplications": "nat",
    "maxNormIterations": "nat",
    "maxGoals": "nat",
    "terminal": "bool",
    "warnOnNonterminal": "bool",
    "useDefaultSimpSet": "bool",
    "useSimpAll": "bool",
    "enableSimp": "bool",
    "enableUnfold": "bool",
    "traceScript": "bool",
    "generateScript": "bool",
}
_HAMMER_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "disableSmt": "bool",
    "disableAesop": "bool",
    "disableGrind": "bool",
    "disableDuper": "bool",
    "outputAllSuggestions": "bool",
    "grindPremises": "nat",
    "smtPremises": "nat",
    "aesopPremises": "nat",
    "duperPremises": "nat",
    "aesopPremisePriority": "nat",
    "aesopDuperPriority": "nat",
    "aesopSmtPriority": "nat",
    "aesopGrindPriority": "nat",
    "wallclockTimeout": "nat",
    "solverTimeout": "nat",
    "parallelism": "nat",
}
_DUPER_CONFIG_KEYS: Final[dict[str, ConfigLiteralKind]] = {
    "includeExpensiveRules": "bool",
    "portfolioMode": "bool",
    "inhabitationReasoning": "bool",
    "portfolioInstance": "nat",
    "selFunction": "nat",
}

TACTIC_CONFIG_ALLOWLIST: Final[dict[str, Mapping[str, ConfigLiteralKind]]] = {
    "Lean.Parser.Tactic.simp": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.simpAll": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.simpArith": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.simpArithBang": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.simpAllArith": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.simpAllArithBang": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.simpAutoUnfold": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.simpAllAutoUnfold": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.simpa": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.simpaUsingBang": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.tacticSimpa!_": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.tacticSimpa!__1": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.tacticSimp_rw___": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.Conv.simp": _SIMP_CONFIG_KEYS,
    "Mathlib.Tactic.normNum": _SIMP_CONFIG_KEYS,
    "Mathlib.Tactic.normNum1": _SIMP_CONFIG_KEYS,
    "Mathlib.Tactic.normNumConv": _SIMP_CONFIG_KEYS,
    "Mathlib.Tactic.normNum1Conv": _SIMP_CONFIG_KEYS,
    "Mathlib.Tactic.FieldSimp.fieldSimp": _SIMP_CONFIG_KEYS,
    "Mathlib.Tactic.FieldSimp.convField_simp__": _SIMP_CONFIG_KEYS,
    "Mathlib.Tactic.«tacticSimp_intro_____..Only_»": _SIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.dsimp": _DSIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.dsimpAutoUnfold": _DSIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.Conv.dsimp": _DSIMP_CONFIG_KEYS,
    "Lean.Parser.Tactic.decide": _DECIDE_CONFIG_KEYS,
    "Lean.Parser.Tactic.omega": _OMEGA_CONFIG_KEYS,
    "Lean.Parser.Tactic.tacticBv_omega": _OMEGA_CONFIG_KEYS,
    "Fin.tacticFin_omega": _OMEGA_CONFIG_KEYS,
    "Lean.Parser.Tactic.grind": _GRIND_CONFIG_KEYS,
    "Lean.Parser.Tactic.grind_linarith": _GRIND_CONFIG_KEYS,
    "Lean.Parser.Tactic.grind_order": _GRIND_CONFIG_KEYS,
    "Lean.Parser.Tactic.congr": _CONGR_CONFIG_KEYS,
    "Batteries.Tactic.congrConfig": _CONGR_CONFIG_KEYS,
    "Batteries.Tactic.congrConfigWith": _CONGR_CONFIG_KEYS,
    "Batteries.Tactic.rcongr": _CONGR_CONFIG_KEYS,
    "Congr!.congr!": _CONGR_CONFIG_KEYS,
    "Mathlib.Tactic.convert": _CONGR_CONFIG_KEYS,
    "Mathlib.Tactic.convert!": _CONGR_CONFIG_KEYS,
    "Batteries.Tactic.generalizeProofsElab": _GENPROOFS_CONFIG_KEYS,
    "Mathlib.Tactic.linarith": _LINARITH_CONFIG_KEYS,
    "Mathlib.Tactic.nlinarith": _LINARITH_CONFIG_KEYS,
    "Mathlib.Tactic.tacticLinarith!_": _LINARITH_CONFIG_KEYS,
    "Mathlib.Tactic.tacticNlinarith!_": _LINARITH_CONFIG_KEYS,
    "Mathlib.Tactic.Push.push_neg": _PUSH_CONFIG_KEYS,
    "Mathlib.Tactic.Push.pushStx": _PUSH_CONFIG_KEYS,
    "Mathlib.Tactic.Push.convPush_neg_": _PUSH_CONFIG_KEYS,
    "Mathlib.Tactic.Push.convPush_____": _PUSH_CONFIG_KEYS,
    "Mathlib.Tactic.Ring.ring1": _RING_CONFIG_KEYS,
    "Mathlib.Tactic.Ring.tacticRing1!": _RING_CONFIG_KEYS,
    "Mathlib.Tactic.RingNF.ring": _RING_CONFIG_KEYS,
    "Mathlib.Tactic.RingNF.ring1NF": _RING_CONFIG_KEYS,
    "Mathlib.Tactic.RingNF.ringConv": _RING_CONFIG_KEYS,
    "Mathlib.Tactic.RingNF.ringNF": _RING_CONFIG_KEYS,
    "Mathlib.Tactic.RingNF.ringNFConv": _RING_CONFIG_KEYS,
    "Mathlib.Tactic.RingNF.tacticRing!": _RING_CONFIG_KEYS,
    "Mathlib.Tactic.RingNF.tacticRing_nf!__": _RING_CONFIG_KEYS,
    "Mathlib.Tactic.RingNF.tacticRing1_nf!_": _RING_CONFIG_KEYS,
    "Mathlib.Tactic.RingNF.convRing!": _RING_CONFIG_KEYS,
    "Mathlib.Tactic.RingNF.convRing_nf!_": _RING_CONFIG_KEYS,
    "Mathlib.Meta.FunProp.funPropTacStx": _FUN_PROP_CONFIG_KEYS,
    "Lean.Parser.Tactic.apply": _APPLY_CONFIG_KEYS,
    "Mathlib.Tactic.applyWith": _APPLY_CONFIG_KEYS,
    "Lean.Parser.Tactic.solveByElim": _SOLVE_BY_ELIM_CONFIG_KEYS,
    "Lean.Parser.Tactic.applyRules": _SOLVE_BY_ELIM_CONFIG_KEYS,
    "Lean.Parser.Tactic.rwSeq": _REWRITE_CONFIG_KEYS,
    "Lean.Parser.Tactic.rewriteSeq": _REWRITE_CONFIG_KEYS,
    "Lean.Parser.Tactic.Conv.rewrite": _REWRITE_CONFIG_KEYS,
    "Lean.Parser.Tactic.Conv.convRw__": _REWRITE_CONFIG_KEYS,
    "Mathlib.Tactic.GRewrite.grwSeq": _REWRITE_CONFIG_KEYS,
    "Mathlib.Tactic.GRewrite.grewriteSeq": _REWRITE_CONFIG_KEYS,
    "Mathlib.Tactic.GRewrite.applyRwSeq": _REWRITE_CONFIG_KEYS,
    "Lean.Parser.Tactic.extractLets": _EXTRACT_LETS_CONFIG_KEYS,
    "Lean.Parser.Tactic.liftLets": _EXTRACT_LETS_CONFIG_KEYS,
    "Lean.Parser.Tactic.Conv.extractLets": _EXTRACT_LETS_CONFIG_KEYS,
    "Lean.Parser.Tactic.Conv.liftLets": _EXTRACT_LETS_CONFIG_KEYS,
    "Lean.Parser.Tactic.contradiction": _CONTRADICTION_CONFIG_KEYS,
    "Smt.Tactic.smt": _SMT_CONFIG_KEYS,
    "Aesop.Frontend.Parser.aesopTactic": _AESOP_CONFIG_KEYS,
    "Hammer.hammer": _HAMMER_CONFIG_KEYS,
    "Duper.duper": _DUPER_CONFIG_KEYS,
}

ALL_CONFIG_KEYS: Final[frozenset[str]] = frozenset(
    FORBIDDEN_CONFIG_KEYS | {k for tbl in TACTIC_CONFIG_ALLOWLIST.values() for k in tbl}
)

# Structural fix (3): term-level forbidden namespaces & quoted names / syntax quotations.
FORBIDDEN_NAMESPACE_ROOTS: Final[frozenset[str]] = frozenset({"Lean", "Lake", "Aesop", "Qq"})
FORBIDDEN_NAMESPACE_TWO_PART: Final[frozenset[tuple[str, str]]] = frozenset(
    {("Mathlib", "Tactic"), ("Mathlib", "Util"), ("Batteries", "Tactic")}
)
QUOTED_NAME_AND_SYNTAX_KINDS: Final[frozenset[str]] = frozenset(
    {
        "Lean.Parser.Term.quotedName",
        "Lean.Parser.Term.doubleQuotedName",
        "Lean.Parser.Term.quot",
        "Lean.Parser.Term.dynamicQuot",
        "Lean.Parser.Term.precheckedQuot",
        "Lean.Parser.Tactic.quot",
        "Lean.Parser.Tactic.quotSeq",
        "Lean.Parser.Command.quot",
    }
)
# Condition c1: instance classes that alter literal/coercion elaboration.
FORBIDDEN_INSTANCE_CLASS_LEAVES: Final[frozenset[str]] = frozenset(
    {
        "OfNat",
        "OfScientific",
        "Coe",
        "CoeT",
        "CoeTC",
        "CoeHead",
        "CoeTail",
        "CoeHTCT",
        "CoeDep",
        "CoeOut",
        "CoeSort",
        "CoeFun",
    }
)
_FORBIDDEN_INSTANCE_PREFIXES: Final[tuple[str, ...]] = (
    "instOfNat",
    "instOfScientific",
    "instCoe",
)
# N2: header module-system kinds (`meta import`, `import all`, `prelude`, `module`).
FORBIDDEN_HEADER_KINDS_ALL: Final[frozenset[str]] = frozenset(
    {"Lean.Parser.Module.meta", "Lean.Parser.Module.all"}
)
FORBIDDEN_HEADER_KINDS_UNTRUSTED: Final[frozenset[str]] = frozenset(
    {"Lean.Parser.Module.prelude", "Lean.Parser.Module.moduleTk"}
)
# b3: explicit Aesop subkinds permitted under allow_hammer=True (`config` + `add [premises]`).
ALLOWED_AESOP_HAMMER_SUBKINDS: Final[frozenset[str]] = frozenset(
    {
        "Aesop.Frontend.Parser.«tactic_clause(Config:=_)»",
        "Aesop.Frontend.Parser.«tactic_clause(Add_)»",
        "Aesop.Frontend.Parser.«rule_expr_[_]»",
        "Aesop.Frontend.Parser.rule_expr_",
        "Aesop.Frontend.Parser.feature_",
        "Aesop.Frontend.Parser.phaseUnsafe",
        "Aesop.Frontend.Parser.phaseSafe",
        "Aesop.Frontend.Parser.featIdent",
        "Aesop.Frontend.Parser.builder_nameApply",
        "Aesop.Frontend.Parser.builder_nameCases",
        "Aesop.Frontend.Parser.feature__2",
        "Aesop.Frontend.Parser.rule_expr___",
    }
)
# N2: container-side untrusted import allowlist roots & forbidden sub-prefixes.
ALLOWED_UNTRUSTED_IMPORT_ROOTS: Final[frozenset[str]] = frozenset(
    {"Mathlib", "Init", "Std", "Batteries", "Aesop", "Statement"}
)
ALLOWED_CORE_STATEMENT_IMPORTS: Final[frozenset[str]] = frozenset(
    {
        "FormalConjecturesUtil",
        "FormalConjecturesForMathlib",
        "FormalConjectures.Util.ProblemImports",
    }
)
ALLOWED_HAMMER_IMPORT_ROOTS: Final[frozenset[str]] = frozenset({"Smt", "Duper", "Hammer", "Auto"})
FORBIDDEN_UNTRUSTED_IMPORT_PREFIXES: Final[frozenset[tuple[str, str]]] = frozenset(
    {("Mathlib", "Util")}
)


def is_forbidden_instance_class_leaf(leaf: str) -> bool:
    """Return True if an identifier leaf names a literal/coercion instance class (c1)."""
    return leaf in FORBIDDEN_INSTANCE_CLASS_LEAVES or leaf.startswith(_FORBIDDEN_INSTANCE_PREFIXES)


def is_forbidden_namespace_parts(parts: list[str]) -> bool:
    """Return True if normalized identifier components hit a forbidden meta/tactic namespace."""
    if parts[0] in FORBIDDEN_NAMESPACE_ROOTS:
        return True
    return len(parts) >= 2 and (parts[0], parts[1]) in FORBIDDEN_NAMESPACE_TWO_PART


def is_quoted_or_syntax_kind(kind: str) -> bool:
    """Return True for quoted name literals (`x, ``x) and syntax quotation AST kinds."""
    return kind in QUOTED_NAME_AND_SYNTAX_KINDS or kind.endswith(".quot")


def classify_tactic_config_flag(
    tac_kind: str,
    key: str,
    raw_val: str,
    *,
    is_smt: bool,
) -> tuple[str, str] | None:
    """Validate one tactic config `(key, raw_val)` strictly against `TACTIC_CONFIG_ALLOWLIST`."""
    if key == "native" and raw_val not in _FALSE_ONLY_RAW_TOKENS:
        return (
            ("FORBIDDEN_SMT_NATIVE", "+native")
            if is_smt
            else ("FORBIDDEN_NATIVE_DECIDE", "native_decide")
        )
    if key == "trust" and raw_val not in _FALSE_ONLY_RAW_TOKENS:
        return ("FORBIDDEN_SMT_TRUST", "+trust")
    if key in FORBIDDEN_CONFIG_KEYS:
        return ("FORBIDDEN_TACTIC_CONFIG", "tactic_config")
    allowed_map = TACTIC_CONFIG_ALLOWLIST.get(tac_kind)
    if allowed_map is None:
        return ("FORBIDDEN_TACTIC_CONFIG", "tactic_config")
    expected_kind = allowed_map.get(key)
    if expected_kind is None:
        return ("FORBIDDEN_TACTIC_CONFIG", "tactic_config")
    if expected_kind == "bool":
        return None if raw_val in _BOOL_RAW_TOKENS else ("FORBIDDEN_TACTIC_CONFIG", "tactic_config")
    if expected_kind == "nat":
        return None if raw_val in _NAT_RAW_TOKENS else ("FORBIDDEN_TACTIC_CONFIG", "tactic_config")
    return None
