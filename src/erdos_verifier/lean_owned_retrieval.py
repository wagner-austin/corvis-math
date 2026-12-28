"""Fixed native retrieval template; submitted expressions are compiled separately."""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path

RETRIEVAL_JSON_PREFIX = "RETRIEVAL_JSON:"
RETRIEVAL_BASELINE_JSON_PREFIX = "RETRIEVAL_BASELINE_JSON:"
RETRIEVAL_BASELINE_DONE_MARKER = "RETRIEVAL_BASELINE_DONE"
DEFAULT_CLOSER_MAX_HEARTBEATS = 80_000
DEFAULT_CLOSER_MAX_APPLY_PROBES = 256
DEFAULT_CLOSER_MAX_WALL_MS = 4_000
_SAFE_LEAN_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.']*$")


def validate_lean_identifier(value: str, *, field_name: str) -> str:
    """Reject any non-identifier token before interpolating into generated Lean probe source."""
    cleaned = value.strip()
    if not cleaned or _SAFE_LEAN_IDENT_RE.fullmatch(cleaned) is None:
        raise ValueError(f"Unsafe Lean identifier for {field_name}: {value!r}")
    return cleaned


def build_retrieval_probe_lean(
    *,
    canonical_module: str,
    canonical_prop: str,
    extra_imports: tuple[str, ...] = (),
    excluded_premises: tuple[str, ...] = (),
    max_premises: int = 12,
    shortlist_limit: int = 160,
    baseline_out_path: str | None = None,
    closer_max_heartbeats: int = DEFAULT_CLOSER_MAX_HEARTBEATS,
    closer_max_apply_probes: int = DEFAULT_CLOSER_MAX_APPLY_PROBES,
    closer_max_wall_ms: int = DEFAULT_CLOSER_MAX_WALL_MS,
) -> str:
    """Build a standalone Lean 4.33.1 offline MetaM compatible-premise retrieval script."""
    if closer_max_heartbeats < 1 or closer_max_apply_probes < 0 or closer_max_wall_ms < 0:
        raise ValueError("Closer scan budgets must satisfy heartbeats >= 1, probes/wall >= 0")
    safe_mod = validate_lean_identifier(canonical_module, field_name="canonical_module")
    safe_prop = validate_lean_identifier(canonical_prop, field_name="canonical_prop")
    safe_imports = tuple(
        validate_lean_identifier(imp, field_name="extra_imports") for imp in extra_imports
    )
    safe_excl = tuple(dict.fromkeys([
        safe_prop,
        *(validate_lean_identifier(ex, field_name="excluded_premises") for ex in excluded_premises),
    ]))
    import_lines = [
        f"import {safe_mod}", *(f"import {imp}" for imp in safe_imports),
        "import Lean.LibrarySuggestions", "import Lean.Meta.Tactic.Rewrite",
    ]
    excl_list = ", ".join(f"`{name}" for name in safe_excl)
    baseline_path_opt = f"some {json.dumps(baseline_out_path)}" if baseline_out_path else "none"
    target_const = safe_prop
    return "\n".join(import_lines) + f"""

open Lean Meta Elab Command LibrarySuggestions

private def _genericConsts : NameSet :=
  NameSet.ofList [
    `Eq, `Ne, `Iff, `And, `Or, `Not, `True, `False, `Exists,
    `LE.le, `LT.lt, `GE.ge, `GT.gt, `BEq.beq, `OfNat.ofNat,
    `Nat, `Int, `Bool, `Prop, `Type, `Sort, `ite, `dite
  ]

private def _isUsablePremise (env : Environment) (excluded : NameSet) (n : Name) : Bool :=
  !excluded.contains n && !isDeniedPremise env n && !isPrivateName n && !n.isInternal

private def _canRewriteHyp (mvar : MVarId) (hypTypes : Array Expr) (thmName : Name) :
    MetaM Bool := do
  for hType in hypTypes do
    let st ← saveState
    let ok ← try
      let c ← mkConstWithFreshMVarLevels thmName
      let cTy ← inferType c
      let (mvars, _, body) ← forallMetaTelescopeReducing cTy
      if !(body.isAppOfArity ``Eq 3 || body.isAppOfArity ``Iff 2) then
        pure false
      else
        let prf := mkAppN c mvars
        let _ ← mvar.rewrite hType prf (symm := false)
        let mut allGood := true
        let mut propPremises : Nat := 0
        for mv in mvars do
          let mvId := mv.mvarId!
          if !(← mvId.isAssigned) then
            let mvTy ← instantiateMVars (← mvId.getType)
            if (← isProp mvTy) then
              propPremises := propPremises + 1
              let closed ← try mvId.assumption; pure true catch _ => pure false
              if !closed then allGood := false
        pure (allGood && propPremises > 0)
    catch _ => pure false
    restoreState st
    if ok then return true
  return false

private def _findSingleSubgoalCloser (env : Environment) (excluded : NameSet) (innerMVar : MVarId)
    (parentName : Name) (hypHeads : NameSet) (maxApplyProbes : Nat) (maxWallMs : Nat) :
    MetaM (Option Name) := do
  if maxApplyProbes == 0 || maxWallMs == 0 then
    return none
  let st ← saveState
  let t0Ms ← IO.monoMsNow
  let found ← try
    Core.checkMaxHeartbeats "subgoal_closer_scan"
    let cExpr ← mkConstWithFreshMVarLevels parentName
    let subgoals ← innerMVar.apply cExpr
    let mut openSgs : Array MVarId := #[]
    for sg in subgoals do
      let ok ← try sg.assumption; pure true catch _ => pure false
      if !ok then openSgs := openSgs.push sg
    if openSgs.size != 1 then
      pure none
    else
      let sg := openSgs[0]!
      let sgTy ← instantiateMVars (← sg.getType)
      let sgHead? := sgTy.getAppFn.constName?
      let mut res : Option Name := none
      let mut applyProbes : Nat := 0
      for (n, ci) in env.constants do
        if applyProbes >= maxApplyProbes then break
        if (← IO.monoMsNow) - t0Ms >= maxWallMs then break
        if !_isUsablePremise env excluded n || n == parentName then continue
        match ci with
        | .thmInfo _ =>
          let cs := ci.type.getUsedConstantsAsSet
          if cs.size > 10 then continue
          let mut hasHyp := false
          for hh in hypHeads do
            if cs.contains hh then hasHyp := true
          let hasHead := match sgHead? with | some h => cs.contains h | none => true
          if hasHyp && hasHead then
            applyProbes := applyProbes + 1
            Core.checkMaxHeartbeats "subgoal_closer_scan"
            let st2 ← saveState
            let exact ← try
              let rem ← sg.apply (← mkConstWithFreshMVarLevels n)
              let mut uns := 0
              for r in rem do
                let c ← try r.assumption; pure true catch _ => pure false
                if !c then uns := uns + 1
              pure (uns == 0)
            catch _ => pure false
            restoreState st2
            if exact then
              res := some n
              break
        | _ => continue
      pure res
  catch _ => pure none
  restoreState st
  return found

private def _formatPremiseLines (prefixStr : String)
    (rows : Array (
      Name \u00d7 String \u00d7 Float \u00d7 Option Nat \u00d7 String \u00d7 Option String
    ))
    (maxPremises : Nat) : String :=
  Id.run do
    let mut out := ""
    for (n, compat, sc, rem, src, modOpt) in rows.take maxPremises do
      let remJson : Json := match rem with | some k => Json.num k | none => Json.null
      let modJson : Json := match modOpt with | some m => Json.str m | none => Json.null
      let scoreJson : Json := match JsonNumber.fromFloat? sc with
        | .inr jn => Json.num jn
        | .inl _ => Json.num 0
      let obj := Json.mkObj [
        ("name", Json.str n.toString),
        ("module", modJson),
        ("compatibility", Json.str compat),
        ("relevance_score", scoreJson),
        ("remaining_subgoals", remJson),
        ("source_selector", Json.str src)
      ]
      out := out ++ prefixStr ++ obj.compress ++ "\\n"
    return out

private def _retrieveCompatible (goalType : Expr) (excluded : NameSet) (maxPremises : Nat) :
    MetaM Unit := do
  let env ← getEnv
  let goalMVar ← mkFreshExprMVar goalType
  let (_, innerMVar) ← goalMVar.mvarId!.intros
  let innerType ← instantiateMVars (← innerMVar.getType)
  let goalConsts ← innerMVar.getRelevantConstants
  let goalHead? := innerType.getAppFn.constName?
  let domainConsts := goalConsts.foldl (init := ({{}} : NameSet)) fun acc n =>
    if _genericConsts.contains n then acc else acc.insert n

  let sineSugs ← sineQuaNonSelector 1.5 innerMVar {{ maxSuggestions := max 64 (maxPremises * 4) }}
  let mut pool : Std.HashMap Name (Prod Float String) := {{}}
  for s in sineSugs do
    if _isUsablePremise env excluded s.name then
      pool := pool.insert s.name (s.score, "sine_qua_non")

  let scanConsts := if domainConsts.isEmpty then goalConsts else domainConsts
  let goalHasInt := goalConsts.contains `Int
  if !scanConsts.isEmpty then
    for (n, ci) in env.constants do
      if !_isUsablePremise env excluded n then continue
      match ci with
      | .thmInfo _ =>
        let cConsts := ci.type.getUsedConstantsAsSet
        if !goalHasInt && cConsts.contains `Int then continue
        let mut overlap : Nat := 0
        for dc in scanConsts do
          if cConsts.contains dc then
            overlap := overlap + 1
        if overlap > 0 then
          let denom := cConsts.size.toFloat + scanConsts.size.toFloat + 1.0
          let dice := (2.0 * overlap.toFloat) / denom
          let multiBonus := if overlap >= 2 then 0.35 * (overlap - 1).toFloat else 0.0
          let score := dice + multiBonus
          match pool.get? n with
          | some (oldSc, _) =>
            pool := pool.insert n (max oldSc score + 0.25, "combined")
          | none =>
            if score >= 0.08 then
              pool := pool.insert n (score, "conclusion_scan")
      | _ => continue

  let mut preRanked : Array (Prod Name (Prod Float String)) := #[]
  for (n, (sc, src)) in pool.toList do
    preRanked := preRanked.push (n, sc, src)
  preRanked := preRanked.qsort fun a b =>
    if a.2.1 != b.2.1 then a.2.1 > b.2.1 else a.1.toString < b.1.toString
  let shortlisted := preRanked.take {shortlist_limit}

  let lctx ← innerMVar.withContext getLCtx
  let mut hypHeads : NameSet := {{}}
  let mut hypTypes : Array Expr := #[]
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      let hType ← instantiateMVars ldecl.type
      if (← innerMVar.withContext (isProp hType)) then
        hypTypes := hypTypes.push hType
      if let some hn := hType.getAppFn.constName? then
        if !_genericConsts.contains hn then
          hypHeads := hypHeads.insert hn

  let mut results : Array (
      Name \u00d7 String \u00d7 Float \u00d7 Option Nat \u00d7 String \u00d7 Option String
  ) := #[]
  for (n, baseScore, src) in shortlisted do
    let saved ← saveState
    let mut compat := "symbol_relevant"
    let mut bonus : Float := 0.0
    let mut remGoals : Option Nat := none
    try
      let cExpr ← mkConstWithFreshMVarLevels n
      let subgoals ← innerMVar.apply cExpr
      if subgoals.isEmpty then
        compat := "exact_match"
        bonus := 10.0
        remGoals := some 0
      else
        let mut unsolved : Nat := 0
        for sg in subgoals do
          let ok ← try sg.assumption; pure true catch _ => pure false
          if !ok then unsolved := unsolved + 1
        remGoals := some unsolved
        if unsolved == 0 then
          compat := "exact_match"
          bonus := 9.5
        else
          compat := "apply_compatible"
          bonus := 5.0 / (unsolved.toFloat + 1.0)
    catch _ =>
      pure ()
    restoreState saved
    let modOpt : Option String :=
      match env.getModuleIdxFor? n with
      | some modIdx => some (env.header.moduleNames[modIdx.toNat]!).toString
      | none => none
    if compat == "symbol_relevant" then
      if let some ci := env.find? n then
        let (isRw, headMatch, hypMatch) ← forallTelescopeReducing ci.type fun fvars body => do
          let isEq := body.isAppOfArity ``Eq 3 || body.isAppOfArity ``Iff 2
          let hm := match goalHead?, body.getAppFn.constName? with
            | some g, some b => g == b
            | _, _ => false
          let mut hmHyp := false
          for fv in fvars do
            let fTy ← inferType fv
            if let some fn := fTy.getAppFn.constName? then
              if hypHeads.contains fn then
                hmHyp := true
          return (isEq, hm, hmHyp)
        if isRw then
          compat := "rewrite_compatible"
          let rwHyp ← if !hypTypes.isEmpty then
            innerMVar.withContext (_canRewriteHyp innerMVar hypTypes n)
          else
            pure false
          bonus := if rwHyp then 2.6 else 1.0 + (if hypMatch then 0.4 else 0.0)
        else if headMatch then
          bonus := 1.2 + (if hypMatch then 0.3 else 0.0)
        else if hypMatch then
          bonus := 0.8
    results := results.push (n, compat, baseScore + bonus, remGoals, src, modOpt)

  results := results.qsort fun a b =>
    if a.2.2.1 != b.2.2.1 then a.2.2.1 > b.2.2.1 else a.1.toString < b.1.toString

  let baselinePath? : Option String := {baseline_path_opt}
  if let some bp := baselinePath? then
    let tmpBp := bp ++ ".tmp"
    IO.FS.writeFile tmpBp (_formatPremiseLines "{RETRIEVAL_JSON_PREFIX}" results maxPremises)
    IO.FS.rename tmpBp bp
  IO.print (_formatPremiseLines "{RETRIEVAL_BASELINE_JSON_PREFIX}" results maxPremises)
  IO.println "{RETRIEVAL_BASELINE_DONE_MARKER}"
  (← IO.getStdout).flush

  if !hypHeads.isEmpty && {closer_max_apply_probes} > 0 && {closer_max_wall_ms} > 0 then
    let scanStartHb ← IO.getNumHeartbeats
    let closerScores ← withTheReader Core.Context
      (fun ctx => {{ ctx with
        initHeartbeats := scanStartHb,
        maxHeartbeats := {closer_max_heartbeats} * 1000
      }}) do
        let mut csMap : Std.HashMap Name Float := {{}}
        let mut checkedOneSubgoal : Nat := 0
        for (n, compat, sc, rem, _, _) in results do
          if compat == "apply_compatible" && rem == some 1 && checkedOneSubgoal < 2 then
            checkedOneSubgoal := checkedOneSubgoal + 1
            if let some closerName ← _findSingleSubgoalCloser
                env excluded innerMVar n hypHeads
                {closer_max_apply_probes} {closer_max_wall_ms} then
              let targetSc := sc - 0.05
              match csMap.get? closerName with
              | some prev =>
                if targetSc > prev then csMap := csMap.insert closerName targetSc
              | none =>
                csMap := csMap.insert closerName targetSc
        pure csMap
    if !closerScores.isEmpty then
      let mut boosted : Array (
          Name \u00d7 String \u00d7 Float \u00d7 Option Nat \u00d7 String \u00d7 Option String
      ) := #[]
      let mut seenCloser : NameSet := {{}}
      for (n, compat, sc, rem, src, modOpt) in results do
        match closerScores.get? n with
        | some targetSc =>
          seenCloser := seenCloser.insert n
          boosted := boosted.push (n, compat, max sc targetSc, rem, src, modOpt)
        | none =>
          boosted := boosted.push (n, compat, sc, rem, src, modOpt)
      for (closerName, targetSc) in closerScores.toList do
        if !seenCloser.contains closerName then
          let modOpt : Option String :=
            match env.getModuleIdxFor? closerName with
            | some modIdx => some (env.header.moduleNames[modIdx.toNat]!).toString
            | none => none
          boosted := boosted.push (
            closerName, "symbol_relevant", targetSc, none, "conclusion_scan", modOpt
          )
      results := boosted.qsort fun a b =>
        if a.2.2.1 != b.2.2.1 then a.2.2.1 > b.2.2.1 else a.1.toString < b.1.toString
  IO.print (_formatPremiseLines "{RETRIEVAL_JSON_PREFIX}" results maxPremises)
  (← IO.getStdout).flush

private def _unwrapPropAliases (env : Environment) (e : Expr) (fuel : Nat := 8) : Expr :=
  match fuel with
  | 0 => e
  | n + 1 =>
    match e with
    | .const declName lvls =>
      if lvls.isEmpty then
        match env.find? declName with
        | some (.defnInfo di) =>
          if di.type == mkSort Level.zero then
            _unwrapPropAliases env di.value n
          else
            e
        | _ => e
      else
        e
    | _ => e

#eval show MetaM Unit from do
  let env ← getEnv
  let some ci := env.find? `{target_const}
    | throwError "Canonical proposition `{target_const}` missing from environment"
  let goalType ← match ci with
    | .defnInfo di =>
      if di.type == mkSort Level.zero then
        pure (_unwrapPropAliases env di.value 8)
      else
        pure di.type
    | _ => pure ci.type
  _retrieveCompatible goalType (NameSet.ofList [{excl_list}]) {max_premises}
"""



@dataclass(frozen=True)
class RetrievalTemplate:
    """Name-only retrieval over declarations already approved by the native frontend."""

    canonical_module: str
    canonical_prop: str
    extra_imports: tuple[str, ...] = ()
    excluded_premises: tuple[str, ...] = ()
    max_premises: int = 12
    closer_max_heartbeats: int = DEFAULT_CLOSER_MAX_HEARTBEATS
    closer_max_apply_probes: int = DEFAULT_CLOSER_MAX_APPLY_PROBES
    closer_max_wall_ms: int = DEFAULT_CLOSER_MAX_WALL_MS

    def render(self, baseline_path: Path) -> str:
        return build_retrieval_probe_lean(
            canonical_module=self.canonical_module, canonical_prop=self.canonical_prop,
            extra_imports=self.extra_imports, excluded_premises=self.excluded_premises,
            max_premises=self.max_premises, baseline_out_path=str(baseline_path),
            closer_max_heartbeats=self.closer_max_heartbeats,
            closer_max_apply_probes=self.closer_max_apply_probes,
            closer_max_wall_ms=self.closer_max_wall_ms,
        )
