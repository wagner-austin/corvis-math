import erdos_verifier.lean_syntax_ast
import erdos_verifier.lean_syntax_mixfix

open Lean Parser ErdosVerifier.SyntaxAst

namespace ErdosVerifier.SyntaxEmit

structure SyntaxInventory where
  tacKinds : PersistentHashMap SyntaxNodeKind Unit
  convKinds : PersistentHashMap SyntaxNodeKind Unit
  doElemKinds : PersistentHashMap SyntaxNodeKind Unit
  termKinds : PersistentHashMap SyntaxNodeKind Unit
  registeredKinds : SyntaxNodeKindSet
  dumpAst : Bool := false
  verifiedMixfixKinds : Array Name := #[]

/-- Read category metadata from a separate copy; never activate syntax in the parser state. -/
def inventory (env : Environment) : SyntaxInventory := Id.run do
  let allScopes := (parserExtension.ext.getState env).scopedEntries.map.toList.foldl
    (fun copy (scope, _) => parserExtension.activateScoped copy scope) env
  let state := parserExtension.getState allScopes
  let kinds (category : Name) := match state.categories.find? category with
    | some entry => entry.kinds
    | none => {}
  return {
    tacKinds := kinds `tactic
    convKinds := kinds `conv
    doElemKinds := kinds `doElem
    termKinds := kinds `term
    registeredKinds := state.kinds
  }

/-- Forbidden scope names are policy provenance; activating a copy only inspects their use. -/
def forbiddenScopeNames : Except String (Array Name) := do
  let registry ← Json.parse (include_str "lean_term_kinds.json")
  let reviews ← registry.getObjValAs? (Array Json) "scoped_review"
  let mut names := #[]
  for row in reviews do
    if (← row.getObjValAs? String "decision") == "refuse_scope" then
      names := names.push (← row.getObjValAs? String "scope").toName
  return names

private def scopeContext (context : ParserModuleContext) (decl : Syntax) : ParserModuleContext :=
  let names := if decl.getKind == `Lean.Parser.Command.openSimple then decl[0].getArgs
    else if decl.getKind == `Lean.Parser.Command.openScoped then decl[1].getArgs
    else #[decl[0]]
  names.foldl (fun ctx name =>
    let scopes := ResolveName.resolveNamespace ctx.env ctx.currNamespace ctx.openDecls name.getId
    let env := scopes.foldl (fun env scope => parserExtension.activateScoped env scope) ctx.env
    { ctx with env }) context

partial def collectForbiddenScopes (forbidden : Array Name) (context : ParserModuleContext)
    (stx : Syntax) : Array String :=
  let active := match (parserExtension.ext.getState context.env).stateStack with
    | state :: _ => state.activeScopes
    | [] => {}
  let here := forbidden.filterMap fun name =>
    if active.contains name then some name.toString else none
  if stx.getKind == `Lean.Parser.Command.in
      && stx[0].getKind == `Lean.Parser.Command.open then
    here ++ collectForbiddenScopes forbidden (scopeContext context stx[0][1]) stx[2]
  else if stx.getKind == `Lean.Parser.Term.open || stx.getKind == `Lean.Parser.Tactic.open then
    here ++ collectForbiddenScopes forbidden (scopeContext context stx[1]) stx[3]
  else if stx.getKind == `Lean.Parser.Command.open then
    here ++ collectForbiddenScopes forbidden (scopeContext context stx[1]) Syntax.missing
  else if stx.getKind == `Lean.Parser.Command.namespace then
    let target := context.currNamespace ++ stx[1].getId
    let env := parserExtension.activateScoped context.env target
    here ++ collectForbiddenScopes forbidden { context with env } Syntax.missing
  else
    stx.getArgs.foldl (fun acc child => acc ++ collectForbiddenScopes forbidden context child) here

partial def inspectCommandList
    (g : SyntaxInventory)
    (mixfixes : Array ErdosVerifier.Mixfix.Declaration)
    (forbiddenScopes : Array String)
    (ictx : InputContext)
    (underOpenIn : Bool)
    (stx : Syntax)
    (acc : Array Json) : Array Json :=
  let k := stx.getKind.toString
  if k == "Lean.Parser.Command.in" && stx.getNumArgs >= 3 then
    let lhs := stx.getArg 0
    let bodyOpen := underOpenIn || isOpenCommandKind lhs.getKind.toString
    let acc := inspectCommandList g mixfixes forbiddenScopes ictx underOpenIn lhs acc
    inspectCommandList g mixfixes forbiddenScopes ictx bodyOpen (stx.getArg 2) acc
  else if k == "Lean.Parser.Command.mutual" && stx.getNumArgs >= 2 then
    (stx.getArg 1).getArgs.foldl
      (fun a c => inspectCommandList g mixfixes forbiddenScopes ictx underOpenIn c a) acc
  else
    let text :=
      if k == "Lean.Parser.Command.set_option" then sliceSpan ictx.inputString stx
      else ""
    let openInCfg := (underOpenIn && subtreeHasConfig stx) || subtreeHasOpenInConfig stx
    let kinds := dedup (collectAllKinds stx #[])
    let usedMixfixes := mixfixes.filter fun decl => kinds.contains decl.kind.toString
    let importedMixfixes := g.verifiedMixfixKinds.filter (fun name => kinds.contains name.toString)
    let termKinds := mixfixes.foldl (fun kinds decl => kinds.insert decl.kind ()) g.termKinds
    let fields := [
      ("kind", Json.str k),
      ("decl_kind", Json.str (declKindOf stx)),
      ("modifiers", Json.arr ((dedup (collectModifiers stx)).map Json.str)),
      ("attrs", Json.arr (collectAttrs ictx.inputString stx #[])),
      ("tactics", Json.arr (collectTactics g.tacKinds g.convKinds g.doElemKinds ictx.inputString stx #[])),
      ("set_options", Json.arr ((dedup (collectSetOptions ictx.inputString stx #[])).map Json.str)),
      ("all_kinds", toJson kinds),
      ("forbidden_scopes", toJson (dedup forbiddenScopes)),
      ("term_kinds", toJson (dedup (collectTermKinds termKinds g.registeredKinds stx #[]))),
      ("mixfix_kinds", toJson (usedMixfixes.map (·.kind.toString) ++ importedMixfixes.map Name.toString)),
      ("idents", toJson (dedup
        (collectIdents stx #[] ++ usedMixfixes.map (·.body.toString)))),
      ("decl_names", Json.arr ((dedup (collectDeclNames stx #[])).map Json.str)),
      ("local_binders", Json.arr ((dedup (collectLocalBinders stx #[])).map Json.str)),
      ("has_open_in_config", Json.bool openInCfg),
      ("text", Json.str text),
      ("line", Json.num (lineOf ictx.fileMap stx))
    ]
    let fields := if g.dumpAst then fields ++ [("ast", syntaxTreeJson stx)] else fields
    acc.push <| Json.mkObj fields

def collectErrors (ms : MessageLog) (includeLocation : Bool := false) : IO (Array String) := do
  let mut errs : Array String := #[]
  for m in ms.reportedPlusUnreported.toList do
    if m.severity == .error then
      let text ← m.data.toString
      errs := errs.push <| if includeLocation then s!"{m.pos.line}:{m.pos.column}: {text}" else text
  return errs

def collectDiagnostics (ms : MessageLog) : IO (Array Json) := do
  ms.reportedPlusUnreported.toList.toArray.mapM fun m => do
    let severity := match m.severity with
      | .information => "information"
      | .warning => "warning"
      | .error => "error"
    return Json.mkObj [
      ("severity", toJson severity), ("kind", toJson m.kind.toString),
      ("line", toJson m.pos.line), ("column", toJson m.pos.column),
      ("message", toJson (← m.data.toString))]

end ErdosVerifier.SyntaxEmit

