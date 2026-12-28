import erdos_verifier.lean_syntax_emit

open Lean Parser Elab Frontend ErdosVerifier.SyntaxAst ErdosVerifier.SyntaxEmit

namespace ErdosVerifier.Frontend

private def heartbeatLimit : Nat := 400000

private structure Request where
  request_id : String
  module : String
  source : String
  source_sha256 : String
  role : String
  output : String
  local_imports : Array String
  operation : String
  deriving FromJson

private structure SignatureEquivRequest where
  request_id : String
  module : String
  header : String
  context_commands : Array String
  decl_prefixes : Array String
  signature : String
  canonical_name : String
  universe_params : Array String
  source_sha256 : String
  role : String
  local_imports : Array String
  operation : String
  deriving FromJson

private structure SourceSurveyRequest where
  request_id : String
  module : String
  source : String
  source_sha256 : String
  role : String
  local_imports : Array String
  survey_options : Array String
  reuse_header : Bool
  operation : String
  deriving FromJson

private structure Channel where
  input : IO.FS.Handle
  output : IO.FS.Handle
  requestId : String
  module : String
  sourceSha256 : String
  role : String
  operation : String

private structure HeaderCache where
  key : String
  env : Environment
  kinds : SyntaxInventory

private def syntaxPayload (errors imports headers : Array String)
    (commands : Array Json) : Json :=
  Json.mkObj [("parse_errors", toJson errors), ("imports", toJson imports),
    ("header_kinds", toJson headers), ("commands", toJson commands),
    ("locked_syntax", toJson (#[] : Array Json))]

private def event (channel : Channel) (index : Nat) (phase : String)
    (payload : Json) (ast : String := "") (heartbeats : Array Nat := #[])
    (outOfBudget : Bool := false) (diagnostics : Array Json := #[]) : Json :=
  Json.mkObj [("request_id", toJson channel.requestId),
    ("module", toJson channel.module),
    ("source_sha256", toJson channel.sourceSha256),
    ("role", toJson channel.role), ("index", toJson index),
    ("phase", toJson phase), ("syntax", payload), ("ast", toJson ast),
    ("command_heartbeats", toJson heartbeats), ("out_of_budget", toJson outOfBudget),
    ("diagnostics", toJson diagnostics),
    ("options", Json.mkObj [("max_heartbeats", toJson heartbeatLimit),
      ("async_elaboration", toJson false), ("trust_level", toJson (0 : Nat))])]

private def send (channel : Channel) (message : Json) : IO String := do
  let bytes := message.compress
  channel.output.putStrLn bytes
  channel.output.flush
  return bytes

private def sendTerminal (channel : Channel) (index : Nat) (phase : String)
    (errors : Array String) (costs : Array Nat := #[])
    (outOfBudget : Bool := false) (diagnostics : Array Json := #[]) : IO Unit :=
  discard <| send channel <| event channel index phase
    (syntaxPayload errors #[] #[] #[]) "" costs outOfBudget diagnostics

private def approve (channel : Channel) (message : Json) : IO Bool := do
  let sent ← send channel message
  let line ← channel.input.getLine
  let answer ← IO.ofExcept <| Json.parse line
  let approved ← IO.ofExcept <| answer.getObjValAs? Bool "approve"
  let echo ← IO.ofExcept <| answer.getObjValAs? String "event"
  let object ← IO.ofExcept answer.getObj?
  unless echo == sent && object.toList.length == 2 do
    throw <| IO.userError "missing, foreign, stale or refused command approval"
  return approved

private structure LoopOutcome where
  index : Nat
  costs : Array Nat
  log : MessageLog
  refused : Bool
  driverError : Option (Nat × String × String)
  kinds : SyntaxInventory

private def driverDiagnostic (line : Nat) (kind message : String) : Json :=
  Json.mkObj [
    ("severity", toJson "error"), ("kind", toJson kind),
    ("line", toJson (max 1 line)), ("column", toJson (0 : Nat)),
    ("message", toJson message)]

private def appendDriverError (errors : Array String) (diagnostics : Array Json)
    (driverError : Option (Nat × String × String)) : Array String × Array Json :=
  match driverError with
  | some (line, kind, message) =>
    (errors.push s!"{max 1 line}:0: {message}",
      diagnostics.push (driverDiagnostic line kind message))
  | none => (errors, diagnostics)

private def rejectLoop (index : Nat) (costs : Array Nat) (log : MessageLog)
    (kinds : SyntaxInventory) (fileMap : FileMap) (stx : Syntax)
    (kind message : String) : LoopOutcome :=
  { index, costs, log, refused := false, kinds,
    driverError := some (max 1 (lineOf fileMap stx), kind, message) }

private partial def loop (channel : Channel) (kinds : SyntaxInventory)
    (forbidden : Array Name) (index : Nat) (costs : Array Nat) (log : MessageLog)
    (prefixesOnly : Bool := false) : FrontendM LoopOutcome := do
  updateCmdPos
  let state ← getCommandState
  let input ← getInputContext
  let parser ← getParserState
  let scope := state.scopes.head!
  let context := {
    env := state.env, options := scope.opts
    currNamespace := scope.currNamespace, openDecls := scope.openDecls
  }
  let freshMessages : MessageLog := { loggedKinds := state.messages.loggedKinds }
  let (command, next, messages) := parseCommand input context parser freshMessages
  setParserState next
  setMessages messages
  let log := log ++ messages
  if messages.hasErrors then
    return { index, costs, log, refused := false, driverError := none, kinds }
  if isTerminalCommand command then
    unless command.getKind == `Lean.Parser.Command.eoi
        && next.pos == input.inputString.rawEndPos do
      return rejectLoop index costs log kinds input.fileMap command "FORBIDDEN_TERMINAL"
        "FORBIDDEN_TERMINAL: premature terminal command or unconsumed source"
    return { index, costs, log, refused := false, driverError := none, kinds }
  if prefixesOnly then
    unless command.getKind == `Lean.Parser.Command.open
        || command.getKind == `Lean.Parser.Command.set_option do
      return rejectLoop index costs log kinds input.fileMap command
        "FORBIDDEN_DECL_PREFIX" "FORBIDDEN_DECL_PREFIX"
  let isMixfix := command.getKind == `Lean.Parser.Command.mixfix
  if isMixfix then
    unless channel.role == "statement" do
      return rejectLoop index costs log kinds input.fileMap command
        "FORBIDDEN_MIXFIX_ROLE" "FORBIDDEN_MIXFIX_ROLE"
    let ranges ← IO.ofExcept ErdosVerifier.Mixfix.symbolRanges
    match ErdosVerifier.Mixfix.readDeclaration state.env command ranges with
    | .ok _ => pure ()
    | .error reason =>
      return rejectLoop index costs log kinds input.fileMap command reason reason
  else if (collectAllKinds command #[]).contains "Lean.Parser.Command.mixfix" then
    return rejectLoop index costs log kinds input.fileMap command
      "FORBIDDEN_MIXFIX_NESTED" "FORBIDDEN_MIXFIX_NESTED"
  let scopes := collectForbiddenScopes forbidden context command
  let facts := inspectCommandList kinds #[] scopes input false command #[]
  let approved ← approve channel <| event channel index "command"
    (syntaxPayload #[] #[] #[] facts) (syntaxTreeJson command).compress
  unless approved do
    return { index, costs, log, refused := true, driverError := none, kinds }
  -- This is the identical Syntax value which produced the approved event.
  let before ← IO.getNumHeartbeats
  elabCommandAtFrontend command
  let used := ((← IO.getNumHeartbeats) - before + 999) / 1000
  let costs := costs.push used
  let commandState ← getCommandState
  let log := log ++ commandState.messages
  if commandState.messages.hasErrors && channel.operation == "compile" then
    return { index := index + 1, costs, log, refused := false, driverError := none, kinds }
  let kinds := if isMixfix then Id.run do
    let updated := inventory commandState.env
    let added := updated.termKinds.toList.filterMap fun (kind, _) =>
      if kinds.termKinds.contains kind then none else some kind
    return { updated with verifiedMixfixKinds := kinds.verifiedMixfixKinds ++ added.toArray }
    else kinds
  loop channel kinds forbidden (index + 1) costs log prefixesOnly

private def hasHeartbeatError (log : MessageLog) : Bool :=
  log.reportedPlusUnreported.toList.any fun message =>
    Exception.isMaxHeartbeat (.error Syntax.missing message.data)

private def surveyBoolOptionName : String → Option Name
  | "autoImplicit" => some `autoImplicit
  | "relaxedAutoImplicit" => some `relaxedAutoImplicit
  | "pp.unicode.fun" => some `pp.unicode.fun
  | "pp.proofs.withType" => some `pp.proofs.withType
  | "warn.sorry" => some `warn.sorry
  | "linter.privateModule" => some `linter.privateModule
  | "linter.unusedVariables" => some `linter.unusedVariables
  | "linter.style.formal_proof_palomar" => some `linter.style.formal_proof_palomar
  | "linter.style.copyright.formalConjectures" => some `linter.style.copyright.formalConjectures
  | "linter.style.namespace" => some `linter.style.namespace
  | "linter.style.stubs" => some `linter.style.stubs
  | "linter.style.openClassical" => some `linter.style.openClassical
  | "linter.style.ams_attribute" => some `linter.style.ams_attribute
  | "linter.style.category_attribute" => some `linter.style.category_attribute
  | "linter.style.conditional_formal_proof" => some `linter.style.conditional_formal_proof
  | "linter.style.moduleDocstring" => some `linter.style.moduleDocstring
  | "linter.style.latex_docstring" => some `linter.style.latex_docstring
  | "linter.style.imports" => some `linter.style.imports
  | _ => none

private def applySurveyOption (opts : Options) (entry : String) : Except String Options :=
  match entry.splitOn "=" with
  | [key, "true"] =>
    if key == "pp.proofs.withType" || key == "warn.sorry" then
      .error s!"FORBIDDEN_SURVEY_OPTION: {entry}"
    else match surveyBoolOptionName key with
      | some name => .ok (opts.setBool name true)
      | none => .error s!"FORBIDDEN_SURVEY_OPTION: {entry}"
  | [key, "false"] =>
    if key == "pp.unicode.fun" then .error s!"FORBIDDEN_SURVEY_OPTION: {entry}"
    else match surveyBoolOptionName key with
      | some name => .ok (opts.setBool name false)
      | none => .error s!"FORBIDDEN_SURVEY_OPTION: {entry}"
  | _ => .error s!"FORBIDDEN_SURVEY_OPTION: {entry}"

private def importedMixfixKinds (env : Environment) (kinds : SyntaxInventory)
    (localImports : Array String) : Array Name :=
  if localImports.isEmpty then #[]
  else (kinds.termKinds.toList.filterMap fun (kind, _) =>
    let mod := (env.getModuleIdxFor? kind).map (fun i => env.header.moduleNames[i]!.toString)
    if mod.any localImports.contains then some kind else none).toArray

private def runModule (channel : Channel) (forbidden : Array Name) (source : String)
    (localImports : Array String) (surveyOptions : Array String) (outputPath : Option String)
    (cache : Option HeaderCache) : IO (Option HeaderCache) := do
  let input := mkInputContext source s!"{channel.module}.lean"
  let (header, parser, messages) ← parseHeader input
  let errors ← collectErrors messages true
  if !errors.isEmpty then
    discard <| send channel <| event channel 0 "error" (syntaxPayload errors #[] #[] #[])
      "" #[] false (← collectDiagnostics messages)
    return cache
  let approved ← approve channel <| event channel 0 "header"
    (syntaxPayload #[] (extractImports header) (dedup (collectAllKinds header.raw #[])) #[])
    (syntaxTreeJson header.raw).compress
  unless approved do
    discard <| send channel <| event channel 0 "refused" (syntaxPayload #[] #[] #[] #[])
    return cache
  -- These are driver-owned, never sourced from arguments or the caller's environment.
  let baseOptions := maxHeartbeats.set (Elab.async.set {} false) heartbeatLimit
  let options ← IO.ofExcept <| surveyOptions.foldlM applySurveyOption baseOptions
  let key := (toJson ((syntaxTreeJson header.raw).compress,
    localImports, (← IO.getEnv "LEAN_SYSROOT"),
    (← IO.getEnv "LEAN_PATH"), heartbeatLimit)).compress
  let (env, messages, kinds) ← match cache with
    | some cached =>
      if cached.key == key then
        pure (cached.env.setMainModule channel.module.toName, messages, cached.kinds)
      else loadHeader header options messages input
    | none => loadHeader header options messages input
  if messages.hasErrors then
    discard <| send channel <| event channel 1 "error"
      (syntaxPayload (← collectErrors messages true) #[] #[] #[])
      "" #[] false (← collectDiagnostics messages)
    return cache
  let cache := some { key, env, kinds }
  let (outcome, state) ←
      (loop channel kinds forbidden 1 #[] messages |>.run { inputCtx := input }).run {
    commandState := Command.mkState env messages options
    parserState := parser
    cmdPos := parser.pos
  }
  let (errors, diagnostics) := appendDriverError
    (← collectErrors outcome.log true) (← collectDiagnostics outcome.log) outcome.driverError
  if outcome.refused then
    discard <| send channel <| event channel outcome.index "refused"
      (syntaxPayload #[] #[] #[] #[]) "" outcome.costs false diagnostics
    return cache
  if !errors.isEmpty then
    discard <| send channel <| event channel outcome.index "error"
      (syntaxPayload errors #[] #[] #[]) "" outcome.costs (hasHeartbeatError outcome.log) diagnostics
    return cache
  if let some out := outputPath then
    writeModule state.commandState.env out
  discard <| send channel <| event channel outcome.index "done"
    (syntaxPayload #[] #[] #[] #[]) "" outcome.costs false diagnostics
  return cache
where
  loadHeader header options messages input := do
    let (env, messages) ← processHeader header options messages input
      (mainModule := channel.module.toName) (trustLevel := 0)
    let base := inventory env
    return (env, messages, { base with verifiedMixfixKinds := importedMixfixKinds env base localImports })

private def parseDeclSignature (sigCtx : ParserModuleContext)
    (input : InputContext) : IO (Except String (InputContext × Syntax × Syntax)) := do
  let trimmed := input.inputString.trimAscii.toString
  if trimmed.isEmpty then
    return .error "empty declaration signature"
  let prefixText :=
    if trimmed.startsWith ".{" then "private axiom _fc_orig_decl"
    else "private axiom _fc_orig_decl "
  let wrapped := mkInputContext (prefixText ++ trimmed ++ "\n") input.fileName
  let (cmd, next, msgs1) := parseCommand wrapped sigCtx {} {}
  if msgs1.hasErrors then
    let errs ← collectErrors msgs1 false
    return .error (String.intercalate "; " errs.toList)
  unless cmd.getKind == `Lean.Parser.Command.declaration && cmd.getNumArgs == 2
      && cmd[1].getKind == `Lean.Parser.Command.axiom && cmd[1].getNumArgs == 3
      && cmd[1][1].getKind == `Lean.Parser.Command.declId && cmd[1][1].getNumArgs == 2
      && cmd[1][1][0].isIdent && cmd[1][1][0].getId == `_fc_orig_decl
      && cmd[1][2].getKind == `Lean.Parser.Command.declSig do
    return .error "parsed syntax is not a declaration signature"
  let (tailCmd, next2, msgs2) := parseCommand wrapped sigCtx next {}
  if msgs2.hasErrors || tailCmd.getKind != `Lean.Parser.Command.eoi
      || next2.pos != wrapped.inputString.rawEndPos then
    return .error "trailing tokens after declaration signature"
  return .ok (wrapped, cmd[1][1][1], cmd[1][2])

private def runFrontend {α : Type} (input : InputContext) (state : Frontend.State)
    (action : FrontendM α) : IO (α × Frontend.State) :=
  (action.run { inputCtx := input }).run { state with parserState := {}, cmdPos := 0 }

private def elabDriverSyntax (cmd : Syntax) (costs : Array Nat) (log : MessageLog) :
    FrontendM (Array Nat × MessageLog × Bool) := do
  let before ← IO.getNumHeartbeats
  elabCommandAtFrontend cmd
  let used := ((← IO.getNumHeartbeats) - before + 999) / 1000
  let cs ← getCommandState
  return (costs.push used, log ++ cs.messages, cs.messages.hasErrors)

private def checkSignatureEquiv (channel : Channel) (forbidden : Array Name)
    (request : SignatureEquivRequest) : IO Unit := do
  let headerInput := mkInputContext request.header s!"{request.module}.header.lean"
  let (header, headerParser, headerMessages) ← parseHeader headerInput
  let headerErrors ← collectErrors headerMessages true
  if !headerErrors.isEmpty then
    discard <| send channel <| event channel 0 "error" (syntaxPayload headerErrors #[] #[] #[])
    return
  if headerParser.pos != headerInput.inputString.rawEndPos then
    discard <| send channel <| event channel 0 "error"
      (syntaxPayload #["trailing text after module header"] #[] #[] #[])
    return
  let approved ← approve channel <| event channel 0 "header"
    (syntaxPayload #[] (extractImports header) (dedup (collectAllKinds header.raw #[])) #[])
    (syntaxTreeJson header.raw).compress
  unless approved do
    discard <| send channel <| event channel 0 "refused" (syntaxPayload #[] #[] #[] #[])
    return
  let options := maxHeartbeats.set (Elab.async.set {} false) heartbeatLimit
  let (env, messages) ← processHeader header options headerMessages headerInput
    (mainModule := request.module.toName) (trustLevel := 0)
  if messages.hasErrors then
    discard <| send channel <| event channel 1 "error"
      (syntaxPayload (← collectErrors messages true) #[] #[] #[])
    return
  let baseKinds := inventory env
  let mut kinds := {
    baseKinds with verifiedMixfixKinds := importedMixfixKinds env baseKinds request.local_imports
  }
  let mut index : Nat := 1
  let mut costs : Array Nat := #[]
  let mut log : MessageLog := messages
  let mut state : Frontend.State := {
    commandState := Command.mkState env messages options
    parserState := {}
    cmdPos := 0
  }
  let driverInput := mkInputContext "" s!"{request.module}.driver.lean"
  if !request.context_commands.isEmpty then
    let ctxText := String.intercalate "\n" request.context_commands.toList ++ "\n"
    let ctxInput := mkInputContext ctxText s!"{request.module}.context.lean"
    let (outcome, nextState) ←
      runFrontend ctxInput state (loop channel kinds forbidden index costs log)
    index := outcome.index; costs := outcome.costs; log := outcome.log
    kinds := outcome.kinds; state := nextState
    let (ctxErrors, ctxDiags) := appendDriverError
      (← collectErrors log true) (← collectDiagnostics log) outcome.driverError
    if outcome.refused then
      sendTerminal channel index "refused" #[] costs false ctxDiags; return
    if !ctxErrors.isEmpty then
      sendTerminal channel index "error" ctxErrors costs (hasHeartbeatError log) ctxDiags; return
  let hasPrefixes := !request.decl_prefixes.isEmpty
  let savedScopeDepth := state.commandState.scopes.length
  if hasPrefixes then
    let pushedScope : Command.Scope := { state.commandState.scopes.head! with header := "" }
    state := { state with commandState := { state.commandState with
      scopes := pushedScope :: state.commandState.scopes } }
    let prefText := String.intercalate "\n" request.decl_prefixes.toList ++ "\n"
    let prefInput := mkInputContext prefText s!"{request.module}.prefixes.lean"
    let (outcome, nextState) ←
      runFrontend prefInput state
        (loop channel kinds forbidden index costs log (prefixesOnly := true))
    index := outcome.index; costs := outcome.costs; log := outcome.log
    kinds := outcome.kinds; state := nextState
    let (prefErrors, prefDiags) := appendDriverError
      (← collectErrors log true) (← collectDiagnostics log) outcome.driverError
    if outcome.refused then
      sendTerminal channel index "refused" #[] costs false prefDiags; return
    if !prefErrors.isEmpty then
      sendTerminal channel index "error" prefErrors costs (hasHeartbeatError log) prefDiags; return
    if state.commandState.scopes.length != savedScopeDepth + 1 then
      sendTerminal channel index "error" #["declaration prefixes altered section scope depth"]
        costs false (← collectDiagnostics log); return
  let sigInput := mkInputContext request.signature s!"{request.module}.signature.lean"
  let sigScope := state.commandState.scopes.head!
  let sigCtx : ParserModuleContext := {
    env := state.commandState.env, options := sigScope.opts
    currNamespace := sigScope.currNamespace, openDecls := sigScope.openDecls
  }
  let (wrappedSigInput, optUniv, declSig) ← match (← parseDeclSignature sigCtx sigInput) with
    | .ok triple => pure triple
    | .error err =>
      sendTerminal channel index "error" #[err] costs false (← collectDiagnostics log); return
  let sigNode := Syntax.node .none `Lean.Parser.Command.declSig #[optUniv, declSig]
  let sigScopes := collectForbiddenScopes forbidden sigCtx sigNode
  let sigFacts := inspectCommandList kinds #[] sigScopes wrappedSigInput false sigNode #[]
  let sigApproved ← approve channel <| event channel index "signature"
    (syntaxPayload #[] #[] #[] sigFacts) (syntaxTreeJson sigNode).compress
  unless sigApproved do
    sendTerminal channel index "refused" #[] costs false (← collectDiagnostics log); return
  index := index + 1
  let currNs := sigScope.currNamespace
  let origName := mkPrivateName state.commandState.env (currNs ++ `_fc_orig_decl)
  let checkName := mkPrivateName state.commandState.env (currNs ++ `_fc_orig_equiv_check)
  let canonCheckName := mkPrivateName state.commandState.env (currNs ++ `_fc_canon_prop_check)
  if state.commandState.env.contains origName || state.commandState.env.contains checkName
      || state.commandState.env.contains canonCheckName then
    sendTerminal channel index "error" #["reserved equivalence declaration already exists"]
      costs false (← collectDiagnostics log); return
  let origIdent := mkIdent `_fc_orig_decl
  let ((nextCosts, nextLog, axiomFailed), nextState) ← runFrontend driverInput state do
    let template ← runCommandElabM `(command| private axiom $origIdent : True)
    let axiomBase := template.raw[1]
    let declId := axiomBase[1].setArg 1 optUniv
    let axiomNode := (axiomBase.setArg 1 declId).setArg 2 declSig
    elabDriverSyntax (template.raw.setArg 1 axiomNode) costs log
  costs := nextCosts; log := nextLog; state := nextState
  if axiomFailed then
    sendTerminal channel index "error" (← collectErrors log true) costs
      (hasHeartbeatError log) (← collectDiagnostics log); return
  if hasPrefixes then
    state := { state with commandState := { state.commandState with
      scopes := state.commandState.scopes.tail! } }
  let env := state.commandState.env
  let diagnostics ← collectDiagnostics log
  let canonName := request.canonical_name.toName
  let some canonInfo := env.find? canonName | do
    sendTerminal channel index "error"
      #[s!"canonical declaration {request.canonical_name} not found"] costs false diagnostics; return
  let dupCanonNames := env.constants.map₂.foldl (init := (#[] : Array Name)) fun acc name _ =>
    if name != canonName && !name.isInternal && !name.isInternalDetail
        && name.isStr && name.getString! == request.canonical_name then acc.push name else acc
  if !dupCanonNames.isEmpty then
    let namesStr := String.intercalate ", " (dupCanonNames.toList.map toString)
    sendTerminal channel index "error"
      #[s!"ambiguous canonical declaration {request.canonical_name} shadowed in context by {namesStr}"]
      costs false diagnostics; return
  let some origInfo := env.find? origName | do
    sendTerminal channel index "error" #["placeholder declaration was not elaborated"]
      costs false diagnostics; return
  let isOrigAxiom := match origInfo with | .axiomInfo _ => true | _ => false
  unless isOrigAxiom do
    sendTerminal channel index "error" #["placeholder declaration is not an axiom"]
      costs false diagnostics; return
  let kernelHeartbeats : USize := (heartbeatLimit * 1000).toUSize
  let kernelRecDepth : USize := (maxRecDepth.get options).toUSize
  let propSort := Expr.sort Level.zero
  let eqOne := Expr.const ``Eq [Level.succ Level.zero]
  let reflOne := Expr.const ``Eq.refl [Level.succ Level.zero]
  let canonSelf := Expr.const canonName (canonInfo.levelParams.map Level.param)
  let canonCheckDecl := Declaration.thmDecl {
    name := canonCheckName, levelParams := canonInfo.levelParams
    type := mkApp3 eqOne propSort canonSelf canonSelf
    value := mkApp2 reflOne propSort canonSelf
  }
  match env.addDeclCore kernelHeartbeats kernelRecDepth canonCheckDecl none true with
  | .ok _ => pure ()
  | .error .deterministicTimeout =>
    sendTerminal channel index "error"
      #[s!"kernel heartbeat limit exceeded checking {request.canonical_name}"] costs true diagnostics
    return
  | .error exc =>
    let msg ← (exc.toMessageData options).toString
    sendTerminal channel index "error"
      #[s!"canonical declaration {request.canonical_name} does not have type Prop: {msg}"]
      costs false diagnostics; return
  if origInfo.levelParams.length != canonInfo.levelParams.length
      || (!request.universe_params.isEmpty
          && origInfo.levelParams.length != request.universe_params.size) then
    let msg := s!"universe parameter count mismatch: signature has {origInfo.levelParams.length}, canonical has {canonInfo.levelParams.length}"
    sendTerminal channel index "not_equal" #[msg] costs false diagnostics; return
  let freshLevels : List Name :=
    (List.range origInfo.levelParams.length).map fun i => Name.mkSimple s!"_fc_eq_u_{i}"
  let levelExprs : List Level := freshLevels.map Level.param
  let origType := origInfo.type.instantiateLevelParams origInfo.levelParams levelExprs
  let canonExpr := Expr.const canonName levelExprs
  let checkDecl := Declaration.thmDecl {
    name := checkName, levelParams := freshLevels
    type := mkApp3 eqOne propSort origType canonExpr
    value := mkApp2 reflOne propSort origType
  }
  let before ← IO.getNumHeartbeats
  let kernelRes := env.addDeclCore kernelHeartbeats kernelRecDepth checkDecl none true
  costs := costs.push (((← IO.getNumHeartbeats) - before + 999) / 1000)
  match kernelRes with
  | .ok checkedEnv =>
    unless checkedEnv.contains checkName do
      sendTerminal channel index "error" #["equivalence theorem was not added to environment"]
        costs false diagnostics; return
    sendTerminal channel index "equal" #[] costs false diagnostics
  | .error (exc@(.declTypeMismatch _ _ _)) =>
    sendTerminal channel index "not_equal" #[← (exc.toMessageData options).toString]
      costs false diagnostics
  | .error .deterministicTimeout =>
    sendTerminal channel index "error"
      #["kernel heartbeat limit exceeded during signature equivalence check"] costs true diagnostics
  | .error exc =>
    sendTerminal channel index "error"
      #[s!"kernel error during signature equivalence check: {← (exc.toMessageData options).toString}"]
      costs false diagnostics

private def mkChannel (input output : IO.FS.Handle) (requestId module sourceSha256 role operation : String) : Channel :=
  { input, output, requestId, module, sourceSha256, role, operation }

private partial def serve (input output : IO.FS.Handle) (forbidden : Array Name)
    (cache : Option HeaderCache := none) (mode : String := "fresh") : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let raw ← IO.ofExcept <| Json.parse line
  let op ← IO.ofExcept <| raw.getObjValAs? String "operation"
  if op == "signature_equiv" then
    unless mode == "fresh" do throw <| IO.userError "signature_equiv requested in an advice process"
    let r : SignatureEquivRequest ← IO.ofExcept <| fromJson? raw
    checkSignatureEquiv (mkChannel input output r.request_id r.module r.source_sha256 r.role r.operation) forbidden r
    return
  if op == "source_survey" then
    unless mode == "fresh" || mode == "survey" do throw <| IO.userError "source_survey requested in a non-survey process"
    let r : SourceSurveyRequest ← IO.ofExcept <| fromJson? raw
    let ch := mkChannel input output r.request_id r.module r.source_sha256 r.role r.operation
    let cache ← runModule ch forbidden r.source r.local_imports r.survey_options none cache
    if r.reuse_header then serve input output forbidden cache "survey"
    return
  let r : Request ← IO.ofExcept <| fromJson? raw
  unless (r.operation == "advice" && (mode == "fresh" || mode == "advice"))
      || (r.operation == "compile" && mode == "fresh") do
    throw <| IO.userError "invalid operation or compile requested in an advice process"
  let ch := mkChannel input output r.request_id r.module r.source_sha256 r.role r.operation
  let outputPath := if r.operation == "compile" then some r.output else none
  let cache ← runModule ch forbidden r.source r.local_imports #[] outputPath cache
  if r.operation == "advice" then serve input output forbidden cache "advice"

end ErdosVerifier.Frontend

def main (args : List String) : IO Unit := do
  let inputFd :: outputFd :: dynlibs := args |
    throw <| IO.userError "expected two protocol descriptors"
  unless args.all (·.toNat?.isSome) && dynlibs.length <= 1 do
    throw <| IO.userError "invalid protocol descriptor"
  let input ← IO.FS.Handle.mk s!"/proc/self/fd/{inputFd}" .read
  let output ← IO.FS.Handle.mk s!"/proc/self/fd/{outputFd}" .write
  let forbidden ← IO.ofExcept ErdosVerifier.SyntaxEmit.forbiddenScopeNames
  initSearchPath (← findSysroot)
  for fd in dynlibs do Lean.loadDynlib s!"/proc/self/fd/{fd}"
  unsafe enableInitializersExecution
  ErdosVerifier.Frontend.serve input output forbidden
