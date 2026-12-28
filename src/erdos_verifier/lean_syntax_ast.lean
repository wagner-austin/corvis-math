import Lean.Parser
import Lean.Data.Json

open Lean Parser

namespace ErdosVerifier.SyntaxAst

private def isTrivialKind (k : String) : Bool :=
  k == "null" || k == "atom" || k == "ident" || k == "num" || k == "str"
    || k == "char" || k == "scientific" || k == "group" || k == "hygieneInfo"

def sliceSpan (input : String) (stx : Syntax) : String :=
  match stx.getPos?, stx.getTailPos? with
  | some s, some e =>
    if s.byteIdx < e.byteIdx then (s.extract input e).trimAscii.toString else ""
  | _, _ => ""

partial def collectAllKinds (stx : Syntax) (acc : Array String) : Array String :=
  let k := stx.getKind.toString
  let acc := if !isTrivialKind k then acc.push k else acc
  stx.getArgs.foldl (fun a c => collectAllKinds c a) acc

partial def collectIdents (stx : Syntax) (acc : Array String) : Array String :=
  match stx with
  | .ident _ _ val _ => acc.push val.toString
  | .node _ _ args => args.foldl (fun a c => collectIdents c a) acc
  | _ => acc

private partial def firstAtomOrIdent (stx : Syntax) : String :=
  match stx with
  | .atom _ val => val.trimAscii.toString
  | .ident _ _ val _ => val.toString
  | .node _ _ args =>
    args.foldl (fun cur c => if cur.isEmpty then firstAtomOrIdent c else cur) ""
  | _ => ""

partial def collectDeclNames (stx : Syntax) (acc : Array String) : Array String :=
  let k := stx.getKind.toString
  let acc :=
    if k == "Lean.Parser.Command.declId" && stx.getNumArgs >= 1 then
      match stx.getArg 0 with
      | .ident _ _ val _ => acc.push val.toString
      | _ => acc
    else if k == "Lean.Parser.Command.openRenamingItem" && stx.getNumArgs >= 3 then
      match stx.getArg 2 with
      | .ident _ _ val _ => acc.push val.toString
      | _ => acc
    else acc
  stx.getArgs.foldl (fun a c => collectDeclNames c a) acc

private partial def collectDirectIdents (stx : Syntax) (acc : Array String) : Array String :=
  match stx with
  | .ident _ _ val _ => acc.push val.toString
  | .node _ k args =>
    if k == `null then args.foldl (fun a c => collectDirectIdents c a) acc
    else acc
  | _ => acc

private partial def collectPatIdents (stx : Syntax) (acc : Array String) : Array String :=
  match stx with
  | .ident _ _ val _ => acc.push val.toString
  | .node _ k args =>
    let ks := k.toString
    if ks == "Lean.Parser.Term.typeSpec"
        || ks == "Lean.Parser.Term.explicitBinder"
        || ks == "Lean.Parser.Term.implicitBinder"
        || ks == "Lean.Parser.Term.strictImplicitBinder"
        || ks == "Lean.Parser.Term.instBinder" then
      acc
    else if ks == "Lean.Parser.Term.typeAscription" && args.size >= 2 then
      collectPatIdents args[1]! acc
    else
      args.foldl (fun a c => collectPatIdents c a) acc
  | _ => acc

partial def subtreeHasConfig (stx : Syntax) : Bool :=
  let k := stx.getKind.toString
  if k == "Lean.Parser.Tactic.posConfigItem"
      || k == "Lean.Parser.Tactic.negConfigItem"
      || k == "Lean.Parser.Tactic.valConfigItem"
      || k == "Lean.Parser.Tactic.config"
      || k == "Lean.Parser.Tactic.Grind.setConfig"
      || k == "Aesop.Frontend.Parser.«tactic_clause(Config:=_)»"
      || k == "Aesop.Frontend.Parser.«tactic_clause(Simp_config:=_)»"
      || k.startsWith "HammerCore.«configOption"
      || k.startsWith "Duper.«configOption"
      || ((k == "Lean.Parser.Tactic.discharger" || k == "Lean.Parser.Tactic.optDischarger")
          && stx.getNumArgs > 0) then
    true
  else
    stx.getArgs.any subtreeHasConfig

partial def collectLocalBinders (stx : Syntax) (acc : Array String) : Array String :=
  let k := stx.getKind.toString
  let acc :=
    if k == "Lean.Parser.Term.letId" && stx.getNumArgs >= 1 then
      match stx.getArg 0 with
      | .ident _ _ val _ => acc.push val.toString
      | _ => acc
    else if k == "Lean.Parser.Term.letPatDecl" && stx.getNumArgs >= 1 then
      collectPatIdents (stx.getArg 0) acc
    else if (k == "Lean.Parser.Term.explicitBinder"
        || k == "Lean.Parser.Term.implicitBinder"
        || k == "Lean.Parser.Term.strictImplicitBinder"
        || k == "Lean.Parser.Term.instBinder") && stx.getNumArgs >= 2 then
      collectDirectIdents (stx.getArg 1) acc
    else if k == "Lean.Parser.Term.basicFun" && stx.getNumArgs >= 1 then
      collectPatIdents (stx.getArg 0) acc
    else if k == "Lean.Parser.Term.forall" && stx.getNumArgs >= 2 then
      collectDirectIdents (stx.getArg 1) acc
    else if k == "Lean.binderIdent" || k == "Lean.Parser.Tactic.rcasesPat.one" then
      stx.getArgs.foldl (fun a c => collectDirectIdents c a) acc
    else if k == "Lean.Parser.Tactic.generalizeArg" && stx.getNumArgs >= 4 then
      collectDirectIdents (stx.getArg 3) acc
    else if k == "Lean.Parser.Tactic.inductionAltLHS" && stx.getNumArgs >= 3 then
      collectPatIdents (stx.getArg 2) acc
    else if k == "Lean.Parser.Term.matchAlt" && stx.getNumArgs >= 4
        && subtreeHasConfig (stx.getArg 3) then
      collectPatIdents (stx.getArg 1) acc
    else if (k == "Lean.Parser.Tactic.intro" || k == "Lean.Parser.Tactic.intros"
        || k == "Lean.Parser.Tactic.renameI") && stx.getNumArgs >= 2 then
      collectDirectIdents (stx.getArg 1) acc
    else if k == "Lean.Parser.Command.namespace" && stx.getNumArgs >= 2 then
      match stx.getArg 1 with
      | .ident _ _ val _ => acc.push val.toString
      | _ => acc
    else acc
  stx.getArgs.foldl (fun a c => collectLocalBinders c a) acc

partial def collectAttrs (input : String) (stx : Syntax) (acc : Array Json) : Array Json :=
  let k := stx.getKind.toString
  let acc :=
    if k == "Lean.Parser.Term.attrInstance" then
      let inner := if stx.getNumArgs >= 2 then stx.getArg 1 else stx
      let innerKind := inner.getKind.toString
      let lead := firstAtomOrIdent inner
      let rawText := sliceSpan input stx
      acc.push <| Json.mkObj [
        ("kind", Json.str innerKind),
        ("name", Json.str lead),
        ("text", Json.str rawText)
      ]
    else if k == "Lean.Parser.Command.eraseAttr" then
      let target := if stx.getNumArgs >= 2 then firstAtomOrIdent (stx.getArg 1) else ""
      acc.push <| Json.mkObj [
        ("kind", Json.str k),
        ("name", Json.str s!"-{target}"),
        ("text", Json.str (sliceSpan input stx))
      ]
    else acc
  stx.getArgs.foldl (fun a c => collectAttrs input c a) acc

private def setOptionHeaderText (input : String) (stx : Syntax) : String :=
  if stx.getKind == `Lean.Parser.Command.set_option then
    sliceSpan input stx
  else
    let res := stx.getArgs.foldl (fun (st : Bool × Array String) arg =>
      if st.1 then st
      else
        let s := sliceSpan input arg
        if s == "in" then (true, st.2)
        else if s.isEmpty then st
        else (false, st.2.push s)
    ) (false, #[])
    String.intercalate " " res.2.toList

partial def collectSetOptions
    (input : String)
    (stx : Syntax)
    (acc : Array String) : Array String :=
  let k := stx.getKind.toString
  let acc :=
    if k.endsWith ".set_option" || k.endsWith ".setOption" then
      acc.push (setOptionHeaderText input stx)
    else acc
  stx.getArgs.foldl (fun a c => collectSetOptions input c a) acc

private def rawConfigValue (valStx : Syntax) : String :=
  match valStx with
  | .ident _ raw val _ =>
    let rawStr := raw.toString.trimAscii.toString
    if rawStr == val.toString then s!"ident:{val}" else "<non_literal>"
  | .node _ k _ =>
    if k == `bool_litFalse then "bool_lit:false"
    else if k == `bool_litTrue then "bool_lit:true"
    else if k == `num then "num"
    else "<non_literal>"
  | _ => "<non_literal>"

private def structFieldSimpleKey (lval : Syntax) : Option String :=
  if lval.getKind.toString == "Lean.Parser.Term.structInstLVal" && lval.getNumArgs == 2
      && (lval.getArg 1).getNumArgs == 0 then
    match lval.getArg 0 with
    | .ident _ raw val _ =>
      if raw.toString.trimAscii.toString == val.toString then some val.toString else none
    | _ => none
  else none

private def structFieldPlainValue (rhs : Syntax) : String :=
  if rhs.getKind == `null && rhs.getNumArgs == 3
      && (rhs.getArg 0).getNumArgs == 0
      && (rhs.getArg 1).getNumArgs == 0 then
    let defNode := rhs.getArg 2
    if defNode.getKind == `Lean.Parser.Term.structInstFieldDef
        && defNode.getNumArgs == 3
        && (defNode.getArg 1).getNumArgs == 0 then
      rawConfigValue (defNode.getArg 2)
    else "<non_literal>"
  else "<non_literal>"

private def collectStructInstFields
    (fieldsNode : Syntax)
    (acc : Array Json) : Array Json :=
  let inner :=
    if fieldsNode.getKind.toString == "Lean.Parser.Term.structInstFields"
        && fieldsNode.getNumArgs == 1 then
      (fieldsNode.getArg 0).getArgs
    else
      fieldsNode.getArgs
  inner.foldl (fun a item =>
    let ik := item.getKind.toString
    if ik == "atom" || ik == "«,»" then
      a
    else if ik == "Lean.Parser.Term.structInstField" && item.getNumArgs == 2 then
      match structFieldSimpleKey (item.getArg 0) with
      | some fname =>
        a.push <| Json.mkObj [
          ("key", Json.str fname),
          ("val", Json.str (structFieldPlainValue (item.getArg 1)))
        ]
      | none =>
        a.push <| Json.mkObj [("key", Json.str "config"), ("val", Json.str "<non_literal>")]
    else
      a.push <| Json.mkObj [("key", Json.str "config"), ("val", Json.str "<non_literal>")]
  ) acc

private def collectStructInstFlags (stx : Syntax) (acc : Array Json) : Array Json :=
  if stx.getNumArgs != 6 then
    acc.push <| Json.mkObj [("key", Json.str "config"), ("val", Json.str "<non_literal>")]
  else
    let hasSources := (stx.getArg 1).getNumArgs > 0
    let hasEllipsis := (stx.getArg 3).getArgs.any fun c =>
      c.getKind != `null || c.getNumArgs > 0
    let hasTypeAsc := (stx.getArg 4).getNumArgs > 0
    if hasSources || hasEllipsis || hasTypeAsc then
      acc.push <| Json.mkObj [("key", Json.str "config"), ("val", Json.str "<non_literal>")]
    else
      collectStructInstFields (stx.getArg 2) acc

private def collectConfigStructArg (valStx : Syntax) (acc : Array Json) : Array Json :=
  if valStx.getKind.toString == "Lean.Parser.Term.structInst" then
    collectStructInstFlags valStx acc
  else
    acc.push <| Json.mkObj [("key", Json.str "config"), ("val", Json.str "<non_literal>")]

private def isDischargerTermKind (k : String) : Bool :=
  k == "Lean.Parser.Tactic.tacticSeq"
    || k == "Lean.Parser.Term.byTactic"
    || k == "Lean.Parser.Term.fun"
    || k == "Lean.Parser.Term.structInst"

private def isHammerOrDuperConfigOption (k : String) : Bool :=
  k.startsWith "HammerCore.«configOption" || k.startsWith "Duper.«configOption"

private def isAesopConfigClause (k : String) : Bool :=
  k == "Aesop.Frontend.Parser.«tactic_clause(Config:=_)»"
    || k == "Aesop.Frontend.Parser.«tactic_clause(Simp_config:=_)»"

private partial def collectConfigFlags
    (tacKinds : PersistentHashMap SyntaxNodeKind Unit)
    (convKinds : PersistentHashMap SyntaxNodeKind Unit)
    (root : Bool)
    (stx : Syntax)
    (acc : Array Json) : Array Json :=
  let kn := stx.getKind
  let k := kn.toString
  if !root && (tacKinds.contains kn || convKinds.contains kn) then
    acc
  else if k == "Lean.Parser.Term.app" then
    acc
  else if k == "Lean.Parser.Tactic.posConfigItem" then
    let fname := if stx.getNumArgs >= 2 then firstAtomOrIdent (stx.getArg 1) else firstAtomOrIdent stx
    acc.push <| Json.mkObj [("key", Json.str fname), ("val", Json.str "+")]
  else if k == "Lean.Parser.Tactic.negConfigItem" then
    let fname := if stx.getNumArgs >= 2 then firstAtomOrIdent (stx.getArg 1) else firstAtomOrIdent stx
    acc.push <| Json.mkObj [("key", Json.str fname), ("val", Json.str "-")]
  else if k == "Lean.Parser.Tactic.valConfigItem" then
    let keyName := if stx.getNumArgs >= 2 then firstAtomOrIdent (stx.getArg 1) else ""
    let valStx := if stx.getNumArgs >= 4 then stx.getArg 3 else Syntax.missing
    if keyName == "config" then
      collectConfigStructArg valStx acc
    else
      acc.push <| Json.mkObj [
        ("key", Json.str keyName),
        ("val", Json.str (rawConfigValue valStx))
      ]
  else if k == "Lean.Parser.Tactic.config" || isAesopConfigClause k then
    let valStx := if stx.getNumArgs >= 4 then stx.getArg 3 else Syntax.missing
    collectConfigStructArg valStx acc
  else if k == "Lean.Parser.Tactic.Grind.setConfig" then
    acc.push <| Json.mkObj [("key", Json.str "config"), ("val", Json.str "<non_literal>")]
  else if isHammerOrDuperConfigOption k then
    let keyName := firstAtomOrIdent stx
    let valStx := if stx.getNumArgs >= 3 then stx.getArg 2 else Syntax.missing
    acc.push <| Json.mkObj [
      ("key", Json.str keyName),
      ("val", Json.str (rawConfigValue valStx))
    ]
  else if k == "Lean.Parser.Tactic.discharger" || k == "Lean.Parser.Tactic.optDischarger" then
    if stx.getNumArgs > 0 then
      acc.push <| Json.mkObj [("key", Json.str "discharger"), ("val", Json.str "<non_literal>")]
    else acc
  else if k == "Lean.Parser.Term.namedArgument" then
    let keyName := if stx.getNumArgs >= 2 then firstAtomOrIdent (stx.getArg 1) else ""
    let valStx := if stx.getNumArgs >= 4 then stx.getArg 3 else Syntax.missing
    acc.push <| Json.mkObj [
      ("key", Json.str keyName),
      ("val", Json.str (rawConfigValue valStx))
    ]
  else
    let args := stx.getArgs
    let hasUsingDisch := Id.run do
      for i in [:args.size] do
        match args[i]! with
        | .atom _ v =>
          if v.trimAscii.toString == "using" && i + 1 < args.size then
            let nxt := args[i + 1]!
            if isDischargerTermKind nxt.getKind.toString
                || tacKinds.contains nxt.getKind
                || convKinds.contains nxt.getKind then
              return true
        | _ => pure ()
      return false
    let acc :=
      if hasUsingDisch then
        acc.push <| Json.mkObj [
          ("key", Json.str "using_discharger"),
          ("val", Json.str "<non_literal>")
        ]
      else acc
    args.foldl (fun a c => collectConfigFlags tacKinds convKinds false c a) acc

partial def subtreeHasOpenInConfig (stx : Syntax) : Bool :=
  let k := stx.getKind.toString
  if (k == "Lean.Parser.Tactic.open" || k == "Lean.Parser.Term.open") && subtreeHasConfig stx then
    true
  else
    stx.getArgs.any subtreeHasOpenInConfig

def isOpenCommandKind (k : String) : Bool :=
  k == "Lean.Parser.Command.open"
    || k == "Lean.Parser.Command.openOnly"
    || k == "Lean.Parser.Command.openHiding"
    || k == "Lean.Parser.Command.openRenaming"

private partial def subtreeHasDo
    (doElemKinds : PersistentHashMap SyntaxNodeKind Unit)
    (stx : Syntax) : Bool :=
  let kn := stx.getKind
  let ks := kn.toString
  if doElemKinds.contains kn
      || ks == "Lean.Parser.Term.do"
      || ks == "Lean.Parser.Term.doSeq"
      || ks == "Lean.Parser.Term.doSeqIndent"
      || ks == "Lean.Parser.Term.doSeqBracketed"
      || ks == "Lean.Parser.Term.doSeqItem" then
    true
  else
    stx.getArgs.any (subtreeHasDo doElemKinds)

private def needsTacticText (ik : String) (lead : String) : Bool :=
  ik == "Lean.Parser.Tactic.unknown"
    || ik == "Aesop.Frontend.Parser.aesopTactic"
    || ik == "Lean.Parser.Tactic.decide"
    || ik == "Smt.Tactic.smt"
    || ik == "Hammer.hammer"
    || ik == "Duper.duper"
    || lead == "smt" || lead == "hammer" || lead == "duper" || lead == "decide"

partial def collectTactics
    (tacKinds : PersistentHashMap SyntaxNodeKind Unit)
    (convKinds : PersistentHashMap SyntaxNodeKind Unit)
    (doElemKinds : PersistentHashMap SyntaxNodeKind Unit)
    (input : String)
    (stx : Syntax)
    (acc : Array Json) : Array Json :=
  let kn := stx.getKind
  let ik := kn.toString
  let acc :=
    if tacKinds.contains kn || convKinds.contains kn || kn == `Lean.Parser.Tactic.unknown then
      let lead := firstAtomOrIdent stx
      let sub := collectAllKinds stx #[]
      let ttext := if needsTacticText ik lead then sliceSpan input stx else ""
      let cfgFlags := collectConfigFlags tacKinds convKinds true stx #[]
      acc.push <| Json.mkObj [
        ("kind", Json.str ik),
        ("name", Json.str lead),
        ("subkinds", Json.arr (sub.map Json.str)),
        ("text", Json.str ttext),
        ("has_do", Json.bool (subtreeHasDo doElemKinds stx)),
        ("config_flags", Json.arr cfgFlags)
      ]
    else acc
  stx.getArgs.foldl (fun a c => collectTactics tacKinds convKinds doElemKinds input c a) acc

def collectModifiers (stx : Syntax) : Array String :=
  let k := stx.getKind.toString
  if (k == "Lean.Parser.Command.declaration" || k == "lemma") && stx.getNumArgs >= 1 then
    (stx.getArg 0).getArgs.foldl (fun acc m =>
      let mk := m.getKind.toString
      if mk == "null" then
        m.getArgs.foldl (fun a c =>
          let ck := c.getKind.toString
          if ck == "null" then a else a.push ck) acc
      else acc.push mk) #[]
  else #[]

def declKindOf (stx : Syntax) : String :=
  let k := stx.getKind.toString
  if k == "Lean.Parser.Command.declaration" && stx.getNumArgs >= 2 then
    (stx.getArg 1).getKind.toString
  else if k == "lemma" then "lemma"
  else ""

def lineOf (fm : FileMap) (stx : Syntax) : Nat :=
  match stx.getPos? with
  | some p => (fm.toPosition p).line
  | none => 1

def dedup (xs : Array String) : Array String :=
  xs.foldl (fun acc s => if acc.contains s then acc else acc.push s) #[]

def extractImports (header : TSyntax `Lean.Parser.Module.header) : Array String :=
  header.raw.getArgs.foldl (fun acc arg =>
    arg.getArgs.foldl (fun a imp =>
      if imp.getKind.toString == "Lean.Parser.Module.import" then
        let idents := collectIdents imp #[]
        match idents.back? with
        | some modName => a.push modName
        | none => a
      else a
    ) acc
  ) #[]

/-- Report actual registered term nodes before names are rendered with escaping. -/
partial def collectTermKinds (kinds : PersistentHashMap SyntaxNodeKind Unit)
    (registered : SyntaxNodeKindSet)
    (stx : Syntax) (acc : Array String) : Array String :=
  let k := stx.getKind
  let unknown := match stx with
    | .node _ _ _ => !registered.contains k && !isTrivialKind k.toString && k != `fieldIdx
    | _ => false
  let acc := if kinds.contains k || unknown
    then acc.push k.toString else acc
  stx.getArgs.foldl (fun a c => collectTermKinds kinds registered c a) acc

/-- A source-position-free tree for the explicit parser diagnostic entrypoint. -/
partial def syntaxTreeJson (stx : Syntax) : Json :=
  let (kind, value, children) := match stx with
    | .missing => ("missing", "", #[])
    | .atom _ value => ("atom", value, #[])
    | .ident _ _ name _ => ("ident", name.toString, #[])
    | .node _ kind children => ("node", kind.toString, children.map syntaxTreeJson)
  Json.mkObj [
    ("kind", toJson kind), ("value", toJson value), ("children", Json.arr children)
  ]

end ErdosVerifier.SyntaxAst
