import Lean

open Lean Parser

namespace ErdosVerifier.Mixfix

structure Declaration where
  kind : Name
  token : String
  body : Name
  precedence : Nat
  leftPrecedence : Nat
  rightPrecedence : Nat

def symbolRanges : Except String (Array (Nat × Nat)) := do
  let registry ← Json.parse (include_str "lean_mixfix_symbols.json")
  registry.getObjValAs? (Array (Nat × Nat)) "ranges"

private def isSymbol (ranges : Array (Nat × Nat)) (ch : Char) : Bool :=
  ranges.any fun (lo, hi) => lo ≤ ch.toNat && ch.toNat ≤ hi

def readDeclaration (env : Environment) (stx : Syntax)
    (ranges : Array (Nat × Nat)) : Except String Declaration := do
  unless stx.getKind == `Lean.Parser.Command.mixfix && stx.getNumArgs == 10 do
    throw "FORBIDDEN_MIXFIX_SHAPE"
  unless stx[0].getNumArgs == 0 && stx[1].getNumArgs == 0
      && stx[2][0].getNumArgs == 0 && stx[5].getNumArgs == 0
      && stx[6].getNumArgs == 0 do
    throw "FORBIDDEN_MIXFIX_MODIFIER"
  let association := stx[3].getKind
  unless #[`Lean.Parser.Command.infix, `Lean.Parser.Command.infixl,
      `Lean.Parser.Command.infixr].contains association do
    throw "FORBIDDEN_MIXFIX_ASSOCIATION"
  unless stx[4].getKind == `Lean.Parser.precedence
      && stx[4].getNumArgs == 2 && stx[4][1].getKind == `num do
    throw "FORBIDDEN_MIXFIX_PRECEDENCE"
  let some precedence := stx[4][1][0].getAtomVal.toNat? |
    throw "FORBIDDEN_MIXFIX_PRECEDENCE"
  let some literal := stx[7].isStrLit? | throw "FORBIDDEN_MIXFIX_TOKEN"
  let token := literal.trimAscii.toString
  unless !token.isEmpty && token.toList.all (isSymbol ranges) do
    throw "FORBIDDEN_MIXFIX_TOKEN"
  if ((parserExtension.getState env).tokens.find? token).isSome then
    throw "FORBIDDEN_MIXFIX_TAKEN_TOKEN"
  unless stx[9].isIdent do throw "FORBIDDEN_MIXFIX_BODY"
  let body := stx[9].getId
  if body.toString.contains '«' || body.toString.contains '»' then
    throw "FORBIDDEN_MIXFIX_BODY"
  let leftPrecedence := if association == `Lean.Parser.Command.infixl
    then precedence else precedence + 1
  let rightPrecedence := if association == `Lean.Parser.Command.infixr
    then precedence else precedence + 1
  let kind := Name.str `ErdosVerifier.Mixfix
    s!"{token}:{association}:{precedence}:{body}"
  return { kind, token, body, precedence, leftPrecedence, rightPrecedence }

def install (env : Environment) (decl : Declaration) : Environment :=
  if (parserExtension.getState env).kinds.contains decl.kind then env
  else
    let parser := trailingNode decl.kind decl.precedence decl.leftPrecedence
      (symbol decl.token >> termParser decl.rightPrecedence)
    let env := parserExtension.addEntry env (.token decl.token)
    let env := parserExtension.addEntry env (.kind decl.kind)
    parserExtension.addEntry env (.parser `term decl.kind false parser 1000)

end ErdosVerifier.Mixfix
