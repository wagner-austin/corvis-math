import Std

namespace Printing

abbrev Rows := List (List Int)

def header (vars count : Nat) : String := s!"p cnf {vars} {count}"

def row (c : List Int) : String :=
  c.foldr (fun x s => toString x ++ " " ++ s) "0"

def body (cs : Rows) : String := String.join (cs.map fun c => row c ++ "\n")

def text (vars : Nat) (cs : Rows) : String := header vars cs.length ++ "\n" ++ body cs

def decimal (s : List Char) : Option Nat :=
  if s ≠ [] ∧ s.all Char.isDigit then some (Nat.ofDigitChars 10 s 0) else none

def signed (s : List Char) : Option Int :=
  if s.head? = some '-' then (decimal s.tail).map fun n => -(n : Int)
  else (decimal s).map Int.ofNat

def readHeader (s : List Char) : Option (Nat × Nat) := do
  let [['p'], ['c', 'n', 'f'], v, k] := s.splitOn ' ' | none
  return (← decimal v, ← decimal k)

def readRow (s : List Char) : Option (List Int) := do
  let words := s.splitOn ' '
  guard (words.getLast? = some ['0'])
  words.dropLast.mapM signed

def fields (s : String) : Option (Nat × Nat × Rows) := do
  let h :: lines := s.toList.splitOn '\n' | none
  let (v, k) ← readHeader h
  guard (lines.getLast? = some [])
  let cs ← lines.dropLast.mapM readRow
  guard (cs.length = k)
  return (v, k, cs)

def legal (vars : Nat) (cs : Rows) : Bool :=
  cs.all fun c => c.all fun x => x != 0 && x.natAbs <= vars

def dimacs (s : String) : Option (Nat × Nat × Rows) := do
  let (v, k, cs) ← fields s
  guard (legal v cs)
  return (v, k, cs)

end Printing
