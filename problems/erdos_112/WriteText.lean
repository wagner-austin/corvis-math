import problems.erdos_112.Dimacs
import problems.erdos_112.CoverStatement

open Ramsey112

namespace Printing

def source (kept : Bool) (m : Nat) : Draft :=
  if kept then draftKept (decode m) else draft (decode m)

def rows (d : Draft) (p : List Int) : Rows := leafFormula d.clauses.reverse p

def output (d : Draft) (p : List Int) : String := text d.last (rows d p)

def original (d : Draft) : List String :=
  let f := d.clauses.reverse
  s!"p cnf {d.last} {f.length}\n" ::
    f.map (fun c => c.foldr (fun x s => toString x ++ " " ++ s) "0\n")

def request (args : List String) : Option (Bool × Nat × List Int) := do
  let kind :: mask :: units := args | none
  let kept ← match kind with
    | "plain" => some false
    | "kept" => some true
    | _ => none
  return (kept, ← mask.toNat?, ← units.mapM String.toInt?)

def prepare (args : List String) : Option String := do
  let (kept, m, p) ← request args
  let d := source kept m
  guard (legal d.last (rows d p))
  return output d p

def write (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStr s
  out.flush

end Printing

def main (args : List String) : IO Unit :=
  match Printing.prepare args with
  | some s => Printing.write s
  | none => throw (IO.userError "expected plain|kept MASK [nonzero in-range literals ...]")
