import problems.erdos_112.CoverStatement

open Ramsey112

def unit (n : Nat) (w : String) : Option Int := do
  let x ← w.toInt?
  if toString x = w ∧ 1 < x.natAbs ∧ x.natAbs ≤ n then some x else none

def leaf (n : Nat) (l : String) : Option (List Int) := do
  if l = "root" then return []
  let p ← (l.splitOn " ").mapM (unit n)
  if (p.map Int.natAbs).Nodup then some p else none

def read (lines : List String) : Except String (Nat × List (List Int)) :=
  match lines with
  | [] => .error "empty"
  | h :: ls =>
    match h.splitOn " " with
    | ["variables", k] =>
      match k.toNat? with
      | none => .error "head"
      | some n =>
        match ls.mapM (leaf n) with
        | none => .error "leaf"
        | some leaves => .ok (n, leaves)
    | _ => .error "head"

def write (p : List Int) : String :=
  if p.isEmpty then "root" else " ".intercalate (p.map toString)

def main (args : List String) : IO UInt32 := do
  if !args.isEmpty then
    IO.println "REFUSED takes the standard input"
    return 2
  let text ← (← IO.getStdin).readToEnd
  match read ((text.splitOn "\n").dropLast) with
  | .error e =>
    IO.println s!"REFUSED {e}"
    return 2
  | .ok (n, leaves) =>
    let good := covers 400 leaves
    IO.println s!"{leaves.length} {if good then "covered" else "NOT COVERED"}"
    IO.println s!"variables {n}"
    for p in leaves do IO.println (write p)
    return if good then 0 else 1
