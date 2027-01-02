import problems.erdos_112.PriceCheck

open Ramsey112

def readRow (line : String) : IO Row := do
  let n ← (line.splitOn " ").mapM fun s => match s.toInt? with
    | some x => pure x
    | none => throw (IO.userError s!"not a number: {s}")
  match n with
  | [h, a, p1, p2, p3, p4, p5, q1, q2, q3, q4, q5, r, b, t, n, e] =>
    if h < 0 || a < 0 then throw (IO.userError "negative") else
    pure ⟨h.toNat, a.toNat, [p1, p2, p3, p4, p5], [q1, q2, q3, q4, q5], r, b, t, n, e⟩
  | _ => throw (IO.userError s!"17 numbers needed: {line}")

def readProfile (line : String) : IO (List Nat) :=
  (line.splitOn " ").mapM fun s => match s.toNat? with
    | some x => pure x
    | none => throw (IO.userError s!"not a number: {s}")

def lines (f : String) : IO (List String) := do
  pure (((← IO.FS.readFile f).splitOn "\n").filter (· ≠ ""))

def main (args : List String) : IO UInt32 := do
  let [t, p] := args | throw (IO.userError "TABLE PROFILES")
  let table ← (← lines t).mapM readRow
  let profiles ← (← lines p).mapM readProfile
  IO.println s!"rows {table.length} profiles {profiles.length}"
  if priceCheck table profiles then
    IO.println "s PRICES HOLD"
    pure 0
  else
    IO.println "refused"
    pure 1
