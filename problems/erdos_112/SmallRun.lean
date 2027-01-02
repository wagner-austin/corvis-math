import problems.erdos_112.SmallCheck

open Ramsey112 Glue

def number (s : String) : IO Nat := match s.toNat? with
  | some x => pure x
  | none => throw (IO.userError s!"not a number: {s}")

def digit (c : Char) : IO Nat :=
  if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
  else throw (IO.userError s!"not a digit: {c}")

def readGraph (s : String) : IO (List Nat) := do
  let d ← s.toList.mapM digit
  if d.length % 6 ≠ 0 then throw (IO.userError "six digits a row") else
  let a := d.toArray
  pure ((List.range (a.size / 6)).map fun r =>
    (List.range 6).foldl (fun v k => 16 * v + a.getD (6 * r + k) 0) 0)

def lines (f : String) : IO (List String) := do
  pure (((← IO.FS.readFile f).splitOn "\n").filter (· ≠ ""))

def graphs (f : String) : IO (List (List Nat)) := do (← lines f).mapM readGraph

def single (f : String) : IO (List Nat) := do
  let [g] ← graphs f | throw (IO.userError s!"one graph: {f}")
  pure g

def readExcluded (f : String) : IO (List Excluded) := do
  let mut done : List Excluded := []
  for l in ← lines f do
    match l.splitOn " " with
    | ["job", g, i, j] => done := ⟨← readGraph g, ← number i, ← number j, []⟩ :: done
    | [g, s, p] => match done with
      | [] => throw (IO.userError "no job")
      | e :: r =>
        let t : Twin := ⟨← readGraph g, ← number s, ← (p.splitOn ",").mapM number⟩
        done := { e with twins := t :: e.twins } :: r
    | _ => throw (IO.userError l)
  pure (done.map fun e => { e with twins := e.twins.reverse }).reverse

def readData (d : String) : IO Data := do
  pure ⟨← graphs s!"{d}/list6", ← graphs s!"{d}/list7", ← graphs s!"{d}/list8", ← graphs s!"{d}/list12",
    ← graphs s!"{d}/list13", ← graphs s!"{d}/list14", ← single s!"{d}/core22", ← single s!"{d}/core57",
    ← readExcluded s!"{d}/excluded"⟩

def write (J : Job) (f : String) : IO Unit := do
  let out ← IO.FS.Handle.mk f .write
  let d := Glue.draft J
  let c := d.clauses.reverse
  out.putStr s!"p cnf {d.last} {c.length}\n"
  for r in c do
    out.putStr (r.foldr (fun x s => toString x ++ " " ++ s) "0\n")
  out.flush

def main (args : List String) : IO UInt32 := do
  match args with
  | [d, "check"] => do
    let D ← readData d
    if D.check then
      IO.println s!"s DATA HOLD {D.jobs.length} jobs"
      pure 0
    else
      IO.println "refused"
      pure 1
  | [d, "sizes"] => do
    let D ← readData d
    for (F, k) in D.families.zipIdx do IO.println s!"{k} {F.length}"
    pure 0
  | [d, "write", o, a, b] => do
    let D ← readData d
    let a ← number a
    let b ← number b
    for (J, k) in ((D.jobs.drop a).take (b - a)).zipIdx a do write J s!"{o}/{k}.cnf"
    pure 0
  | _ => throw (IO.userError "DATA check | DATA sizes | DATA write OUT FROM TO")
