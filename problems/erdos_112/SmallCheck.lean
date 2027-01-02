import problems.erdos_112.GlueStatement
import problems.erdos_112.WholeStatement

namespace Ramsey112

namespace Glue

structure Twin where
  graph : List Nat
  source : Nat
  name : List Nat

structure Excluded where
  rest : List Nat
  i : Nat
  j : Nat
  twins : List Twin

structure Data where
  six : List (List Nat)
  seven : List (List Nat)
  eight : List (List Nat)
  twelve : List (List Nat)
  thirteen : List (List Nat)
  fourteen : List (List Nat)
  core22 : List Nat
  core57 : List Nat
  excluded : List Excluded

def one : List (List Nat) := [[0]]
def two : List (List Nat) := [[2, 0]]
def three : List (List Nat) := [[2, 4, 1]]

def Data.target (D : Data) (n : Nat) : List (List Nat) :=
  if n = 6 then D.six else if n = 7 then D.seven else if n = 8 then D.eight else if n = 12 then D.twelve
  else if n = 13 then D.thirteen else if n = 14 then D.fourteen else if n = 19 then [D.core57]
  else if n = 22 then [D.core22] else []

def isCopy (n : Nat) (w g p : List Nat) : Bool :=
  decide (g.length = n ∧ p.length = n ∧ p.Nodup) && p.all (fun x => decide (x < n)) &&
    (List.range n).all fun x => (List.range n).all fun y =>
      decide (x = y) || look w x y == look g (p.getD x 0) (p.getD y 0)

def Data.check (D : Data) : Bool :=
  D.excluded.all fun e => e.twins.all fun t =>
    let n := e.rest.length + 1 + e.i + e.j
    match (D.target n)[t.source]? with
    | none => false
    | some g => isCopy n t.graph g t.name

def Data.twins (D : Data) (rest : List Nat) (i j : Nat) : List (List Nat) :=
  match D.excluded.find? fun e => e.rest == rest && e.i == i && e.j == j with
  | none => []
  | some e => e.twins.map Twin.graph

def nothing (_ : List Nat) (_ _ : Nat) : List (List Nat) := []

def family (rests : List (List Nat)) (d low k least most : Nat) (cap : Option Nat)
    (without : List Nat → Nat → Nat → List (List Nat)) : List Job :=
  rests.flatMap fun g => ((List.range (d + 1)).filter fun i => i ≤ k ∧ d - i ≤ k).map fun i =>
    ⟨g, i, d - i, low, k, least, most, cap, without g i (d - i)⟩

def Data.families (D : Data) : List (List Job) :=
  [ family three 2 2 2 0 36 none D.twins, family two 3 3 2 0 36 none D.twins,
    family one 4 4 2 0 36 none D.twins,
    family three 3 3 2 0 49 none D.twins, family two 4 4 2 0 49 none D.twins,
    family three 4 4 2 0 64 none D.twins,
    family D.eight 3 3 3 0 27 none D.twins, family D.seven 4 4 3 0 27 none D.twins,
    family D.eight 4 4 3 0 169 none D.twins, family D.seven 5 5 3 0 169 none D.twins,
    family D.six 6 6 3 0 169 none D.twins,
    family D.eight 5 5 3 0 196 none D.twins, family D.seven 6 6 3 0 196 none D.twins,
    family D.eight 1 1 3 0 13 none nothing, family D.seven 2 2 3 0 13 none nothing,
    family D.eight 2 2 3 0 18 none nothing, family D.seven 3 3 3 0 18 none nothing,
    family D.eight 3 3 3 0 25 none nothing, family D.seven 4 4 3 0 25 none nothing,
    family D.eight 4 4 3 0 32 none nothing, family D.eight 5 5 3 0 41 none nothing,
    family D.fourteen 8 8 4 0 529 none nothing,
    family D.fourteen 7 7 4 0 484 none D.twins, family D.thirteen 8 8 4 0 484 none D.twins,
    family D.fourteen 6 6 4 0 76 none nothing, family D.thirteen 7 7 4 0 76 none nothing,
    family D.fourteen 5 5 4 0 67 none nothing, family D.thirteen 6 6 4 0 67 none nothing,
    family D.fourteen 4 4 4 0 58 none nothing, family D.thirteen 5 5 4 0 58 none nothing,
    family D.fourteen 4 4 4 0 60 (some 32) nothing, family D.thirteen 5 5 4 0 60 (some 32) nothing,
    family D.twelve 6 6 4 57 57 none D.twins, family D.twelve 6 6 4 58 58 (some 38) nothing,
    family D.twelve 6 6 4 59 59 (some 31) nothing, family D.twelve 6 6 4 60 60 (some 28) nothing,
    family [D.core22] 7 0 5 0 900 none nothing, family [D.core57] 10 0 5 0 900 none nothing ]

def Data.jobs (D : Data) : List Job := D.families.flatten

def SmallStatement : Prop :=
  ∀ D : Data, D.check = true → (∀ J ∈ D.jobs, ¬ Open J) → SmallGraphs

end Glue

end Ramsey112
