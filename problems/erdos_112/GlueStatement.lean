import problems.erdos_112.SparseStatement
import problems.erdos_112.Foremost

namespace Ramsey112

structure Job where
  rest : List Nat
  i : Nat
  j : Nat
  low : Nat
  k : Nat
  least : Nat
  most : Nat
  cap : Option Nat
  without : List (List Nat)

namespace Glue

def look (g : List Nat) (x y : Nat) : Bool := (g.getD x 0).testBit y

def size (J : Job) : Nat := J.rest.length + 1 + J.i + J.j

def known (J : Job) (x y : Nat) : Option Bool :=
  if x = y then some false
  else if x < J.rest.length ∧ y < J.rest.length then some (look J.rest x y)
  else if x = J.rest.length then
    some (decide (J.rest.length < y ∧ y ≤ J.rest.length + J.i))
  else if y = J.rest.length then some (decide (J.rest.length + J.i < x))
  else if J.rest.length < x ∧ J.rest.length < y ∧ ¬(x ≤ J.rest.length + J.i ∧ J.rest.length + J.i < y)
    then some false
  else none

def literal : Option Bool → Emit Int
  | some true => pure 1
  | some false => pure (-1)
  | none => fresh

def square {n : Nat} (f : Fin n → Fin n → Emit Int) : Emit (Array Int) := do
  let r ← gather (List.finRange (n * n)) fun k => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  pure r.toArray

def entry {n : Nat} (t : Array Int) (x y : Fin n) : Int := t.getD (finProdFinEquiv (x, y)).val 0

def joined {n : Nat} (t : Array Int) (x y : Fin n) : Int :=
  if y < x then entry t x y else if x < y then entry t y x else -1

def inner {n : Nat} (f : Fin n → Fin n → Int) : List (Fin n) → List Int
  | [] => []
  | a :: r => r.map (f a) ++ inner f r

def pairsOf (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n ×ˢ List.finRange n).filter fun p => p.2 < p.1

def triplesOf (n : Nat) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n ×ˢ (List.finRange n ×ˢ List.finRange n)).filter fun p => p.2.1 < p.1 ∧ p.2.2 < p.2.1

def notLess (p q : List Int) : Emit Unit := do
  let _ ← along (p.zip q) 1 fun pre (a, b) => do
    clause [-pre, a, -b]
    let u ← either (-a) b
    both pre u
  pure ()

def restOf (J : Job) : List (Fin (size J)) :=
  (List.finRange (size J)).filter fun x => x.val < J.rest.length

def next (J : Job) (x y : Nat) : Bool :=
  y = x + 1 ∧ J.rest.length < x ∧ (y ≤ J.rest.length + J.i ∨ J.rest.length + J.i < x)

def exclude {n : Nat} (arc adj : Fin n → Fin n → Int) (g : List Nat) : List Int :=
  (pairsOf n).map fun p =>
    if look g p.1 p.2 && look g p.2 p.1 then 1 else if look g p.1 p.2 then -arc p.1 p.2
    else if look g p.2 p.1 then -arc p.2 p.1 else adj p.1 p.2

def emit (J : Job) : Emit Unit := do
  let A ← square (n := size J) fun x y => literal (known J x y)
  let arc : Fin (size J) → Fin (size J) → Int := entry A
  let D ← square (n := size J) fun x y =>
    if y < x then do
      clause [-arc x y, -arc y x]
      either (arc x y) (arc y x)
    else pure (-1)
  let adj : Fin (size J) → Fin (size J) → Int := joined D
  let all := List.finRange (size J)
  each all fun x => each all fun y => each all fun z => clause [-arc x y, -arc y z, -arc x z]
  each (choices (J.k + 1) all) fun t => clause (inner adj t)
  each all fun x => between (all.map (adj x)) J.low (2 * J.k : Nat)
  between ((pairsOf (size J)).map fun p => adj p.1 p.2) J.least J.most
  match J.cap with
  | none => pure ()
  | some T => do
    let tri ← gather (triplesOf (size J)) fun p => do
      let u ← both (adj p.1 p.2.1) (adj p.1 p.2.2)
      both u (adj p.2.1 p.2.2)
    between tri 0 T
  each ((pairsOf (size J)).filter fun p => next J p.2 p.1) fun p =>
    notLess ((restOf J).map (adj p.2)) ((restOf J).map (adj p.1))
  each J.without fun g => clause (exclude arc adj g)

def draft (J : Job) : Draft := (emit J ⟨1, [[1]]⟩).2

def formula (J : Job) : List (List Int) := (draft J).clauses.reverse

def Open (J : Job) : Prop := ∃ v, Satisfies v (formula J)

structure Fits (J : Job) (G : Oriented (size J)) : Prop where
  known : ∀ x y b, known J x.val y.val = some b → G.arc x y = b
  plain : NoTransitive G
  few : Few G J.k
  low : ∀ x, J.low ≤ degree G x
  least : J.least ≤ arcCount G
  most : arcCount G ≤ J.most
  cap : ∀ T, J.cap = some T → turns G ≤ 3 * T
  order : ∀ x y, next J x.val y.val = true →
    value ((restOf J).map (adj G y)) ≤ value ((restOf J).map (adj G x))
  other : ∀ g ∈ J.without, ∃ x y, x ≠ y ∧ G.arc x y ≠ look g x.val y.val

def FitsStatement : Prop := ∀ (J : Job) (G : Oriented (size J)), Fits J G → Open J

end Glue

end Ramsey112
