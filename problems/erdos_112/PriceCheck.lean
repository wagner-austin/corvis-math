import problems.erdos_112.PriceStatement
import Std.Data.HashSet.Lemmas
import Mathlib.Data.Fin.Tuple.Sort

namespace Ramsey112

namespace Local

variable {p q : Nat}

def flagged (C : Local p q) (i : Fin p ⊕ Fin q) : Prop := ¬((C.high i = true) ↔ p + q = 10)

instance (C : Local p q) (i : Fin p ⊕ Fin q) : Decidable (C.flagged i) :=
  inferInstanceAs (Decidable (¬ _))

def number (C : Local p q) (c : Nat) : Nat :=
  (Finset.univ.filter fun i => C.flagged i ∧ C.contacts i = c).card

def weight (C : Local p q) (c : Nat) : Nat :=
  ∑ i, if C.flagged i ∧ C.contacts i = c then C.marked i else 0

def product (C : Local p q) : Nat := ∑ i, C.contacts i * C.marked i

def profile (C : Local p q) : List Nat :=
  [p + q, C.highs, C.crossings, C.product, C.number 0, C.number 1, C.number 2, C.number 3, C.number 4,
    C.number 5, C.weight 0, C.weight 1, C.weight 2, C.weight 3, C.weight 4, C.weight 5]

def rowsFine (C : Local p q) : Bool :=
  decide ((p + q = 10 → C.crossings ≤ 10) ∧ ∀ s : Finset (Fin p),
    s.card + (Finset.univ.filter fun j : Fin q => ∀ i ∈ s, C.cross i j = false).card ≤ 5)

def sidesFine (C : Local p q) : Prop :=
  ∀ b : Bool, (Finset.univ.filter fun i : Fin p ⊕ Fin q => i.isLeft = b).card = 5 →
    5 + C.crossings + 2 * (29 - (p + q)) +
      (Finset.univ.filter fun i => i.isLeft = !b ∧ C.contacts i = 1).card ≤
    55 + (Finset.univ.filter fun i => i.isLeft = b ∧ C.high i = true).card

def pairsFine (C : Local p q) : Prop :=
  ∀ i j, i ≠ j → i.isLeft = j.isLeft →
    C.shared i j ≤ 3 + one (C.high i = true) + one (C.high j = true)

instance (C : Local p q) : Decidable C.sidesFine := by unfold sidesFine; infer_instance
instance (C : Local p q) : Decidable C.pairsFine := by unfold pairsFine; infer_instance

def fine (C : Local p q) : Bool :=
  decide (∀ i, C.high i = true → 1 ≤ C.contacts i) && decide C.sidesFine && decide C.pairsFine

end Local

def build (p q : Nat) (rows : List Nat) (H : Nat) : Local p q where
  cross i j := (rows.getD i 0).testBit j
  high := Sum.elim (fun i => H.testBit i) fun j => H.testBit (p + j)
  eights := 0
  inner := 0

def rowsFrom (top : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, s => (List.range' s (top - s)).flatMap fun x => (rowsFrom top n x).map (x :: ·)

def rowsCheck (p q : Nat) (known : List Nat → Bool) (rows : List Nat) : Bool :=
  !(build p q rows 0).rowsFine || (List.range (2 ^ (p + q))).all fun H =>
    !(build p q rows H).fine || known (build p q rows H).profile

def shapeCheck (p q : Nat) (known : List Nat → Bool) : Bool :=
  ((rowsFrom (2 ^ q) p 0).map fun rows => Task.spawn fun _ => rowsCheck p q known rows).all Task.get

structure Row where
  h : Nat
  a : Nat
  P : List Int
  Q : List Int
  R : Int
  B : Int
  ten : Int
  nine : Int
  eight : Int

def Row.price (r : Row) : Price where
  P c := if c = 0 then 0 else r.P.getD (c - 1) 0
  Q c := if c = 0 then 0 else r.Q.getD (c - 1) 0
  R := r.R
  B := r.B

def Row.bound (r : Row) (d : Nat) : Int := if d = 10 then r.ten else if d = 9 then r.nine else r.eight

def amount (r : Price) (h : Nat) (v : List Nat) (b e : Nat) : Int :=
  let d := v.getD 0 0
  let x := v.getD 1 0
  let t := v.getD 2 0
  100000 * (2 * ((h : Int) - 3 * x) * t + 3 * (v.getD 3 0 : Nat) -
    (if d = 10 then 2 * (494 - 7 * (e : Int) + gain e) else 0)) +
  (if d = 10 then -1 else 1) *
    ((List.range 6).map fun c =>
      (v.getD (4 + c) 0 : Nat) * r.P c + (v.getD (10 + c) 0 : Nat) * r.Q c).sum +
  r.R * ((if d = 8 then 8 - (x : Int) else 0) - (if d = 10 then 0 else (b : Int))) +
  r.B * ((if d = 8 then (x : Int) else 0) - (if d = 10 then (b : Int) else 0))

def least (d : Nat) : Nat := if d = 10 then 58 else if d = 9 then 68 else 77

def valueCheck (r : Row) (v : List Nat) : Bool :=
  let d := v.getD 0 0
  let x := v.getD 1 0
  let t := v.getD 2 0
  (List.range 11).all fun b =>
    let e := (270 + r.h + 2 * b + 2 * t - (18 * d + 2 * x + r.a)) / 2
    !decide (x + (if d = 10 then 1 else 0) ≤ r.h ∧ b + (if d = 8 then 1 else 0) ≤ r.a ∧
      d + (if d = 9 then 1 else 0) ≤ x + b + (30 - r.h - r.a) ∧ x + b ≤ d ∧ least d ≤ e) ||
    decide (amount r.price r.h v b e ≤ r.bound d)

def rowCheck (r : Row) : Bool :=
  decide ((r.h : Int) * r.ten + (30 - r.h - r.a : Nat) * r.nine + r.a * r.eight < 0)

def tableCheck (table : List Row) : Bool :=
  (List.range 31).all fun h => (List.range 31).all fun a =>
    !decide (8 ≤ h ∧ h + a ≤ 30 ∧ (h + a) % 2 = 0) ||
      table.any fun r => decide (r.h = h ∧ r.a = a) && rowCheck r

def priceCheck (table : List Row) (profiles : List (List Nat)) : Bool :=
  let known := Std.HashSet.ofList profiles
  tableCheck table &&
    (table.map fun r => Task.spawn fun _ => profiles.all (valueCheck r)).all Task.get &&
    [(5, 5), (5, 4), (5, 3), (4, 4)].all fun s => shapeCheck s.1 s.2 known.contains

end Ramsey112
