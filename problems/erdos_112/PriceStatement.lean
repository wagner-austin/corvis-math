import problems.erdos_112.HighStatement

namespace Ramsey112

structure Local (p q : Nat) where
  cross : Fin p → Fin q → Bool
  high : Fin p ⊕ Fin q → Bool
  eights : Nat
  inner : Nat

namespace Local

variable {p q : Nat} (C : Local p q)

def touch : Fin p ⊕ Fin q → Fin p ⊕ Fin q → Bool
  | .inl i, .inr j => C.cross i j
  | .inr j, .inl i => C.cross i j
  | _, _ => false

def contacts (i : Fin p ⊕ Fin q) : Nat := (Finset.univ.filter fun j => C.touch i j = true).card

def marked (i : Fin p ⊕ Fin q) : Nat :=
  (Finset.univ.filter fun j => C.touch i j = true ∧ C.high j = true).card

def shared (i j : Fin p ⊕ Fin q) : Nat :=
  (Finset.univ.filter fun k => C.touch i k = true ∧ C.touch j k = true).card

def crossings : Nat := (Finset.univ.filter fun x : Fin p × Fin q => C.cross x.1 x.2 = true).card

def highs : Nat := (Finset.univ.filter fun i => C.high i = true).card

def one (b : Prop) [Decidable b] : Nat := if b then 1 else 0

structure Valid (h m a : Nat) : Prop where
  size : (p = 5 ∧ (q = 5 ∨ q = 4 ∨ q = 3)) ∨ (p = 4 ∧ q = 4)
  cap : p + q = 10 → C.crossings ≤ 10
  six : ∀ s : Finset (Fin p ⊕ Fin q), (∀ i ∈ s, ∀ j ∈ s, C.touch i j = false) → s.card ≤ 5
  side : ∀ b : Bool, (Finset.univ.filter fun i : Fin p ⊕ Fin q => i.isLeft = b).card = 5 →
    5 + C.crossings + 2 * (29 - (p + q)) +
      (Finset.univ.filter fun i => i.isLeft = !b ∧ C.contacts i = 1).card ≤
    55 + (Finset.univ.filter fun i => i.isLeft = b ∧ C.high i = true).card
  met : ∀ i, C.high i = true → 1 ≤ C.contacts i
  pair : ∀ i j, i ≠ j → i.isLeft = j.isLeft →
    C.shared i j ≤ 3 + one (C.high i = true) + one (C.high j = true)
  tens : C.highs + one (p + q = 10) ≤ h
  low : C.eights + one (p + q = 8) ≤ a
  nines : p + q + one (p + q = 9) ≤ C.highs + C.eights + m
  within : C.highs + C.eights ≤ p + q
  arcs : 2 * C.inner + 18 * (p + q) + 2 * C.highs + a = 270 + h + 2 * C.eights + 2 * C.crossings
  floor : (p + q = 10 → 58 ≤ C.inner) ∧ (p + q = 9 → 68 ≤ C.inner) ∧ (p + q = 8 → 77 ≤ C.inner)

end Local

def gain (e : Nat) : Int :=
  if e = 58 then 29 else if e = 59 then 15 else if e = 60 then 13 else if e = 61 then 2 else 0

structure Price where
  P : Nat → Int
  Q : Nat → Int
  R : Int
  B : Int

def worth {p q : Nat} (r : Price) (h : Nat) (C : Local p q) : Int :=
  100000 * (2 * ((h : Int) - 3 * C.highs) * C.crossings +
    3 * ∑ i, (C.contacts i : Int) * C.marked i -
    (if p + q = 10 then 2 * (494 - 7 * (C.inner : Int) + gain C.inner) else 0)) +
  (if p + q = 10 then -1 else 1) *
    (∑ i, if (C.high i = true) ↔ p + q = 10 then 0
      else r.P (C.contacts i) + C.marked i * r.Q (C.contacts i)) +
  r.R * ((if p + q = 8 then 8 - (C.highs : Int) else 0) - (if p + q = 10 then 0 else (C.eights : Int))) +
  r.B * ((if p + q = 8 then (C.highs : Int) else 0) - (if p + q = 10 then (C.eights : Int) else 0))

def Prices : Prop :=
  ∀ h m a : Nat, 8 ≤ h → h + m + a = 30 → Even m → ∃ (r : Price) (M : Nat → Int),
    h * M 10 + m * M 9 + a * M 8 < 0 ∧
    ∀ (p q : Nat) (C : Local p q), C.Valid h m a → worth r h C ≤ M (p + q)

def turns {n : Nat} (H : Oriented n) : Nat :=
  (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
    H.arc t.1 t.2.1 = true ∧ H.arc t.2.1 t.2.2 = true ∧ H.arc t.2.2 t.1 = true).card

def induced {n k : Nat} (G : Oriented n) (e : Fin k ↪ Fin n) : Oriented k where
  arc x y := G.arc (e x) (e y)
  asymmetric x y := G.asymmetric (e x) (e y)

def Table : Prop :=
  ∀ G : Oriented 30, Candidate G → ∀ v, degree G v = 10 → ∀ e : Fin 19 ↪ Fin 30,
    (∀ i, e i ≠ v ∧ adj G v (e i) = false) →
      58 ≤ arcCount (induced G e) ∧
        494 + gain (arcCount (induced G e)) ≤ 7 * arcCount (induced G e) + turns (induced G e)

def GoodStatement : Prop :=
  NoGraph 23 4 → NoSeven → Least 21 4 77 → Least 20 4 68 → Table → Prices → GoodRoot

end Ramsey112
