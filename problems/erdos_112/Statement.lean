import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace Ramsey112

structure Oriented (n : Nat) where
  arc : Fin n → Fin n → Bool
  asymmetric : ∀ x y, arc x y = true → arc y x = false

section General

variable {n : Nat} (G : Oriented n)

def Independent (s : List (Fin n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.arc x y = false

def NoTransitive : Prop :=
  ∀ x y z, G.arc x y = true → G.arc y z = true → G.arc x z = false

def NoSix : Prop :=
  ∀ s : List (Fin n), s.Nodup → Independent G s → s.length ≤ 5

def Candidate : Prop := NoTransitive G ∧ NoSix G

def outSide (v : Fin n) := (List.finRange n).filter (G.arc v)
def inSide (v : Fin n) := (List.finRange n).filter (fun x => G.arc x v)
def degree (v : Fin n) := (outSide G v).length + (inSide G v).length

def adj (x y : Fin n) : Bool := G.arc x y || G.arc y x

def rename (name : Equiv.Perm (Fin n)) : Oriented n where
  arc x y := G.arc (name x) (name y)
  asymmetric x y := G.asymmetric (name x) (name y)

end General

abbrev Matrix55 := Fin 5 → Fin 5 → Bool

inductive Side | A | B
  deriving DecidableEq

inductive Sign | backward | forward
  deriving DecidableEq, Fintype

def member : Side → Fin 5 → Fin 30
  | .A, i => ⟨i.val, by omega⟩
  | .B, i => ⟨5 + i.val, by omega⟩

def root : Fin 30 := 29

def outer : Finset (Fin 30) := Finset.univ.filter fun x => 10 ≤ x.val ∧ x.val < 29

structure Rooted (M : Matrix55) (G : Oriented 30) : Prop where
  leaving : ∀ x, G.arc root x = decide (x.val < 5)
  entering : ∀ x, G.arc x root = decide (5 ≤ x.val ∧ x.val < 10)
  cross : ∀ i j, G.arc (member .A i) (member .B j) = M i j

def triangles (M : Matrix55) : Nat :=
  (Finset.univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 = true).card

def meets (M : Matrix55) : Side → Fin 5 → Fin 5 → Bool
  | .A, i, j => M i j
  | .B, i, j => M j i

def opposite : Side → Side
  | .A => .B
  | .B => .A

def crossDegree (M : Matrix55) (s : Side) (i : Fin 5) : Nat :=
  (Finset.univ.filter fun j => meets M s i j = true).card

def capacity (M : Matrix55) (s : Side) : Sign → Fin 5 → Nat
  | .backward, _ => 4
  | .forward, i => 5 - crossDegree M s i

section Named

variable (G : Oriented 30)

def contact : Side → Sign → Fin 5 → Fin 30 → Bool
  | .A, .forward, i, x => G.arc (member .A i) x
  | .A, .backward, i, x => G.arc x (member .A i)
  | .B, .forward, i, x => G.arc x (member .B i)
  | .B, .backward, i, x => G.arc (member .B i) x

def contacts (s : Side) (x : Fin 30) : Nat :=
  (Finset.univ.filter fun i => adj G x (member s i) = true).card

def IsPrivate (s : Side) (x : Fin 30) : Prop := contacts G s x = 1

def Role (s : Side) (d : Sign) (i : Fin 5) (x : Fin 30) : Prop :=
  x ∈ outer ∧ IsPrivate G s x ∧ contact G s d i x = true

open Classical in
noncomputable def filled (s : Side) (d : Sign) (i : Fin 5) : Nat :=
  (Finset.univ.filter fun x => Role G s d i x).card

def reached (s : Side) (d : Sign) (i : Fin 5) : Nat :=
  (outer.filter fun x => contact G s d i x = true).card

def shared (s : Side) (d : Sign) (i j : Fin 5) : Nat :=
  (outer.filter fun x =>
    contact G s d i x = true ∧ adj G x (member s j) = true ∧ contacts G s x ≤ 2).card

def slot : Sign → Fin 5 → Fin 30
  | .backward, i => ⟨10 + i.val, by omega⟩
  | .forward, i => ⟨15 + i.val, by omega⟩

def bit (x : Fin 30) (k : Fin 39) : Bool :=
  if _ : k.val < 5 then adj G x ⟨k.val, by omega⟩
  else if _ : k.val < 10 then G.arc x ⟨k.val - 5, by omega⟩
  else if _ : k.val < 15 then adj G x ⟨k.val - 5, by omega⟩
  else if _ : k.val < 20 then G.arc x ⟨k.val - 10, by omega⟩
  else adj G x ⟨k.val - 10, by omega⟩

def Compared (x y : Fin 30) (k : Fin 39) : Prop :=
  k.val < 20 ∨ (k.val - 10 ≠ x.val ∧ k.val - 10 ≠ y.val)

def NotBelow (x y : Fin 30) : Prop :=
  ∀ k, Compared x y k →
    (∀ m, m < k → Compared x y m → bit G x m = bit G y m) →
    bit G y k = true → bit G x k = true

structure Labelled (M : Matrix55) : Prop where
  touched : ∀ s, ∀ x ∈ outer, 1 ≤ contacts G s x
  oneRole : ∀ s d i, filled G s d i ≤ 1
  blocked : ∀ s i j, meets M s i j = true → crossDegree M (opposite s) j = 1 →
    filled G s .forward i = 0
  notAbove : ∀ s d i, reached G s d i ≤ capacity M s d i
  notFarBelow : ∀ s d i, capacity M s d i ≤ reached G s d i + 2
  pair : ∀ s d i j, i ≠ j → shared G s d i j + filled G s d i ≤ 2
  slack : ∀ s,
    (∑ i, ∑ d, (capacity M s d i - reached G s d i)) +
    (∑ i, ∑ d, (1 - filled G s d i)) +
    (∑ x ∈ outer, (contacts G s x - 2)) + triangles M = 17
  ownSlot : ∀ d i x, Role G .A d i x → x = slot d i
  slotRole : ∀ d i, IsPrivate G .A (slot d i) → Role G .A d i (slot d i)
  tail : ∀ x : Fin 30, 20 ≤ x.val → x.val < 29 → 2 ≤ contacts G .A x
  order : ∀ x ∈ outer, ∀ y ∈ outer, x < y →
    ¬ IsPrivate G .A x → ¬ IsPrivate G .A y → NotBelow G x y

end Named

def NamingStatement : Prop :=
  ∀ (M : Matrix55) (G : Oriented 30), Candidate G → (∀ v, 8 ≤ degree G v) → Rooted M G →
    ∃ name : Equiv.Perm (Fin 30),
      (∀ x, x ∉ outer → name x = x) ∧ Rooted M (rename G name) ∧ Labelled (rename G name) M

end Ramsey112
