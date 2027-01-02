import problems.erdos_112.Statement

namespace Ramsey112

def near : Finset (Fin 30) := Finset.univ.filter fun x => x.val < 10

section Explicit

variable (G : Oriented 30)

def leaves (x : Fin 30) : Nat :=
  (Finset.univ.filter fun y => y ≠ root ∧ G.arc x y = true).card

def enters (x : Fin 30) : Nat :=
  (Finset.univ.filter fun y => y ≠ root ∧ G.arc y x = true).card

def inside (x : Fin 30) : Nat :=
  (outer.filter fun y => adj G x y = true).card

def Apart (s : Finset (Fin 30)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj G x y = false

structure Removed : Prop where
  transitive : ∀ x y z, x ≠ root → y ≠ root → z ≠ root →
    G.arc x y = true → G.arc y z = true → G.arc x z = false
  successor : ∀ i, (3 ≤ leaves G (member .A i) ∧ leaves G (member .A i) ≤ 5) ∧
    (2 ≤ enters G (member .A i) ∧ enters G (member .A i) ≤ 4) ∧
    (7 ≤ leaves G (member .A i) + enters G (member .A i) ∧
      leaves G (member .A i) + enters G (member .A i) ≤ 9)
  predecessor : ∀ i, (2 ≤ leaves G (member .B i) ∧ leaves G (member .B i) ≤ 4) ∧
    (3 ≤ enters G (member .B i) ∧ enters G (member .B i) ≤ 5) ∧
    (7 ≤ leaves G (member .B i) + enters G (member .B i) ∧
      leaves G (member .B i) + enters G (member .B i) ≤ 9)
  outside : ∀ x ∈ outer, (3 ≤ leaves G x ∧ leaves G x ≤ 5) ∧
    (3 ≤ enters G x ∧ enters G x ≤ 5) ∧
    (8 ≤ leaves G x + enters G x ∧ leaves G x + enters G x ≤ 10)
  insideDegree : ∀ x ∈ outer, 4 ≤ inside G x ∧ inside G x ≤ 8
  noFive : ∀ t ⊆ outer, t.card = 5 → ¬ Apart G t
  noSixSplit : ∀ s ⊆ near, ∀ t ⊆ outer, 2 ≤ s.card → s.card + t.card = 6 →
    Apart G s → Apart G t → ∃ x ∈ s, ∃ y ∈ t, adj G x y = true

end Explicit

def FourInFifteen : Prop :=
  ∀ H : Oriented 15, NoTransitive H → ∃ s : List (Fin 15), s.Nodup ∧ Independent H s ∧ s.length = 4

def RootStatement : Prop :=
  FourInFifteen → ∀ G : Oriented 30, Candidate G → (∀ v, 8 ≤ degree G v) →
    ∀ v, degree G v = 10 →
      ∃ (name : Equiv.Perm (Fin 30)) (M : Matrix55), name root = v ∧
        Rooted M (rename G name) ∧ Labelled (rename G name) M ∧ Removed (rename G name)

end Ramsey112
