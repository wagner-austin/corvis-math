module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace Erdos167

variable {V : Type} [DecidableEq V]

structure Graph (V : Type) where
  edge : V → V → Prop
  symm : ∀ {x y}, edge x y → edge y x
  loopless : ∀ {x y}, edge x y → x ≠ y

abbrev Family (V : Type) := Finset (Finset (Sym2 V))

def tri (x y z : V) : Finset (Sym2 V) := {s(x,y), s(y,z), s(z,x)}

namespace Graph

variable (G : Graph V)

def triangle (x y z : V) := G.edge x y ∧ G.edge y z ∧ G.edge z x

def packing (P : Family V) :=
  (∀ T ∈ P, ∃ x y z, G.triangle x y z ∧ T = tri x y z) ∧
  (∀ A ∈ P, ∀ B ∈ P, ∀ e ∈ A, e ∈ B → A = B)

def maximum (P : Family V) :=
  G.packing P ∧ ∀ Q, G.packing Q → Q.card ≤ P.card

def covers (C : Finset (Sym2 V)) :=
  (∀ e ∈ C, ∃ x y, G.edge x y ∧ e = s(x,y)) ∧
  ∀ x y z, G.triangle x y z → ∃ e ∈ tri x y z, e ∈ C

def fourFree :=
  ∀ x y z w, G.triangle x y z → G.edge x w → G.edge y w → G.edge z w → False

def free (P : Family V) (x y : V) :=
  G.edge x y ∧ ∀ T ∈ P, s(x,y) ∉ T

def privateAt (P : Family V) (x y : V) :=
  ∃ w, G.free P x w ∧ G.free P y w

def doubles (P : Family V) (x y : V) :=
  ∃ z b, tri x z b ∈ P ∧ G.free P y z ∧
    (G.privateAt P x b ∨ G.privateAt P z b)

def needed (P : Family V) (x y : V) :=
  G.privateAt P x y ∨ G.doubles P x y ∨ G.doubles P y x

end Graph

def Question : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Graph V) (k : ℕ),
    (∀ P, G.packing P → P.card ≤ k) → ∃ C, G.covers C ∧ C.card ≤ 2 * k

def LocalChoice : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Graph V) (P : Family V),
    G.fourFree → G.maximum P → ∀ x a y, tri x a y ∈ P → G.privateAt P x a →
      ¬G.needed P x y ∨ ¬G.needed P a y

def CoverBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Graph V) (P : Family V),
    G.fourFree → G.maximum P →
    (∀ T ∈ P, ∃ x a y, T = tri x a y ∧ G.privateAt P x a) →
    (∀ x y z, G.triangle x y z → tri x y z ∈ P ∨
      G.free P x y ∨ G.free P y z ∨ G.free P z x) →
    ∃ C, G.covers C ∧ C.card ≤ 2 * P.card

end Erdos167
