import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Finset SimpleGraph

namespace NineQuarters

def boundary {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => v ∉ S ∧ ∃ u ∈ S, G.Adj u v

def ThreeConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ D : Finset (Fin n), D.card ≤ 2 → (G.induce {v | v ∉ D}).Connected

def TwoCyclic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ 2 →
    (∀ v, v ∉ S → v ∈ boundary G S) ∨
    ¬ (G.induce (↑(boundary G S) : Set (Fin n))).IsAcyclic

end NineQuarters
