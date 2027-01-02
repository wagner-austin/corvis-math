import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Finset SimpleGraph

namespace CyclicNeighborhoods

def boundary {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => v ∉ S ∧ ∃ u ∈ S, G.Adj u v

def FourConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ D : Finset (Fin n), D.card ≤ 3 → (G.induce {v | v ∉ D}).Connected

def TwoCyclic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ 2 →
    (∀ v, v ∉ S → v ∈ boundary G S) ∨
    ¬ (G.induce (↑(boundary G S) : Set (Fin n))).IsAcyclic

variable {n : ℕ}

structure Hyp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop where
  big : 9 ≤ n
  conn : FourConnected G
  cyc : TwoCyclic G

def lows (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) :=
  (G.neighborFinset x).filter fun y => G.degree y = 4
def large (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) :=
  (G.neighborFinset x).filter fun y => 6 ≤ G.degree y
def fives (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) :=
  (G.neighborFinset x).filter fun y => G.degree y = 5

def Pays (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : Prop :=
  7 ≤ G.degree v ∨ (6 ≤ G.degree v ∧ (lows G v).card ≤ 4)

def Pure (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) : Prop :=
  ∃ y, G.Adj x y ∧ G.degree y = 4 ∧ ∀ u, G.Adj x u → u ≠ y → G.degree u = 5

def Port (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p x : Fin n) : Prop :=
  Pure G x ∧ ∃ y, G.Adj x y ∧ G.degree y = 4 ∧ Pure G y ∧ ¬ G.Adj p y ∧
    ∀ u, G.Adj x u → u ≠ y → u ≠ p → G.Adj y u

def Special (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) : Prop :=
  ∃ p, G.Adj x p ∧ G.degree p = 5 ∧ Port G p x

def Exceptional {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Fin n) : Prop :=
  G.degree t = 6 ∧ (lows G t).card = 5

def Octa {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : Prop :=
  S.card = 6 ∧ (S.filter fun i => G.degree i = 4).card = 2 ∧
  ∀ i ∈ S, (G.neighborFinset i ∩ S).card = 4 ∧ G.degree i ≤ 5

def Marked {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) : Prop :=
  Pure G x ∧ ¬ Special G x ∧
  2 ≤ ((fives G x).filter fun i => 3 ≤ (lows G i).card).card

end CyclicNeighborhoods
