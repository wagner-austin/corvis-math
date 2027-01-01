namespace BaldouskiProblem4_15

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

inductive Reachable {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Prop where
  | refl (v : Fin n) : Reachable G v v
  | step {u v w : Fin n} : G.adj u v = true → Reachable G v w → Reachable G u w

def Connected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, Reachable G u v

def HasCliqueCover {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ∀ u v : Fin n, u ≠ v → c u = c v → G.adj u v = true

def CliqueCoverNumberEq {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  HasCliqueCover G k ∧ ∀ m : Nat, m < k → ¬ HasCliqueCover G m

def prodDeg {n : Nat} (G : SimpleGraph n) (w : Fin n → Fin n → Nat) (v : Fin n) : Nat :=
  (List.finRange n).foldl (fun acc u => if G.adj v u then acc * w v u else acc) 1

def IsProductIrregularLabeling {n : Nat} (G : SimpleGraph n) (s : Nat)
    (w : Fin n → Fin n → Nat) : Prop :=
  (∀ u v : Fin n, w u v = w v u) ∧
  (∀ u v : Fin n, G.adj u v = true → 1 ≤ w u v ∧ w u v ≤ s) ∧
  (∀ u v : Fin n, G.adj u v = false → w u v = 0) ∧
  (∀ u v : Fin n, u ≠ v → prodDeg G w u ≠ prodDeg G w v)

def HasProductIrregularityStrength {n : Nat} (G : SimpleGraph n) (s : Nat) : Prop :=
  (∃ w : Fin n → Fin n → Nat, IsProductIrregularLabeling G s w) ∧
  (∀ s' : Nat, s' < s → ¬ ∃ w : Fin n → Fin n → Nat, IsProductIrregularLabeling G s' w)

def TargetProp : Prop :=
  ∀ N : Nat, 9 ≤ N →
    ∃ G : SimpleGraph N,
      Connected G ∧
      CliqueCoverNumberEq G 4 ∧
      HasProductIrregularityStrength G 4

end BaldouskiProblem4_15
