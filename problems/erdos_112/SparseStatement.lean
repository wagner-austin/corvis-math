import problems.erdos_112.PriceStatement

namespace Ramsey112

def beside {n : Nat} (H : Oriented n) (u : Fin n) : Nat :=
  (Finset.univ.filter fun p : Fin n × Fin n => H.arc p.1 p.2 = true ∧
    (p.1 ≠ u ∧ adj H u p.1 = false) ∧ (p.2 ≠ u ∧ adj H u p.2 = false)).card

def SparseLow : Prop :=
  ∀ H : Oriented 19, NoTransitive H → Few H 4 → (∃ u, degree H u ≤ 5) →
    59 ≤ arcCount H ∧ (arcCount H ≤ 60 → 3 * 33 ≤ turns H)

def SparseSix : Prop :=
  ∀ H : Oriented 19, NoTransitive H → Few H 4 → (∀ u, 6 ≤ degree H u) → ∀ u, degree H u = 6 →
    (beside H u ≤ 27 → arcCount H = 58 → 3 * 39 ≤ turns H) ∧
    (beside H u ≤ 27 → arcCount H = 59 → 3 * 32 ≤ turns H) ∧
    (beside H u ≤ 26 → arcCount H = 60 → 3 * 29 ≤ turns H)

def SparseCore : Prop :=
  ∀ G : Oriented 30, Candidate G → ∀ v, degree G v = 10 → ∀ e : Fin 19 ↪ Fin 30,
    (∀ i, e i ≠ v ∧ adj G v (e i) = false) → arcCount (induced G e) = 57 →
      (∀ u, degree (induced G e) u = 6) → ¬ ∃ u, beside (induced G e) u ≤ 27

def SparseStatement : Prop :=
  Least 10 3 14 → Least 11 3 19 → Least 12 3 26 → Least 13 3 33 → Least 14 3 42 →
    SparseLow → SparseSix → SparseCore → Table

end Ramsey112
