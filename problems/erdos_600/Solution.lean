module

public import problems.erdos_600.Statement
import Mathlib.Tactic.Linarith

namespace Erdos600

open scoped Classical
open SimpleGraph

variable {n r : ℕ}

private def project (v : Fin n) : Fin (n+1) → Fin n :=
  Fin.cases v id

private lemma clone_ok {G : SimpleGraph (Fin n)} (h : Admissible r G) (v : Fin n) :
    Admissible (r+1) (G.comap (project v)) := by
  intro x y hxy
  obtain ⟨lo, hi⟩ := h _ _ (comap_adj.mp hxy)
  have count : book (G.comap (project v)) x y =
      (if G.Adj (project v x) v ∧ G.Adj (project v y) v then 1 else 0) +
        book G (project v x) (project v y) := by
    unfold book
    rw [Fin.sum_univ_succ]
    simp only [comap_adj, project, Fin.cases_succ, id_eq, Fin.cases_zero]
    rfl
  rw [count]
  split <;> omega

private lemma degree_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) :
    G.degree x = ∑ y, if G.Adj x y then 1 else 0 := by
  rw [Finset.sum_boole, ← G.card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  simp

private lemma clone_edges (G : SimpleGraph (Fin n)) (v : Fin n) :
    edges (G.comap (project v)) = edges G + G.degree v := by
  have hd (x : Fin (n+1)) :
      (G.comap (project v)).degree x =
        (if G.Adj v (project v x) then 1 else 0) + G.degree (project v x) := by
    rw [degree_sum, degree_sum, Fin.sum_univ_succ]
    simp only [comap_adj, project, Fin.cases_succ, id_eq, Fin.cases_zero]
    congr 1
    · exact if_congr (G.adj_comm _ _) rfl rfl
  have eq := (G.comap (project v)).sum_degrees_eq_twice_card_edges
  rw [Fin.sum_univ_succ] at eq
  simp only [hd, project, Fin.cases_zero, Fin.cases_succ, id_eq, Finset.sum_add_distrib] at eq
  change (if G.Adj v v then 1 else 0) + G.degree v + ((∑ y, if G.Adj v y then 1 else 0) + ∑ y, G.degree y) =
    2 * edges (G.comap (project v)) at eq
  rw [ite_eq_right (G.loopless.irrefl v), zero_add, ← degree_sum, G.sum_degrees_eq_twice_card_edges] at eq
  change G.degree v + (G.degree v + 2 * edges G) = _ at eq
  omega

private lemma bounded (n r : ℕ) : BddAbove (sizes n r) := by
  refine ⟨n.choose 2, ?_⟩
  rintro m ⟨G, _, rfl⟩
  simpa [edges] using (card_edgeFinset_le_card_choose_two (G := G))

public theorem adjacent_orders : AdjacentOrders := by
  intro r _ n hn
  have : NeZero n := ⟨by omega⟩
  have ne : (sizes n r).Nonempty :=
    ⟨_, ⊥, by intro x y h; exact h.elim, rfl⟩
  obtain ⟨G, hg, hsize⟩ := Nat.sSup_mem ne (bounded n r)
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have avg := Finset.sum_le_card_nsmul Finset.univ (fun v => G.degree v) G.maxDegree
    (fun x _ => G.degree_le_maxDegree x)
  rw [G.sum_degrees_eq_twice_card_edges, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hv] at avg
  have low : edges G + G.degree v ≤ extremal (n+1) (r+1) :=
    le_csSup (bounded _ _) ⟨_, clone_ok hg v, clone_edges G v⟩
  change edges G = extremal n r at hsize
  rw [← hsize, Nat.add_mul]
  exact (Nat.add_le_add_left avg _).trans (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left n low)

public theorem unbounded_given_growth : UnboundedGivenGrowth := by sorry

end Erdos600
