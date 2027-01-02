import problems.nine_quarters.Transfer
import problems.nine_quarters.Geometry
open Finset SimpleGraph
namespace NineQuarters
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v : Fin n} {S L : List (Fin n)}
theorem Row.ringEight (r : Row G v L) (hn : 10 ≤ n) (h : TwoCyclic G)
    (d : G.degree v ≤ 8) : ∃ P, RingSet G [v] L P := by
  apply r.span.ofCycle
  rw [show [v].toFinset = ({v} : Finset (Fin n)) by ext; simp]
  exact pair_cycle_aux
  where
    pair_cycle_aux : ¬ (G.induce (↑(boundary G {v}) : Set (Fin n))).IsAcyclic := by
      rcases h {v} (by simp) (by simp) with dom | cyc
      · have := cover_size dom
        rw [boundary_single,card_singleton,card_neighborFinset_eq_degree] at this
        omega
      · exact cyc

end NineQuarters
