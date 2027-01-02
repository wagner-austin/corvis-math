import problems.nine_quarters.Covered
import problems.nine_quarters.Halves
open SimpleGraph Finset
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem outside_middle (v : Fin n) (d : G.degree v ≤ 5 ∨ 9 ≤ G.degree v) :
    0 ≤ finalCharge G v := by
  have cov := covered hn c h
  have := at_least_three (by omega) h.one v
  rcases d with lo|hi
  · by_cases e : G.degree v = 5
    · exact five_nonneg hn c h cov v e
    exact small_nonneg hn c h cov v (by omega)
  exact big_nonneg hn c h cov hi

theorem reduce_middle
    (mid : ∀ v, 6 ≤ G.degree v → G.degree v ≤ 8 → 0 ≤ finalCharge G v) :
    9 * n ≤ 4 * G.edgeFinset.card := by
  apply bound_of_charge G (finalCharge G) (total_charge G)
  intro v
  by_cases e : G.degree v ≤ 5 ∨ 9 ≤ G.degree v
  · exact outside_middle hn c h v e
  exact mid v (by omega) (by omega)

end NineQuarters.Rule
