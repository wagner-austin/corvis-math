import problems.nine_quarters.Join
import problems.nine_quarters.Seven
import problems.nine_quarters.Eight

open SimpleGraph
namespace NineQuarters

theorem Rule.final_nonneg {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G) (v : Fin n) :
    0 ≤ Rule.finalCharge G v := by
  have cov := Rule.covered hn c h
  by_cases d : G.degree v ≤ 5 ∨ 9 ≤ G.degree v
  · exact Rule.outside_middle hn c h v d
  rcases (show G.degree v = 6 ∨ G.degree v = 7 ∨ G.degree v = 8 by omega) with d6|d7|d8
  · exact Rule.six_nonneg hn c h cov d6
  · exact Rule.seven_nonneg hn c h cov d7
  · exact Rule.eight_nonneg hn c h cov d8

theorem three_connected_bound : ∀ (n : ℕ), 10 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ThreeConnected G → TwoCyclic G → 9 * n ≤ 4 * G.edgeFinset.card := by
  intro n hn G _ c h
  exact bound_of_charge G (Rule.finalCharge G) (Rule.total_charge G) (Rule.final_nonneg hn c h)

end NineQuarters
