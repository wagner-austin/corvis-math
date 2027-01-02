import problems.nine_quarters.Statement

open SimpleGraph
namespace NineQuarters

theorem three_connected_bound : ∀ (n : ℕ), 10 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ThreeConnected G → TwoCyclic G → 9 * n ≤ 4 * G.edgeFinset.card := by sorry

end NineQuarters
