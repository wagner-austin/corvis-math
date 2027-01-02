import problems.seven_thirds.Statement

open SimpleGraph
namespace CyclicNeighborhoods

theorem conjecture_five : ∀ (n : ℕ), 9 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    FourConnected G → TwoCyclic G → 3 * G.edgeFinset.card ≥ 7 * n := by sorry

end CyclicNeighborhoods
