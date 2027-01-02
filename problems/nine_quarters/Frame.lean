import problems.nine_quarters.Statement
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open SimpleGraph
namespace NineQuarters
variable {n : ℕ}

def initial (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℚ :=
  2 * (G.degree v : ℚ) - 9

def after (f : Fin n → ℚ) (w : Fin n → Fin n → ℚ) (v : Fin n) : ℚ :=
  f v + (∑ u, w u v) - (∑ u, w v u)

end NineQuarters
