import problems.erdos_112.SmallCheck
import problems.erdos_112.PriceCheck
import problems.erdos_112.CoverStatement

namespace Ramsey112

def Closed (m : Nat) : Prop :=
  ∃ leaves : List (List Int), covers 400 leaves = true ∧
    ∀ p ∈ leaves, LeafRefuted (formula (decode m)) p ∨ LeafRefuted (formulaKept (decode m)) p

end Ramsey112
