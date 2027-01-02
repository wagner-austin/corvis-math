import problems.erdos_112.WriteText
import problems.erdos_112.CompleteStatement

namespace Printing

def NoSolution (s : String) : Prop :=
  ∃ v k cs, dimacs s = some (v, k, cs) ∧
    ¬ ∃ a : Set Nat, ∀ c ∈ cs, ∃ x ∈ c, (0 < x ↔ x.natAbs ∈ a)

def ClosedText (m : Nat) : Prop :=
  ∃ leaves : Rows, Ramsey112.covers 400 leaves = true ∧
    ∀ p ∈ leaves, ∃ kept : Bool, NoSolution (output (source kept m) p)

end Printing
