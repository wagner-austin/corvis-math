import problems.erdos_112.Final
import problems.erdos_112.FourInFifteen

namespace Ramsey112

theorem result (good : GoodRoot) (refuted : ∀ m ∈ masksFromEleven, Refuted m ∨ RefutedKept m) :
    (∀ N, 30 ≤ N → ErdosRadoProperty 6 3 N) ∧ dirRamsey 6 3 ≤ 30 :=
  final_statement Small.four_in_fifteen good refuted

#print axioms result

end Ramsey112
