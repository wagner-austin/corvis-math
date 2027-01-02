import problems.erdos_112.WholeStatement
import problems.erdos_112.Result
import problems.erdos_112.Good
import problems.erdos_112.Sparse

namespace Ramsey112

theorem good_root (s : SmallGraphs) (p : Prices) : GoodRoot :=
  good_statement s.none23 s.seven s.least21 s.least20
    (sparse_statement s.least10 s.least11 s.least12 s.least13 s.least14 s.low s.six s.core) p

theorem whole (small : SmallGraphs) (prices : Prices)
    (refuted : ∀ m ∈ masksFromEleven, Refuted m ∨ RefutedKept m) :
    (∀ N, 30 ≤ N → ErdosRadoProperty 6 3 N) ∧ dirRamsey 6 3 ≤ 30 :=
  result (good_root small prices) refuted

#print axioms whole

end Ramsey112
