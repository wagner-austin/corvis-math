import problems.erdos_112.SymmetryStatement
import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace Ramsey112

def IsIndep {V : Type*} (G : Digraph V) (s : Finset V) : Prop :=
  G.toSimpleGraphInclusive.IsIndepSet (s : Set V)

def IsTransTournament {V : Type*} (G : Digraph V) (l : List V) : Prop :=
  l.Nodup ∧ l.Pairwise G.Adj

def ErdosRadoProperty (n m N : Nat) : Prop :=
  ∀ G : Digraph (Fin N),
    (∃ s : Finset (Fin N), s.card = n ∧ IsIndep G s) ∨
    (∃ l : List (Fin N), l.length = m ∧ IsTransTournament G l)

noncomputable def dirRamsey (n m : Nat) : Nat := sInf {N | ErdosRadoProperty n m N}

def FinalStatement : Prop :=
  FourInFifteen → GoodRoot → (∀ m ∈ masksFromEleven, Refuted m ∨ RefutedKept m) →
    (∀ N, 30 ≤ N → ErdosRadoProperty 6 3 N) ∧ dirRamsey 6 3 ≤ 30

end Ramsey112
