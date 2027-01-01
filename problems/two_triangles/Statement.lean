import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Pairwise.Basic

namespace SimpleGraph
def IsDecomposition {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
  (⋃ H ∈ D, H.edgeSet) = G.edgeSet

end SimpleGraph

namespace FCExtracted
open SimpleGraph
namespace Erdos583
def IsPathSubgraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ H = p.toSubgraph

abbrev canonicalProp.{_fc_u_1} : Prop := ∀ {V : Type _fc_u_1} [Fintype V] (G : SimpleGraph V), (∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊)
end Erdos583
end FCExtracted
def canonicalProp.{_fc_u_1} : Prop := FCExtracted.Erdos583.canonicalProp.{_fc_u_1}
