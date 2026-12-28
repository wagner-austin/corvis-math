module
public import FormalConjecturesUtil

namespace FCExtracted
@[expose] public section
open SimpleGraph
namespace Erdos583
def IsPathSubgraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ H = p.toSubgraph

/--
Every connected graph on $n$ vertices can be partitioned into at most $\lceil n/2\rceil$
edge-disjoint paths.

A problem of Erdős and Gallai.
-/
@[expose] public abbrev canonicalProp.{_fc_u_1} : Prop := ∀ {V : Type _fc_u_1} [Fintype V] (G : SimpleGraph V) (hG : G.Connected), (∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊)
end Erdos583
end
end FCExtracted
@[expose] public def canonicalProp.{_fc_u_1} : Prop := FCExtracted.Erdos583.canonicalProp.{_fc_u_1}
