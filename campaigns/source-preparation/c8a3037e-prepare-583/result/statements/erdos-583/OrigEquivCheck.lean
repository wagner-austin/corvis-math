module
public import FormalConjecturesUtil
public import Statement

private def _fcTypeOf {p : Prop} (_ : p) : Prop := p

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

private axiom _fc_orig_decl {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊
private theorem _fc_orig_equiv_check.{_fc_u_1} : _fcTypeOf @_fc_orig_decl.{_fc_u_1} = _root_.canonicalProp.{_fc_u_1} := rfl
