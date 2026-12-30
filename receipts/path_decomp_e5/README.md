# Path decomposition without connectivity

The [original statement](../../campaigns/source-preparation/c8a3037e-prepare-583/result/statements/erdos-583/Statement.lean)
asks whether every connected graph on n vertices admits a partition of its
edges into at most ⌈n/2⌉ paths. The [variant](../../campaigns/source-preparation/e5-erdos-583-connectivity-free/result/statements/erdos-583-connectivity-free/Statement.lean)
drops the hypothesis `hG : G.Connected`. Its historical comment still says
“connected”. The declaration of `canonicalProp` quantifies over all finite
simple graphs.

The [proof](erdos_583_connectivity_free_k3k3/PathDecompDisproof.lean) uses
two disjoint triangles on six vertices. A simple path stays in one component
and covers at most two edges of a triangle. Each triangle therefore needs at
least two paths, giving at least four paths where the proposed bound is three.
This counterexample has no bearing on the connected problem.
