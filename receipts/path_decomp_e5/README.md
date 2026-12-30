# Two disjoint triangles

The [statement and proof](../../problems/two_triangles/) omit connectivity.
Each triangle needs two paths. Their disjoint union needs four, whereas the
claimed bound on six vertices is three. This says nothing about connected graphs.

In [the archived run](erdos_583_connectivity_free_k3k3/), `witness_refutation.cnf`
encodes the search for a partition into at most three paths. The DRAT and
LRAT files refute that CNF. The Proofs workflow checks them with
[drat-trim and lrat-check](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985).
The separate Lean proof establishes the link to paths.

The remaining search inputs and receipts describe the original run.
Their hashes refer to the files at revision `2d58a4b`.
