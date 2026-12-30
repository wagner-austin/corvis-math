# Graph energy and three-rainbow domination

**The complete graph on six vertices refutes the bound as written.**
This is a minor counterexample because every vertex already sees every
other vertex, so a single colored vertex suffices at any order.
On six vertices the rounded energy is 10 and the proposed upper bound is $17/2$.

## Claim

[Written on the Wall III, GT.9](https://github.com/RandyRDavila/WoW3/blob/801a2f4b72152742574cfb86a4d0ced878fc2a99/docs/graph-theory/gt9.md)
asks whether every connected finite simple graph with no induced diamond
($K_4$ minus one edge, called a “bull” on the page) satisfies
$E(G) \leq \tfrac{5}{2}\gamma_{r3}(G)+1$, where $E$ rounds the sum of
absolute adjacency eigenvalues, counted with multiplicity, to the nearest integer.
The minimum $\gamma_{r3}$ counts all colors assigned to vertices, allowing
subsets of three colors and requiring every uncolored vertex to see all
three among its neighbors.

## Counterexample

Every four vertices of $K_6$ induce a complete graph, so none induce a
diamond. Assign all three colors to one vertex and leave the other five
empty. Each empty vertex sees all three colors. Conversely, any valid
labeling with an empty vertex must use all three colors somewhere, while
one without an empty vertex costs at least six. Thus $\gamma_{r3}(K_6)=3$.

The adjacency matrix is the all-ones matrix minus the identity.
[The proof](Solution.lean) computes its characteristic polynomial as
$(X-5)(X+1)^5$. The sum of the absolute roots with multiplicity is
$5+5=10$, so rounding leaves it unchanged. This exceeds
$\tfrac{5}{2}\cdot 3+1=\tfrac{17}{2}$ by $\tfrac{3}{2}$.

## Comparison with the app

The app excludes an induced [five-vertex bull](https://github.com/somacdivad/grinpy/blob/597f9109b84f1c1aa8c8dd2ac5b572a05ba474de/grinpy/functions/structural_properties.py#L77-L109)
and allows [at most one color per vertex](https://github.com/RandyRDavila/TxGraffiti_APP/blob/f2cc3d2615e53c23a7531f6556828d13c7a6cd26/functions/invariant_functions.py#L892-L940),
two restrictions absent from the published bound and the Lean target.

## Search and verification

The [first pass](https://github.com/wagner-austin/corvis-math/issues/20#issuecomment-8213657924)
used a temporary script (`pass.ts`) to filter connected graphs generated
by nauty through order seven, minimize the weight with Z3 and bound energy
with PARI/GP. The Lean proof checks the single witness directly. It makes
no claim about the smallest counterexample or the other search results.

On 2026-12-30 UTC a separate AI session [read back the corrected statement](https://github.com/wagner-austin/corvis-math/pull/21#pullrequestreview-6556837526)
and confirmed its meaning. The proof session ran `lake build` and
`lake comparator` with Lean 4.37.1. The sandboxed comparison accepted
`WoW3GT9.target_proof` with both the Lean kernel and nanoda.

## Prior work and limits

I read the full GT.9 entry and [In Reverie Together](https://arxiv.org/pdf/2507.17780#page=4)
(§2 covers GT.1–4) and found no separate paper posing, citing or settling GT.9.

**Not checked in full** — The arXiv API and Semantic Scholar returned
rate limits or timeouts on retries. The broad Crossref results remain unscreened
([search record](https://github.com/wagner-austin/corvis-math/pull/21#pullrequestreview-6556803865)).
