# Graph energy and three-rainbow domination

[Written on the Wall III, GT.9](https://github.com/RandyRDavila/WoW3/blob/801a2f4b72152742574cfb86a4d0ced878fc2a99/docs/graph-theory/gt9.md)
asks whether every connected finite simple graph with no induced diamond
($K_4$ minus one edge, called a “bull” on the page) satisfies
$E(G) \leq \tfrac{5}{2}\gamma_{r3}(G)+1$, where $E$ rounds the sum of
absolute adjacency eigenvalues, counted with multiplicity, to the nearest integer.
The minimum $\gamma_{r3}$ counts all colors assigned to vertices, allowing
subsets of three colors and requiring every uncolored vertex to see all
three among its neighbors.

## Comparison with the app

The app excludes an induced [five-vertex bull](https://github.com/somacdivad/grinpy/blob/597f9109b84f1c1aa8c8dd2ac5b572a05ba474de/grinpy/functions/structural_properties.py#L77-L109)
and allows [at most one color per vertex](https://github.com/RandyRDavila/TxGraffiti_APP/blob/f2cc3d2615e53c23a7531f6556828d13c7a6cd26/functions/invariant_functions.py#L892-L940),
two restrictions absent from the published bound and the Lean target.

## Prior work and proposed test

I read the full GT.9 entry and [In Reverie Together](https://arxiv.org/pdf/2507.17780#page=4)
(§2 covers GT.1–4) and found no separate paper posing, citing or settling GT.9.
After independent review, enumerate small connected graphs with no induced
diamond using nauty, minimize the total color count by integer programming
and check strict violations using exact or interval arithmetic for energy.

**Not checked in full** — Rate limits interrupted the arXiv API and
Semantic Scholar searches, and the broad Crossref results remain unscreened
([search record](https://github.com/wagner-austin/corvis-math/pull/21#pullrequestreview-6556803865)).
