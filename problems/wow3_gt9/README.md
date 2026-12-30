# Graph energy and three-rainbow domination

[Written on the Wall III, GT.9](https://github.com/RandyRDavila/WoW3/blob/801a2f4b72152742574cfb86a4d0ced878fc2a99/docs/graph-theory/gt9.md)
asks whether every connected bull-free finite simple graph satisfies
$E(G) \leq \tfrac{5}{2}\gamma_{r3}(G)+1$, where $E$ rounds the sum of
absolute adjacency eigenvalues, counted with multiplicity, to the nearest integer.
The minimum $\gamma_{r3}$ counts all colors assigned to vertices, allowing
subsets of three colors and requiring every uncolored vertex to see all
three among its neighbors.

## What a counterexample must show

The Lean target requires a strict violation without a rounding tie, excludes
both the page's induced diamond and the [five-vertex bull](https://github.com/somacdivad/grinpy/blob/597f9109b84f1c1aa8c8dd2ac5b572a05ba474de/grinpy/functions/structural_properties.py#L77-L109),
and requires an optimum that also respects the [app's one-color limit](https://github.com/RandyRDavila/TxGraffiti_APP/blob/f2cc3d2615e53c23a7531f6556828d13c7a6cd26/functions/invariant_functions.py#L892-L940).

## Prior work and proposed test

I read the full GT.9 entry and [In Reverie Together](https://arxiv.org/pdf/2507.17780#page=4)
(§2 covers GT.1–4) and found no separate paper posing, citing or settling GT.9.
After independent review, test small complete graphs by computing energy
from the exact characteristic polynomial and checking the bound with
three distinct colors on separate vertices.
