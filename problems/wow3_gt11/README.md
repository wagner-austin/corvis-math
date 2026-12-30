# Domination and the Slater bound

The target negates *Written on the Wall III*, GT.11. Attach one leaf to
each vertex of a four-vertex clique. This connected graph has domination
number four, Slater number two and corresponding k-Slater number three.
The proposed upper bound fails.

Comparator also checks that the bound holds below order eight. For every
m ≥ 4 there is a connected graph on 2m vertices with domination number m,
Slater number two and corresponding k-Slater number at most four and
strictly below m.

[GT.11](https://github.com/RandyRDavila/WoW3/blob/801a2f4b72152742574cfb86a4d0ced878fc2a99/docs/graph-theory/gt11.md)
uses k equal to the ordinary Slater number. The independent reader checked
that the degree sum uses the largest t degrees and that attainment and
minimality give the exact three parameters. Multiplying the threshold by
positive k preserves its meaning.

A separate AI session reviewed the statement. The archived nanoda replay
of `target_proof` passed on 2026-12-25 06:20:40 UTC with the Lean 4.33.1 export.
