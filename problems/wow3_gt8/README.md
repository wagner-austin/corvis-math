# Graph energy and line graph domination

The 12-cycle refutes three readings of *Written on the Wall III*, GT.8.
Its line graph has independent domination number four, so twice the
difference from the order is 16. The proof gives a real eigenbasis and
shows that the sum of the absolute eigenvalues plus one half is below 16.
This covers the unrounded bound and rounding to a nearest integer, including
either choice at a tie.

The independent reader checked the [GT.8 statement](https://github.com/RandyRDavila/WoW3/blob/801a2f4b72152742574cfb86a4d0ced878fc2a99/docs/graph-theory/gt8.md)
against both the exact GraphCalc and rounded TxGraffiti readings. Each
undirected edge appears once. The full orthogonal eigenbasis accounts for
multiplicities. The half-unit relaxation is weaker than either reading.
The cycle has energy 8 + 4√3 and a unique nearest integer of 15.

A separate AI session reviewed the statement. The archived nanoda replay
of `target_proof` passed on 2026-12-25 06:21:49 UTC with the Lean 4.33.1 export.
