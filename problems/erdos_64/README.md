# Three involutions and an exact bound of 64

## The question

In [§6.2, question 1](https://github.com/AndyRCC/erdos-gyarfas-cayley/blob/ba7e881cdd4ad7e8df84ffcad202aaddef30dd9a/proofs/03_derived_length_3.md#L714-L718), Andy Casafranca asks for the optimal bounds for two kinds of cubic Cayley graphs. For type III, can we always find a simple cycle of power-of-two length at most 64, or do we sometimes need 128?

## The theorem

**The optimal bound for type III is 64.** Take any group $G$, finite or infinite, of derived length at most three. Choose three distinct nonidentity involutions $a,b,c$. Join each vertex $x$ to $xa$, $xb$ and $xc$. The graph contains a simple cycle of length **4, 8, 16, 32 or 64**. There is a finite example in which none of the four smaller lengths occurs.

An involution is a move that undoes itself. A simple cycle returns to its starting vertex and has no other repeated vertex. The three moves need not generate the whole group. The condition on the group means that taking the commutator subgroup three times gives the trivial group.

## What was known

Casafranca proved **both** the upper bound of 128 and the lower bound of 64 in [his type III result and §6.1](https://github.com/AndyRCC/erdos-gyarfas-cayley/blob/ba7e881cdd4ad7e8df84ffcad202aaddef30dd9a/proofs/03_derived_length_3.md#L663-L699). The improvement here is the upper bound of 64. The lower-bound contribution here is a Lean formalization of his argument.

## The idea and the five steps

Write a walk as a word in the three letters. A word *returns* if its product is the identity. A return can still visit a vertex twice along the way. For instance, `aabb` already comes home after two moves.

Suppose a counterexample exists. Call a word *cyclically reduced* if consecutive letters differ, including across the join between the end and the beginning. A cyclically reduced four-step return must be simple. Indeed, in any cyclically reduced return, a gap of one step would require an identity move, and a gap of two steps would require an immediate reversal. If a vertex repeats before the end, choose two equal visits with minimal circular separation. The arc between them gives a simple cycle of at most half the length. Classifying the short words up to rotation, reversal and renaming leaves just one possible simple cycle of length at most eight, the alternating six-step word `ababab`. In particular, any cyclically reduced 16-step return would have to contain an alternating six-step return, possibly across the join.

Now work in the quotient $H=G/G''$. It forgets some distinctions between vertices. A walk that returns in $H$ can end in $G$ at a nonidentity element of $G''$. Since $G'''=1$, those endpoints commute. This lets us combine walks so that the result closes in $G$. For example, if two loops have products $u,v$ in $G''$, following them and then their inverses in the same order gives $uvu^{-1}v^{-1}=1$. To get a simple cycle we must also account for every possible repeated visit.

The [three-page guide](guide.pdf) gives the constructions and exceptional cases. Its [Typst source](guide.typ) is included.

The five steps below apply to every renaming of the letters. Each step can use the exclusions already established.

| Step | Word | What the proof establishes under the counterexample assumption |
| --- | --- | --- |
| 1 | `abab` | Two distinct marked moves cannot commute in $H$. This rules out the alternating four-step return. |
| 2 | `abac` | Conjugating one marked move by another cannot give the third in $H$. This rules out the other four-step pattern, including the exceptional case involving a six-vertex graph. |
| 3 | `abcabc` | Repeating the three-letter word twice cannot return in $H$. |
| 4 | `abacbc` | This six-step pattern cannot return in $H$ either. |
| 5 | `babcacababcaca` | This word always returns in $H$. Using the earlier exclusions, this step rules out a failure to return in $G$. |

Why does step 5 finish the argument? The word is a commutator of `baba` and `acac` after cancellation. Both are in $G'$, explaining the return in $H$. Once the return in $G$ is known, rotate two differently labelled copies so they share the beginning `bcacab`. The two eight-letter tails must have the same product. Follow one tail and reverse the other to get `abcacabacbacacbc`. This cyclically reduced 16-step return has no alternating six-step segment, even across the join, contradicting the short-word analysis.

**Why 64 is necessary.** Casafranca starts with the cube and applies a construction twice. Each stage keeps a signed count modulo three of traversals by location and edge colour. A walk that closes in the enlarged graph must also balance those counts. The argument raises the lower bound on ordinary cycle length from 4 to 12 and then to 36. The Lean construction uses a finite group of functions at each stage. Projection preserves the three distinct moves, their squares remain the identity, and the added kernel is abelian. The resulting group has derived length at most three. Since 36 exceeds 32, the upper bound forces a cycle of length 64 in this example.

## What the computer checks

The proof covers infinite groups by classifying relations among three moves in the abelian quotient $G/G'$. Only the parity of each letter count matters there. The eight possible parity triples form a binary vector space. Those that return form a subspace. There are 16 possibilities, comprising the zero subspace, seven lines, seven planes and the whole space. This includes cases where a move disappears or two moves coincide in the quotient.

Lean checks that the list is exhaustive and checks all **5 × 16 = 80 cases**. In each diagram, signed counts on edges outside a spanning tree encode products in the abelian group $G'/G''$. The search supplied walks and integer combinations of these counts. Lean checks the deductions, including the possible collisions that could spoil a proposed cycle. The search program need not be trusted. The lower bound uses a separate proof that the girth increases at each of the two stages.

An independent graph search using GAP and C++ found a qualifying cycle for all 82,499,423 unordered triples tested in groups of derived length at most three, covering the Small Groups library through order 255 and ten larger extensions.
This finite check is supporting evidence. The proof covers arbitrary orders and infinite groups.

## How to replay

Use Linux with Git, bubblewrap, unprivileged user namespaces and the pinned Lean 4.37.1 toolchain, including Lake and `nanoda_bin`. Run the following from `problems/erdos_64/`. The [upper statement](Statement.lean) and [proof](Solution.lean) are in this directory. The [lower statement](lower/LowerStatement.lean) and [proof](lower/LowerSolution.lean) use a separate Lake project with an identical [base statement](lower/Statement.lean). The dependency downloads need network access. The two projects build separately. To rebuild the guide, run `typst compile guide.typ` with Typst 0.14.2.

```bash
set -e
(
  cmp Statement.lean lower/Statement.lean
  export PATH="$(lean --print-prefix)/bin:$PATH"
  lake exe cache get Mathlib.GroupTheory.Solvable Mathlib.GroupTheory.QuotientGroup.Basic Mathlib.Tactic.Group
  lake build
  lake build Solution
  lake env lean -DwarningAsError=true Statement.lean
  lake env lean -DwarningAsError=true Solution.lean
  lake comparator --json
)
(
  cd lower
  export PATH="$(lean --print-prefix)/bin:$PATH"
  lake exe cache get Mathlib.GroupTheory.Solvable Mathlib.GroupTheory.QuotientGroup.Basic Mathlib.Tactic.Group Mathlib.GroupTheory.SemidirectProduct Mathlib.Data.ZMod.Basic Mathlib.Data.Fintype.Pi
  lake build
  lake build LowerSolution
  lake env lean -DwarningAsError=true LowerStatement.lean
  lake env lean -DwarningAsError=true LowerSolution.lean
  lake comparator --json
)
```

Look for `judgement` equal to `accepted` in **both** reports, with successful statement comparison, axiom checks and kernel reports for `Lean default` and `nanoda`. The challenge files declare the goals and intentionally contain placeholders. The solution files supply the proofs. The relevant theorems are `Erdos64.upper64` and `Erdos64.lower64`. The upper project also checks `Erdos64.large_girth`, an earlier result assuming no nonempty reduced word of length at most twelve returns in the quotient. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Scope

This answers the type III part of Casafranca’s question. It leaves type IT and the general Erdős–Gyárfás conjecture outside its scope. A graph can have shorter cycles of other lengths. The result makes no claim of priority. The [earlier large-girth argument and references](https://github.com/wagner-austin/corvis-math/blob/4fbc4b8d12fc7def04ebbbe74bc9864d22d5c92d/problems/erdos_64/README.md) and [exploratory checks](../../attempts/64.md) are separate.

## How the work was done

AI agents directed by the repository owner found the upper-bound argument and wrote the exposition and Lean proofs. They formalized Casafranca’s lower bound. A separate AI reviewer read the statements against the source and replayed both projects from clean builds. Lean and nanoda accepted the proofs. The checks rejected deliberately damaged versions. There has been no human peer review.

## Sources

- Andy Casafranca, [*Every Cayley graph of a solvable group of derived length ≤ 3 contains a cycle whose length is a power of 2*](https://github.com/AndyRCC/erdos-gyarfas-cayley/blob/ba7e881cdd4ad7e8df84ffcad202aaddef30dd9a/proofs/03_derived_length_3.md), especially Theorem DL3-III and §§6.1–6.2.
- Andy Casafranca, [§7, Theorem R7 and the girth lemma](https://github.com/AndyRCC/erdos-gyarfas-cayley/blob/ba7e881cdd4ad7e8df84ffcad202aaddef30dd9a/proofs/02_derived_length_3_type_XX.md#L249-L263).
- [Erdős problem 64](https://www.erdosproblems.com/64), the general graph question.
- [Problem discussion](https://www.erdosproblems.com/forum/discuss/64), [UCSD collection](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/PowerOfTwoCycles.html) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/ba190105510be0f8ea0f163fc16bb97bf9b67be1/FormalConjectures/ErdosProblems/64.lean) for the unrestricted question.
