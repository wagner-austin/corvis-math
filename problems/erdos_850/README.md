# Erdős 850, three consecutive prime supports

[Question](https://www.erdosproblems.com/850) · [Discussion](https://www.erdosproblems.com/forum/discuss/850) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/ba190105510be0f8ea0f163fc16bb97bf9b67be1/FormalConjectures/ErdosProblems/850.lean)

The question asks whether two distinct positive starts give the same
prime divisors at each of the three positions. The discussion confirms
positivity. Exchange the starts to put the smaller first. The upstream
natural-number version allows zero, whose empty prime set would force
the other start to be one. Their successors have different prime sets.

The two partial targets use just one inclusion at each outer position.
For t(y−x) = s x(x+1)(x+2) with t positive, seek distinct primes dividing
t+2s, one from the reduced numerator of y/x and the other from that
of (y+2)/(x+2). When t=2 the second target asks for both primes to
divide s+1. Neither target decides the existence question.

## Sources checked on 30 December 2026 UTC

[Erdős 1963, problem 60](https://users.renyi.hu/~p_erdos/1963-14.pdf#page=46)
asks about the two-term family. [Erdős 1980](https://users.renyi.hu/~p_erdos/1980-11.pdf)
discusses prime divisors of whole blocks. For the exact three-term
condition see [Shorey and Tijdeman, Theorem 9.1](https://arxiv.org/pdf/1612.05438),
which assumes an explicit abc conjecture.

[Gao's project](https://github.com/JonahGao786/erdos-woods-lean/blob/52ae783c03156ce69982fb866ed52228b8ebf476/Sol850/RESULTS.md)
reports finite exclusions, including s through 1090 when t=2 for full
matches. Its [multiplier sieve](https://github.com/JonahGao786/erdos-woods-lean/blob/52ae783c03156ce69982fb866ed52228b8ebf476/Sol850/Sol850/Twice/Core.lean)
already uses factors of s+1. [Henriksson, Theorem 1.1](https://zenodo.org/records/25366469/files/Erdos-850-Three-Radicals.pdf)
reports a computation through 10²¹. These reports were not replayed here.
The 1996 reference was unavailable and Semantic Scholar still returned 429
on retry. No novelty claim.

## Proof

Write y/x in lowest terms. Its numerator exceeds one, so choose a prime p
dividing it. Then p divides y, hence also x by inclusion. This puts p in
both the cancelled gcd and the numerator, giving p² dividing y.
Apply the same argument to (y+2)/(x+2) to obtain q² dividing y+2.
Equality of p and q would force their square to divide two.

Rearranging the gap formula gives

$$ t y = x (t+s(x+1)(x+2)), \qquad t(y+2)=(x+2)(t+sx(x+1)). $$

The two reduced numerators divide the respective parenthesized factors.
Reduce the first factor modulo p using x ≡ 0 and the second modulo q
using x ≡ −2. Both primes therefore divide t+2s. For example, x=4 and
y=16 allow t=10 and s=1. The numerators are 4 and 3, and 12 has exactly
the two required primes. The middle terms have different prime supports.

When t=2 and s is even, halve both coefficients first. When s is odd,
every prime dividing 2(s+1) already divides s+1. In particular s+1 cannot
be a prime power.

The [independent reader](https://github.com/wagner-austin/corvis-math/pull/30#pullrequestreview-6557392151)
confirmed the statement and both partial targets at
`2fcd25a1fd2c9fadcafde6f594ba561363b10b27`.
On 30 December 2026 UTC the unchanged targets passed sandboxed
`lake comparator --json` with Lean 4.37.1 and nanoda. The challenge and
solution have the same direct imports. The [finite checks](../../attempts/850.md)
are separate.
