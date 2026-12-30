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
