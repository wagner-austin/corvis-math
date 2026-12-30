#set page(paper:"us-letter",margin:(x:0.88in,y:0.86in),header:context [
  #set text(font:"Liberation Sans", size:8.5pt,fill:rgb("266561"))
  PROOF GUIDE  /  THREE INVOLUTIONS #h(1fr) CUBIC CAYLEY GRAPHS     •     TYPE III
],footer:context [
  #set text(font:"Liberation Sans",size:8.5pt,fill:rgb("43616B"))
  Erdős–Gyárfás   /   Casafranca §6.2, question 1 #h(1fr) #counter(page).display("1 / 1",both:true)
])
#set text(font:"Libertinus Serif",size:11.55pt)
#set par(justify:true,leading:0.53em)
#set heading(numbering:none)
#show heading: set text(font:"Liberation Sans",fill:rgb("123E4B"))
#show heading.where(level:1): set text(size:19pt)
#show heading.where(level:2): set text(size:13pt)
#show raw: set text(font:"DejaVu Sans Mono",size:0.84em)
#let bar(x)=block(fill:rgb("EDF5F2"), inset:10pt, width:100%,radius:3pt,x)
= Why the bound is 64 for three involutions

#bar[*Statement.* Take three distinct nonidentity involutions $a,b,c$ in a group $G$ with $G''' = 1$. Join $x$ to $x s$ for each of the three letters $s$. There is a simple cycle of length 4, 8, 16, 32 or 64. This includes infinite groups. A finite example forces 64.]

Suppose there is no such cycle. Read words from left to right and call a word a /return/ when its product is one. Here the commutator of $x,y$ means $x y x^(-1) y^(-1)$. A reduced word has no equal neighbours. On a cyclically reduced word this includes the junction. Its successive vertices are the products of its proper prefixes, starting with the empty one. If any two coincide on a cyclically reduced return of length $n$, a circular gap of minimal length between equal vertices gives a simple cycle of length at most $n/2$. The gap has no internal repetition and cannot have length one or two.

== The short returns upstairs

Through length eight the only possible simple cycle is `ababab`, up to renaming letters. Here is the finite part of that argument. For lengths 3 to 7, list all words in three letters, keep the cyclically reduced ones, and identify rotations, reversals and permutations. Lean verifies that the lists below cover them all.

#table(columns:(auto,1fr),inset:(x:7pt,y:3pt),stroke:none,fill:(x,y)=>if calc.even(y){rgb("EFF4F6")},
[3, 4],[`abc`   /   `abab`, `abac`],
[5, 6],[`ababc`   /   `ababab`, `ababac`, `abacbc`, `abcabc`],
[7],[`abababc`, `ababcac`, `abacabc`])

Any cyclically reduced four-step return is simple. A triangle implies $a b=c$, so `abab` returns and is cyclically reduced. This also excludes every cyclically reduced eight-step return by the same gap argument. To check other shapes, concatenate two rotated returns, cancel adjacent equal letters and strip matching ends. For instance, joining `ababc` to its rotation `babca` leaves `babcbabc`. The three seven-letter shapes similarly give eight, eight and four steps by rotating the second copy by three places. Join `ababac` to its rotation by three to get `bacbac`. Prepend the original rotated by four and reduce to get `acabcbac`, a cyclically reduced eight-step return.

For `abcabc` and `abacbc`, the same operations yield the respective 16-step returns `acabcbcabababcab` and `bcbacbabacabcaba`. To reproduce the former, start with the original return and append copies rotated left by 1 and then 2, reducing after each join. Rotate the result left by 10 and append the original. For the second use rotations 1 and 5, then rotate the result by 1 and append the original rotated by 4. Each must have a simple six-step subcycle. In the former word only the alternating shape, `ababac` and `abacbc` occur. Combining the alternating shape or `abacbc` with `abcabc` gives an eight- or four-step return. In the second word only `abcabc`, `ababac` and rotations or reversals of `abcbac` occur. The last combines with `abacbc` to give `abacacab`. These checks include the junction. Thus any cyclically reduced 16-step return needs an alternating six-step segment.

== How to lift two cycles

Pass to $H=G/G''$. Its kernel upstairs is abelian. Suppose two disjoint simple cycles of length $r$ in $H$ are joined by a simple path $B$ of length $b$ meeting them only at its ends. Write $P,Q$ for the cycles based at those ends. Assume both cycle products upstairs are nonidentity and $r+b$ is 8 or 16. The products $u,v$ of $P$ and $R=B Q B^(-1)$ lie in the kernel. If $u v = 1$ or $u=v$, use $P R$ or $P R^(-1)$. Otherwise use $P R P^(-1) R^(-1)$. These walks close and have length $2(r+b)$ or $4(r+b)$. Over a given quotient position the visits occur on distinct translates among $1,u$ in the short walk and $1,u,v,u v$ in the long one. In particular the four path crossings in the long walk carry shifts $u,u v,v,1$. Hence the walk is simple, a contradiction.
#pagebreak()
= Five exclusions in the quotient

No letter dies in $H$. Otherwise $a$ and $b a b$ commute upstairs because both belong to $G''$, giving `abababab`. Nor can $a b$ die. Then $(a b)^2$ and $c (a b)c$ commute upstairs, giving the 16-step return `ababcabcbabacbac` with no alternating six. After excluding `abab` we can also exclude triangles in $H$.

The rows below are processed in order, allowing every relabelling. In each row assume the displayed word closes in $H$ and fails to close in $G$. The latter is already known for rows 1 to 4 from page 1. The fifth row instead forces the word to close upstairs. The path column gives the usual joining length for two rotated copies. The last two columns count the verified certificate steps and their individual collision or segment checks, including repetitions.

#table(columns:(auto,1fr,auto,auto,auto),stroke:none,inset:(x:7pt,y:3pt),fill:(x,y)=>if calc.even(y){rgb("EFF4F6")},
[*Step*],[*Word*],[*Path*],[*Steps checked*],[*Alternatives*],
[1],[`abab`],[4],[38],[214],
[2],[`abac`],[4],[7],[40],
[3],[`abcabc`],[2],[22],[480],
[4],[`abacbc`],[2],[18],[289],
[5],[`babcacababcaca`],[2],[33],[2,269])

== Why the case split covers every group

Consider the three images in $G/G'$. They commute and square to one. The map from the binary three-dimensional vector space to their span has a kernel determined by which of the eight square-free products equal one. Its possible kernels are the zero space, seven lines, seven planes and the whole space. The check `complete` enumerates all subsets containing zero and closed under addition, then verifies the transition diagrams for these 16 possibilities. In particular, zero or repeated images are allowed.

In each diagram choose a word $r_i$ for every state $i$ along a spanning tree. An edge $i arrow.r j$ of colour $s$ contributes $r_i s r_j^(-1)$ in $H$. This lies in the abelian subgroup $G'/G''$. Tree edges contribute one, and reversing an edge inverts its contribution. A loop has order dividing two. At most five coordinates suffice for the remaining edges in the checked diagrams. A walk now has a vector of signed counts. Multiplication telescopes to its initial representative times the word times the inverse final representative. Thus a return in $H$ gives a trivial product for its vector from *every* state. Integer combinations preserve this fact. Conversely, a walk back to its starting state whose vector is such a combination returns in $H$.

== What the certificates prove

For a proposed join, list the proper prefixes of $P$, the internal prefixes of $B$, and $B$ followed by each proper prefix of $Q$. Distinct products would contradict page 1. Consequently at least one pair agrees. Each possible equality is a new return, one prefix followed by the reverse of the other. Different final states rule it out immediately. For every other pair, the certificate gives signed combinations of the known return vectors, including those of this new return, that imply a previously excluded set of relations.

The checker works from the leaves up. It verifies contradictions under additional hypotheses, then rules out the parent hypotheses by covering every alternative. It also verifies all positive conditions for the chosen walk. A root has no extra hypotheses. Eleven diagrams in step 2 fail already at the state test. There are 80 cases in all. The search program chose the walks and coefficients. Its output is only input data for the proof. No upper bound on the size of $H$ or search for all possible joining paths is needed.
#pagebreak()
= Exceptional walks and the sharp example

Two constructions handle overlaps. If $P,Q,R$ have the same product in $H$, the three differences $P Q^(-1), R P^(-1), Q R^(-1)$ commute upstairs, and their product is one by cancellation in a different order. If $P,Q$ return in $H$, the commutator of $P$ with $B Q B^(-1)$ also closes upstairs. For each cyclically reduced 16-step walk the checker tests the alternating six-step segments. For a cyclically reduced 32-step walk it also tests all cyclically reduced segments of lengths 9 through 15. A simple closed 16-step segment would itself contradict the hypothesis.

For example, step 2 can use the paths `ab`, `ca`, `bcbc`. In step 3 the 32-step choices for $(P,B,Q)$ are (`ababcb`, `cb`, `abcabc`) and (`abcabc`, `b`, `abcbabac`) up to relabelling. Step 5 sometimes uses the 8-step word `abacabac` and a path of length 8 instead of the 14-step word.

The remaining step 2 case has `abac` and `ababab` returning in $H$. The marked subgroup is the dihedral group of order six, since $c=a b a$ and $a b$ has order three. Its labelled graph is $K_(3,3)$. Now apply the signed-count argument upstairs over this six-state graph. The 32-step word `babcabacababacbacbababcababacaba` has zero vector. Up to orientation and rotation, just four candidate subcycles remain. If `ababab` closes, its vector forces `ababacababcacabc` to close. For `ababababac`, `ababababcabc` and `ababacbababc`, the negative sum of the vectors starting at $c$ and $a b$ forces `abcabc` to close. Page 1 excludes all these consequences.

== Closing the upper bound

The fifth word is the commutator of `baba` and `acac` after cancellation. Both factors lie in $G'$, so it closes in $H$. Step 5 makes it close in $G$ in every labelling. Rotate it left by two to `bcacababcacaba`. Replace $a,b,c$ in the original word by $c,a,b$ and rotate left by five to `bcacabcbcacabc`. These returns share a six-letter beginning. The two remaining paths therefore have equal products. One followed by the reverse of the other gives `abcacabacbacacbc`, a cyclically reduced 16-step return without an alternating six. This is the contradiction.

== Why a smaller bound fails

#link("https://github.com/AndyRCC/erdos-gyarfas-cayley/blob/ba7e881cdd4ad7e8df84ffcad202aaddef30dd9a/proofs/03_derived_length_3.md#L673-L700")[Casafranca §6.1] applies the girth argument of R7 twice to the cube. Here is a concrete finite version. For a finite group $D$ use the semidirect product of the additive group of functions on $D times {a,b,c}$ with values modulo three by $D$. An element $x$ acts by replacing the input $g$ with $g x$. Lift letter $s$ with function supported on its own colour, of value $[g=1]-[g s=1]$. The lifted letters still square to one. The kernel is abelian, so derived length rises by at most one.

Suppose the base girth is $g$ and a cyclically reduced lifted return has length below $3g$. Rotate to begin with a nonempty base return of minimal length. Its end letters differ. The remainder is empty or returns only at its end, since two more returns would cost at least $2g$. At the identity the coordinate of the opening colour counts departures minus arrivals. This coordinate telescopes along the walk by the shift action. The opening piece contributes one. The remainder contributes zero or one since cyclic reduction forbids a final arrival in that colour. This contradicts zero modulo three. Matching ends of a reduced return can be stripped beforehand. Starting at the cube gives girths at least 12 and 36 in succession. A simple cycle gives a reduced return, so none of the four smaller lengths can occur.
