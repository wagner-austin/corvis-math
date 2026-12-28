namespace BaldouskiProblem4_15

/-- A finite simple undirected graph on vertex set `Fin n` (irreflexive, symmetric). -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

/-- Finite-walk reachability in `G`. -/
inductive Reachable {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Prop where
  | refl (v : Fin n) : Reachable G v v
  | step {u v w : Fin n} : G.adj u v = true → Reachable G v w → Reachable G u w

/-- `G` is connected iff every pair of vertices is joined by a finite walk.
For `n ≥ 3`, connectivity automatically excludes isolated vertices and isolated edges. -/
def Connected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, Reachable G u v

/-- A cover of `V(G)` by at most `k` cliques: a map `c : Fin n → Fin k` such that
every two distinct vertices assigned the same part are adjacent in `G`. -/
def HasCliqueCover {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ∀ u v : Fin n, u ≠ v → c u = c v → G.adj u v = true

/-- The vertex clique cover number of `G` equals `k`: `V(G)` can be partitioned into
`k` cliques and cannot be covered by fewer than `k` cliques. -/
def CliqueCoverNumberEq {n : Nat} (G : SimpleGraph n) (k : Nat) : Prop :=
  HasCliqueCover G k ∧ ∀ m : Nat, m < k → ¬ HasCliqueCover G m

/-- Product of `w v u` over all neighbors `u : Fin n` of `v` in `G` (each incident
undirected edge `{v, u}` counted once in `v`'s product degree `pd_G(v)`). -/
def prodDeg {n : Nat} (G : SimpleGraph n) (w : Fin n → Fin n → Nat) (v : Fin n) : Nat :=
  (List.finRange n).foldl (fun acc u => if G.adj v u then acc * w v u else acc) 1

/-- An edge labeling `w : E(G) → {1, ..., s}` represented as a symmetric weighted
adjacency matrix (`w u v = 0` on non-edges, `1 ≤ w u v ≤ s` on edges) that is
product-irregular: distinct vertices have distinct product degrees `pd_G`. -/
def IsProductIrregularLabeling {n : Nat} (G : SimpleGraph n) (s : Nat)
    (w : Fin n → Fin n → Nat) : Prop :=
  (∀ u v : Fin n, w u v = w v u) ∧
  (∀ u v : Fin n, G.adj u v = true → 1 ≤ w u v ∧ w u v ≤ s) ∧
  (∀ u v : Fin n, G.adj u v = false → w u v = 0) ∧
  (∀ u v : Fin n, u ≠ v → prodDeg G w u ≠ prodDeg G w v)

/-- The product irregularity strength `ps(G)` equals `s`: `G` admits a product-irregular
edge labeling with maximum label at most `s`, and admits none with maximum label `< s`. -/
def HasProductIrregularityStrength {n : Nat} (G : SimpleGraph n) (s : Nat) : Prop :=
  (∃ w : Fin n → Fin n → Nat, IsProductIrregularLabeling G s w) ∧
  (∀ s' : Nat, s' < s → ¬ ∃ w : Fin n → Fin n → Nat, IsProductIrregularLabeling G s' w)

/-- Canonical refutation target for Daniil Baldouski, "Product irregularity strength
of graphs with small clique cover number", *Art Discrete Appl. Math.* 5 (2022) #P1.04
(DOI 10.26493/2590-9770.1307.cb4; preprint arXiv:1806.10500v1), Problem 4.15:
for every order `N ≥ 9`, there exists a connected simple graph `G` of order `N`
(hence infinitely many pairwise non-isomorphic graphs) with exact vertex clique cover
number `4` and exact product irregularity strength `4` (exceeding `3`). -/
def TargetProp : Prop :=
  ∀ N : Nat, 9 ≤ N →
    ∃ G : SimpleGraph N,
      Connected G ∧
      CliqueCoverNumberEq G 4 ∧
      HasProductIrregularityStrength G 4

end BaldouskiProblem4_15
