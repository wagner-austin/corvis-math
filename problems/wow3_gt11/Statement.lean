namespace WoW3GT11

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ v : Fin n, adj v v = false

/-- Graph reachability (reflexive-transitive closure of adjacency). -/
inductive Reachable {n : Nat} (G : FinGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reachable G u u
  | step {u v w : Fin n} : G.adj u v = true → Reachable G v w → Reachable G u w

/-- A finite simple graph is connected iff it is nonempty and every pair of vertices is reachable. -/
def IsConnected {n : Nat} (G : FinGraph n) : Prop :=
  0 < n ∧ ∀ u v : Fin n, Reachable G u v

/-- Degree of vertex `v` in `G`. -/
def deg {n : Nat} (G : FinGraph n) (v : Fin n) : Nat :=
  (List.finRange n).countP (fun u => G.adj v u)

/-- Insert a natural number into a nonincreasing list. -/
def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

/-- Sort a list of natural numbers in nonincreasing order (`d₁ ≥ d₂ ≥ ... ≥ dₙ`). -/
def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

/-- Nonincreasing degree sequence of `G`. -/
def degreeSeqDesc {n : Nat} (G : FinGraph n) : List Nat :=
  sortDesc ((List.finRange n).map (deg G))

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Sum of the `t` largest vertex degrees of `G`. -/
def topDegreeSum {n : Nat} (G : FinGraph n) (t : Nat) : Nat :=
  listSum ((degreeSeqDesc G).take t)

/-- Sub-`k`-domination (`k`-Slater) threshold condition:
`t + (1 / k) * ∑_{i=1}^t d_i ≥ n`, cleared of the positive integer denominator `k`
as `n * k ≤ t * k + ∑_{i=1}^t d_i` (exact equivalence for `k ≥ 1`). -/
def KSlaterCond {n : Nat} (G : FinGraph n) (k t : Nat) : Prop :=
  0 < k ∧ t ≤ n ∧ n * k ≤ t * k + topDegreeSum G t

/-- `s` is the `k`-Slater (sub-`k`-domination) number `sl_k(G)` of `G`:
the smallest `t` satisfying `t + (1 / k) * ∑_{i=1}^t d_i ≥ n`. -/
def IsKSlaterNumber {n : Nat} (G : FinGraph n) (k s : Nat) : Prop :=
  KSlaterCond G k s ∧ ∀ t : Nat, KSlaterCond G k t → s ≤ t

/-- `k` is the Slater (sub-domination) number `sl(G) = sl₁(G)` of `G`. -/
def IsSlaterNumber {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  IsKSlaterNumber G 1 k

/-- A Boolean indicator `D : Fin n → Bool` is a dominating set of `G` iff every vertex is in `D`
or adjacent to a vertex in `D`. -/
def IsDominatingSet {n : Nat} (G : FinGraph n) (D : Fin n → Bool) : Prop :=
  ∀ v : Fin n, D v = true ∨ ∃ u : Fin n, D u = true ∧ G.adj u v = true

/-- Cardinality of a subset of `Fin n` given by a Boolean indicator. -/
def cardSet {n : Nat} (D : Fin n → Bool) : Nat :=
  (List.finRange n).countP D

/-- `g` is the domination number `γ(G)` of `G`: the minimum cardinality of a dominating set. -/
def IsDominationNumber {n : Nat} (G : FinGraph n) (g : Nat) : Prop :=
  (∃ D : Fin n → Bool, IsDominatingSet G D ∧ cardSet D = g) ∧
  (∀ D : Fin n → Bool, IsDominatingSet G D → g ≤ cardSet D)

/-- Written on the Wall III (WoW3) Conjecture GT.11 (Randy Davila, TxGraffiti):
for every connected finite simple graph `G` with `k = sl(G)`, `γ(G) ≤ sl_k(G)`. -/
def ConjectureGT11 : Prop :=
  ∀ (n : Nat) (G : FinGraph n) (g k s : Nat),
    IsConnected G →
    IsDominationNumber G g →
    IsSlaterNumber G k →
    IsKSlaterNumber G k s →
    g ≤ s

/-- Canonical refutation target for WoW3 Conjecture GT.11. -/
def TargetProp : Prop :=
  ¬ ConjectureGT11

end WoW3GT11
