import Mathlib.Data.Real.Basic

namespace WoW3GT8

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

/-- A finite simple graph is `r`-regular with `r > 0`. -/
def IsRegular {n : Nat} (G : FinGraph n) (r : Nat) : Prop :=
  0 < r ∧ ∀ v : Fin n, deg G v = r

/-- Canonical list of undirected edges of `G` (each edge `{u, v}` represented once with `u < v`). -/
def edgeList {n : Nat} (G : FinGraph n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))).filter
    (fun e => decide (e.1.val < e.2.val) && G.adj e.1 e.2)

/-- Line-graph adjacency: two distinct edges are adjacent in `L(G)` iff they share an endpoint. -/
def edgesShareVertex {n : Nat} (e1 e2 : Fin n × Fin n) : Bool :=
  decide (e1 ≠ e2) &&
    (decide (e1.1 = e2.1) || decide (e1.1 = e2.2) ||
     decide (e1.2 = e2.1) || decide (e1.2 = e2.2))

/-- `S` is an independent dominating set of the line graph `L(G)`. -/
def IsLineIndepDomSet {n : Nat} (G : FinGraph n) (S : Fin n × Fin n → Bool) : Prop :=
  (∀ e1 ∈ edgeList G, ∀ e2 ∈ edgeList G,
      S e1 = true → S e2 = true → edgesShareVertex e1 e2 = false) ∧
  (∀ e ∈ edgeList G,
      S e = true ∨ ∃ e' ∈ edgeList G, S e' = true ∧ edgesShareVertex e' e = true)

/-- `m` is the independent domination number `i(L(G))` of the line graph of `G`. -/
def IsLineIndepDomNumber {n : Nat} (G : FinGraph n) (m : Nat) : Prop :=
  (∃ S : Fin n × Fin n → Bool, IsLineIndepDomSet G S ∧ (edgeList G).countP S = m) ∧
  (∀ S : Fin n × Fin n → Bool, IsLineIndepDomSet G S → m ≤ (edgeList G).countP S)

/-- Sum of a list of real numbers. -/
def listSumReal : List ℝ → ℝ
  | [] => 0
  | x :: xs => x + listSumReal xs

/-- Standard inner product on `ℝ^n`. -/
def dotReal {n : Nat} (x y : Fin n → ℝ) : ℝ :=
  listSumReal ((List.finRange n).map (fun k => x k * y k))

/-- Action of the adjacency matrix `A(G)` on a real vector `x : Fin n → ℝ`. -/
def adjMul {n : Nat} (G : FinGraph n) (x : Fin n → ℝ) (u : Fin n) : ℝ :=
  listSumReal ((List.finRange n).map (fun k => if G.adj u k then x k else 0))

/-- `(v, lam)` is a complete orthogonal eigenbasis of `A(G)` over `ℝ`:
1. `n` pairwise orthogonal real vectors `v_0, ..., v_{n-1} : Fin n → ℝ`,
2. genuine positive squared norms `0 < ⟨v_i, v_i⟩`,
3. exact coordinate adjacency eigen-equations `A(G) v_i = lam_i v_i`, and
4. explicit completeness / resolution of the identity in `ℝ^n` so no eigenvalue multiplicity
   can be omitted (`x u = ∑_i (⟨x, v_i⟩ / ⟨v_i, v_i⟩) * v_i u`). -/
def IsRealEigenbasis {n : Nat} (G : FinGraph n) (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) : Prop :=
  (∀ i j : Fin n, i ≠ j → dotReal (v i) (v j) = 0) ∧
  (∀ i : Fin n, 0 < dotReal (v i) (v i)) ∧
  (∀ i u : Fin n, adjMul G (v i) u = lam i * v i u) ∧
  (∀ (x : Fin n → ℝ) (u : Fin n),
    x u = listSumReal ((List.finRange n).map (fun i =>
      (dotReal x (v i) / dotReal (v i) (v i)) * v i u)))

/-- Graph energy `E(G) = ∑_{i=0}^{n-1} |λ_i|`. -/
def graphEnergy {n : Nat} (lam : Fin n → ℝ) : ℝ :=
  listSumReal ((List.finRange n).map (fun i => |lam i|))

/-- Half-slack relaxation of WoW3 Conjecture GT.8 (`2 * (n - i(L(G))) ≤ E(G) + 1/2`),
which is implied by both the unrounded `GraphCalc` reading and the rounded-to-nearest-integer
`WoW3` / `TxGraffiti_APP` reading under every tie-breaking rule. -/
def ConjectureGT8HalfSlack : Prop :=
  ∀ (n r : Nat) (G : FinGraph n) (m : Nat) (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
    IsConnected G →
    IsRegular G r →
    IsLineIndepDomNumber G m →
    IsRealEigenbasis G v lam →
    (2 : ℝ) * ((n : ℝ) - (m : ℝ)) ≤ graphEnergy lam + (1 / 2 : ℝ)

/-- Unrounded `GraphCalc` reading of WoW3 Conjecture GT.8:
for every connected `r`-regular graph `G` (`r > 0`), `2 * (n - i(L(G))) ≤ E(G)`. -/
def ConjectureGT8Unrounded : Prop :=
  ∀ (n r : Nat) (G : FinGraph n) (m : Nat) (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
    IsConnected G →
    IsRegular G r →
    IsLineIndepDomNumber G m →
    IsRealEigenbasis G v lam →
    (2 : ℝ) * ((n : ℝ) - (m : ℝ)) ≤ graphEnergy lam

/-- Rounded-to-nearest-integer `WoW3` / `TxGraffiti_APP` reading of Conjecture GT.8:
for every connected `r`-regular graph `G` (`r > 0`) and every nearest integer `q` with
`|q - E(G)| ≤ 1/2`, `2 * (n - i(L(G))) ≤ q`. -/
def ConjectureGT8Rounded : Prop :=
  ∀ (n r : Nat) (G : FinGraph n) (m : Nat) (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) (q : Int),
    IsConnected G →
    IsRegular G r →
    IsLineIndepDomNumber G m →
    IsRealEigenbasis G v lam →
    |(q : ℝ) - graphEnergy lam| ≤ (1 / 2 : ℝ) →
    (2 : ℝ) * ((n : ℝ) - (m : ℝ)) ≤ (q : ℝ)

/-- Canonical refutation target for WoW3 Conjecture GT.8: simultaneously refutes the half-slack
relaxation, the exact unrounded `GraphCalc` reading, and the exact rounded-to-nearest-integer
`WoW3` / `TxGraffiti_APP` reading. -/
def TargetProp : Prop :=
  ¬ ConjectureGT8HalfSlack ∧ ¬ ConjectureGT8Unrounded ∧ ¬ ConjectureGT8Rounded

end WoW3GT8
