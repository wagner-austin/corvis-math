import Mathlib.Data.Real.Basic

namespace WoW3GT8

structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ v : Fin n, adj v v = false

inductive Reachable {n : Nat} (G : FinGraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : Reachable G u u
  | step {u v w : Fin n} : G.adj u v = true → Reachable G v w → Reachable G u w

def IsConnected {n : Nat} (G : FinGraph n) : Prop :=
  0 < n ∧ ∀ u v : Fin n, Reachable G u v

def deg {n : Nat} (G : FinGraph n) (v : Fin n) : Nat :=
  (List.finRange n).countP (fun u => G.adj v u)

def IsRegular {n : Nat} (G : FinGraph n) (r : Nat) : Prop :=
  0 < r ∧ ∀ v : Fin n, deg G v = r

def edgeList {n : Nat} (G : FinGraph n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))).filter
    (fun e => decide (e.1.val < e.2.val) && G.adj e.1 e.2)

def edgesShareVertex {n : Nat} (e1 e2 : Fin n × Fin n) : Bool :=
  decide (e1 ≠ e2) &&
    (decide (e1.1 = e2.1) || decide (e1.1 = e2.2) ||
     decide (e1.2 = e2.1) || decide (e1.2 = e2.2))

def IsLineIndepDomSet {n : Nat} (G : FinGraph n) (S : Fin n × Fin n → Bool) : Prop :=
  (∀ e1 ∈ edgeList G, ∀ e2 ∈ edgeList G,
      S e1 = true → S e2 = true → edgesShareVertex e1 e2 = false) ∧
  (∀ e ∈ edgeList G,
      S e = true ∨ ∃ e' ∈ edgeList G, S e' = true ∧ edgesShareVertex e' e = true)

def IsLineIndepDomNumber {n : Nat} (G : FinGraph n) (m : Nat) : Prop :=
  (∃ S : Fin n × Fin n → Bool, IsLineIndepDomSet G S ∧ (edgeList G).countP S = m) ∧
  (∀ S : Fin n × Fin n → Bool, IsLineIndepDomSet G S → m ≤ (edgeList G).countP S)

def listSumReal : List ℝ → ℝ
  | [] => 0
  | x :: xs => x + listSumReal xs

def dotReal {n : Nat} (x y : Fin n → ℝ) : ℝ :=
  listSumReal ((List.finRange n).map (fun k => x k * y k))

def adjMul {n : Nat} (G : FinGraph n) (x : Fin n → ℝ) (u : Fin n) : ℝ :=
  listSumReal ((List.finRange n).map (fun k => if G.adj u k then x k else 0))

def IsRealEigenbasis {n : Nat} (G : FinGraph n) (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) : Prop :=
  (∀ i j : Fin n, i ≠ j → dotReal (v i) (v j) = 0) ∧
  (∀ i : Fin n, 0 < dotReal (v i) (v i)) ∧
  (∀ i u : Fin n, adjMul G (v i) u = lam i * v i u) ∧
  (∀ (x : Fin n → ℝ) (u : Fin n),
    x u = listSumReal ((List.finRange n).map (fun i =>
      (dotReal x (v i) / dotReal (v i) (v i)) * v i u)))

def graphEnergy {n : Nat} (lam : Fin n → ℝ) : ℝ :=
  listSumReal ((List.finRange n).map (fun i => |lam i|))

def ConjectureGT8HalfSlack : Prop :=
  ∀ (n r : Nat) (G : FinGraph n) (m : Nat) (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
    IsConnected G →
    IsRegular G r →
    IsLineIndepDomNumber G m →
    IsRealEigenbasis G v lam →
    (2 : ℝ) * ((n : ℝ) - (m : ℝ)) ≤ graphEnergy lam + (1 / 2 : ℝ)

def ConjectureGT8Unrounded : Prop :=
  ∀ (n r : Nat) (G : FinGraph n) (m : Nat) (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
    IsConnected G →
    IsRegular G r →
    IsLineIndepDomNumber G m →
    IsRealEigenbasis G v lam →
    (2 : ℝ) * ((n : ℝ) - (m : ℝ)) ≤ graphEnergy lam

def ConjectureGT8Rounded : Prop :=
  ∀ (n r : Nat) (G : FinGraph n) (m : Nat) (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) (q : Int),
    IsConnected G →
    IsRegular G r →
    IsLineIndepDomNumber G m →
    IsRealEigenbasis G v lam →
    |(q : ℝ) - graphEnergy lam| ≤ (1 / 2 : ℝ) →
    (2 : ℝ) * ((n : ℝ) - (m : ℝ)) ≤ (q : ℝ)

def TargetProp : Prop :=
  ¬ ConjectureGT8HalfSlack ∧ ¬ ConjectureGT8Unrounded ∧ ¬ ConjectureGT8Rounded

end WoW3GT8
