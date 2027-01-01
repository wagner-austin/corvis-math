namespace WoW3GT11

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

def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def degreeSeqDesc {n : Nat} (G : FinGraph n) : List Nat :=
  sortDesc ((List.finRange n).map (deg G))

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def topDegreeSum {n : Nat} (G : FinGraph n) (t : Nat) : Nat :=
  listSum ((degreeSeqDesc G).take t)

def KSlaterCond {n : Nat} (G : FinGraph n) (k t : Nat) : Prop :=
  0 < k ∧ t ≤ n ∧ n * k ≤ t * k + topDegreeSum G t

def IsKSlaterNumber {n : Nat} (G : FinGraph n) (k s : Nat) : Prop :=
  KSlaterCond G k s ∧ ∀ t : Nat, KSlaterCond G k t → s ≤ t

def IsSlaterNumber {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  IsKSlaterNumber G 1 k

def IsDominatingSet {n : Nat} (G : FinGraph n) (D : Fin n → Bool) : Prop :=
  ∀ v : Fin n, D v = true ∨ ∃ u : Fin n, D u = true ∧ G.adj u v = true

def cardSet {n : Nat} (D : Fin n → Bool) : Nat :=
  (List.finRange n).countP D

def IsDominationNumber {n : Nat} (G : FinGraph n) (g : Nat) : Prop :=
  (∃ D : Fin n → Bool, IsDominatingSet G D ∧ cardSet D = g) ∧
  (∀ D : Fin n → Bool, IsDominatingSet G D → g ≤ cardSet D)

def ConjectureGT11 : Prop :=
  ∀ (n : Nat) (G : FinGraph n) (g k s : Nat),
    IsConnected G →
    IsDominationNumber G g →
    IsSlaterNumber G k →
    IsKSlaterNumber G k s →
    g ≤ s

def TargetProp : Prop :=
  ¬ ConjectureGT11

end WoW3GT11
