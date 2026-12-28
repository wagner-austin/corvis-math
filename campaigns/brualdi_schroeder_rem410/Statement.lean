namespace BrualdiSchroederRemark4_10

/-- A bijection on `Fin n`. -/
def IsPerm (n : Nat) (π : Fin n → Fin n) : Prop :=
  (∀ i j : Fin n, π i = π j → i = j) ∧ (∀ y : Fin n, ∃ x : Fin n, π x = y)

/-- Number of indices in `Fin n` satisfying Boolean predicate `p`. -/
def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
    (if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
    countFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- A permutation `π : Fin n → Fin n` contributes to the monomial
`∏_{r : Fin n} x_r^{e r}` in the permanent of the `n × n` circulant matrix
`C(x_0, x_1, ..., x_{n-1})` (Brualdi & Schroeder, ADAM 2018, eq. (3.4) and
Theorem 3.2, p. 7) iff for every `r : Fin n`, the number of rows `i : Fin n`
with `(i + r) ≡ π(i) (mod n)` equals `e r`. -/
def MatchesMonomial (n : Nat) (e : Fin n → Nat) (π : Fin n → Fin n) : Prop :=
  IsPerm n π ∧
  ∀ r : Fin n, countFin n (fun i => decide ((i.val + r.val) % n = (π i).val)) = e r

/-- The exact coefficient of the monomial `∏_{r : Fin n} x_r^{e r}` in
`per(C(x_0, ..., x_{n-1}))` equals `c`. -/
def HasCoeff (n : Nat) (e : Fin n → Nat) (c : Nat) : Prop :=
  ∃ L : List (Fin n → Fin n),
    L.length = c ∧
    L.Nodup ∧
    (∀ π, MatchesMonomial n e π ↔ π ∈ L)

/-- Monomial exponent vector `e` is a trinomial (has exactly three nonzero exponents). -/
def IsTrinomial (n : Nat) (e : Fin n → Nat) : Prop :=
  countFin n (fun r => decide (0 < e r)) = 3

/-- The positive exponents of `e` are as equal as possible (any two nonzero
exponents differ by at most `1`). -/
def IsBalancedExponents (n : Nat) (e : Fin n → Nat) : Prop :=
  ∀ r s : Fin n, 0 < e r → 0 < e s → e r ≤ e s + 1

/-- Weak (existential) reading of the trinomial maximum-coefficient conjecture in
Brualdi & Schroeder, "Circulant matrices and mathematical juggling",
*The Art of Discrete and Applied Mathematics* 1 (2018) #P2.01, Remark 4.10, p. 15:
for every `n ≥ 3`, some occurring trinomial with exponents as equal as possible
achieves a coefficient at least as large as every occurring trinomial in
`per(C(x_0, ..., x_{n-1}))`. -/
def Remark4_10Conjecture : Prop :=
  ∀ n : Nat, 3 ≤ n →
    ∃ e_bal : Fin n → Nat, ∃ c_bal : Nat,
      IsTrinomial n e_bal ∧
      IsBalancedExponents n e_bal ∧
      HasCoeff n e_bal c_bal ∧
      0 < c_bal ∧
      ∀ e : Fin n → Nat, ∀ c : Nat,
        IsTrinomial n e → HasCoeff n e c → 0 < c → c ≤ c_bal

/-- Canonical refutation target: `Remark4_10Conjecture` is false. -/
def TargetProp : Prop := ¬ Remark4_10Conjecture

end BrualdiSchroederRemark4_10
