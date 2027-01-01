namespace BrualdiSchroederRemark4_10

def IsPerm (n : Nat) (π : Fin n → Fin n) : Prop :=
  (∀ i j : Fin n, π i = π j → i = j) ∧ (∀ y : Fin n, ∃ x : Fin n, π x = y)

def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p =>
    (if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
    countFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

def MatchesMonomial (n : Nat) (e : Fin n → Nat) (π : Fin n → Fin n) : Prop :=
  IsPerm n π ∧
  ∀ r : Fin n, countFin n (fun i => decide ((i.val + r.val) % n = (π i).val)) = e r

def HasCoeff (n : Nat) (e : Fin n → Nat) (c : Nat) : Prop :=
  ∃ L : List (Fin n → Fin n),
    L.length = c ∧
    L.Nodup ∧
    (∀ π, MatchesMonomial n e π ↔ π ∈ L)

def IsTrinomial (n : Nat) (e : Fin n → Nat) : Prop :=
  countFin n (fun r => decide (0 < e r)) = 3

def IsBalancedExponents (n : Nat) (e : Fin n → Nat) : Prop :=
  ∀ r s : Fin n, 0 < e r → 0 < e s → e r ≤ e s + 1

def Remark4_10Conjecture : Prop :=
  ∀ n : Nat, 3 ≤ n →
    ∃ e_bal : Fin n → Nat, ∃ c_bal : Nat,
      IsTrinomial n e_bal ∧
      IsBalancedExponents n e_bal ∧
      HasCoeff n e_bal c_bal ∧
      0 < c_bal ∧
      ∀ e : Fin n → Nat, ∀ c : Nat,
        IsTrinomial n e → HasCoeff n e c → 0 < c → c ≤ c_bal

def TargetProp : Prop := ¬ Remark4_10Conjecture

end BrualdiSchroederRemark4_10
