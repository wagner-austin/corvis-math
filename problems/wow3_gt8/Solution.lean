import problems.wow3_gt8.Statement
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace WoW3GT8

/-!
# Complete Formal Disproof of Written on the Wall III (WoW3) Conjecture GT.8

We prove `target_proof : TargetProp`, simultaneously refuting:
1. `ConjectureGT8HalfSlack` (`2 * (n - i(L(G))) ≤ E(G) + 1/2`),
2. `ConjectureGT8Unrounded` (`2 * (n - i(L(G))) ≤ E(G)`), and
3. `ConjectureGT8Rounded` (`|q - E(G)| ≤ 1/2 → 2 * (n - i(L(G))) ≤ q`),

via the connected 2-regular 12-cycle `C₁₂`:
- `i(L(C₁₂)) = 4` (proved via a 4-block disjoint closed-neighborhood partition of `edgeList cycle12`),
- Complete orthogonal real eigenbasis of `A(C₁₂)` in `ℤ[√3]` (including explicit resolution of the
  identity `x u = ∑_i (⟨x, v_i⟩ / ⟨v_i, v_i⟩) * v_i u`) giving exact spectrum
  `{2, -2, 0, 0, 1, 1, -1, -1, √3, √3, -√3, -√3}`,
- Exact graph energy `E(C₁₂) = 8 + 4√3` with nearest integer `q = 15` (`|15 - E(C₁₂)| ≤ 1/2`) and
  `E(C₁₂) + 1/2 < 16 = 2 * (12 - 4)`.
-/

/-! ## Section 1: Checked Rounding & Unrounded Bridge Lemmas -/

/-- Any integer `q` with `|q - E| ≤ 1/2` and `B ≤ q` satisfies the half-slack bound `B ≤ E + 1/2`. -/
theorem rounded_implies_halfSlack_bound (B E : ℝ) (q : Int)
    (hround : |(q : ℝ) - E| ≤ (1 / 2 : ℝ)) (hB : B ≤ (q : ℝ)) :
    B ≤ E + (1 / 2 : ℝ) := by
  have h1 : (q : ℝ) - E ≤ (1 / 2 : ℝ) := (abs_le.mp hround).2
  linarith

/-- Any unrounded bound `B ≤ E` implies the half-slack bound `B ≤ E + 1/2`. -/
theorem unrounded_implies_halfSlack_bound (B E : ℝ) (hB : B ≤ E) :
    B ≤ E + (1 / 2 : ℝ) := by
  linarith

/-! ## Section 2: The 12-Cycle `C₁₂` -/

def cycle12Adj (u v : Fin 12) : Bool :=
  decide ((u.val + 1) % 12 = v.val ∨ (v.val + 1) % 12 = u.val)

def cycle12 : FinGraph 12 where
  adj := cycle12Adj
  symm := by decide
  loopless := by decide

private theorem cycle12_step_adj (u : Fin 12) :
    cycle12.adj u ⟨(u.val + 1) % 12, Nat.mod_lt _ (by omega)⟩ = true := by
  simp [cycle12, cycle12Adj]

private theorem cycle12_reach_add (k : Nat) (u : Fin 12) :
    Reachable cycle12 u ⟨(u.val + k) % 12, Nat.mod_lt _ (by omega)⟩ := by
  induction k generalizing u with
  | zero =>
    have hEq : (⟨(u.val + 0) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = u := by
      apply Fin.ext
      dsimp
      exact Nat.mod_eq_of_lt u.isLt
    rw [hEq]
    exact Reachable.refl u
  | succ k ih =>
    let u' : Fin 12 := ⟨(u.val + 1) % 12, Nat.mod_lt _ (by omega)⟩
    have hadj : cycle12.adj u u' = true := cycle12_step_adj u
    have hnext := ih u'
    have hEq : (⟨(u'.val + k) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) =
        ⟨(u.val + (k + 1)) % 12, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      dsimp [u']
      have : ((u.val + 1) % 12 + k) % 12 = (u.val + 1 + k) % 12 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [this]
      congr 1
      omega
    rw [hEq] at hnext
    exact Reachable.step hadj hnext

private theorem cycle12_connected : IsConnected cycle12 := by
  refine ⟨by omega, ?_⟩
  intro u v
  have hreach := cycle12_reach_add ((v.val + 12 - u.val) % 12) u
  have hEq : (⟨(u.val + (v.val + 12 - u.val) % 12) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = v := by
    apply Fin.ext
    dsimp
    have hu : u.val < 12 := u.isLt
    have hv : v.val < 12 := v.isLt
    omega
  rw [hEq] at hreach
  exact hreach

private theorem cycle12_regular : IsRegular cycle12 2 := by
  refine ⟨by omega, ?_⟩
  decide

/-! ## Section 3: Exact Line-Graph Independent Domination Number `i(L(C₁₂)) = 4` -/

private def c12Edges : List (Fin 12 × Fin 12) :=
  [(0, 1), (0, 11), (1, 2), (2, 3), (3, 4), (4, 5),
   (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11)]

private theorem edgeList_cycle12 : edgeList cycle12 = c12Edges := by
  decide

private def c12Witness (e : Fin 12 × Fin 12) : Bool :=
  decide (e = (0, 1) ∨ e = (3, 4) ∨ e = (6, 7) ∨ e = (9, 10))

private theorem c12Witness_valid :
    IsLineIndepDomSet cycle12 c12Witness ∧ (edgeList cycle12).countP c12Witness = 4 := by
  unfold IsLineIndepDomSet
  rw [edgeList_cycle12]
  refine ⟨⟨?_, ?_⟩, by decide⟩
  · have hall : c12Edges.all (fun e1 =>
        c12Edges.all (fun e2 =>
          !c12Witness e1 || !c12Witness e2 || !edgesShareVertex e1 e2)) = true := by decide
    intro e1 he1 e2 he2 h1 h2
    have h := List.all_eq_true.mp (List.all_eq_true.mp hall e1 he1) e2 he2
    simp [h1, h2] at h
    exact h
  · have hall : c12Edges.all (fun e =>
        c12Witness e || c12Edges.any (fun e' => c12Witness e' && edgesShareVertex e' e)) = true := by decide
    intro e he
    have h := List.all_eq_true.mp hall e he
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact Or.inl h1
    · rcases List.any_eq_true.mp h2 with ⟨e', he', hcond⟩
      rcases Bool.and_eq_true_iff.mp hcond with ⟨hw, hsh⟩
      exact Or.inr ⟨e', he', hw, hsh⟩

private theorem cycle12_edge_dom_block
    (S : Fin 12 × Fin 12 → Bool)
    (hdom : ∀ e ∈ c12Edges, S e = true ∨ ∃ e' ∈ c12Edges, S e' = true ∧ edgesShareVertex e' e = true)
    (e0 a b : Fin 12 × Fin 12)
    (he0 : e0 ∈ c12Edges)
    (hnbr : c12Edges.all (fun e' => !edgesShareVertex e' e0 || decide (e' = a ∨ e' = b)) = true) :
    S e0 = true ∨ S a = true ∨ S b = true := by
  rcases hdom e0 he0 with h0 | ⟨e', he'mem, hSe', hsh⟩
  · exact Or.inl h0
  · have h := List.all_eq_true.mp hnbr e' he'mem
    simp [hsh] at h
    rcases h with rfl | rfl
    · exact Or.inr (Or.inl hSe')
    · exact Or.inr (Or.inr hSe')

private theorem cycle12_lineIndepDom : IsLineIndepDomNumber cycle12 4 := by
  refine ⟨⟨c12Witness, c12Witness_valid.1, c12Witness_valid.2⟩, ?_⟩
  intro S hS
  unfold IsLineIndepDomSet at hS
  rw [edgeList_cycle12] at hS ⊢
  have hdom := hS.2
  have hb0 : S (0, 1) = true ∨ S (0, 11) = true ∨ S (1, 2) = true :=
    cycle12_edge_dom_block S hdom (0, 1) (0, 11) (1, 2) (by decide) (by decide)
  have hb1 : S (3, 4) = true ∨ S (2, 3) = true ∨ S (4, 5) = true :=
    cycle12_edge_dom_block S hdom (3, 4) (2, 3) (4, 5) (by decide) (by decide)
  have hb2 : S (6, 7) = true ∨ S (5, 6) = true ∨ S (7, 8) = true :=
    cycle12_edge_dom_block S hdom (6, 7) (5, 6) (7, 8) (by decide) (by decide)
  have hb3 : S (9, 10) = true ∨ S (8, 9) = true ∨ S (10, 11) = true :=
    cycle12_edge_dom_block S hdom (9, 10) (8, 9) (10, 11) (by decide) (by decide)
  simp only [c12Edges, List.countP_cons, List.countP_nil]
  have h01 : 1 ≤ (if S (0, 1) = true then 1 else 0) +
      (if S (0, 11) = true then 1 else 0) + (if S (1, 2) = true then 1 else 0) := by
    rcases hb0 with h | h | h <;> simp [h] <;> omega
  have h34 : 1 ≤ (if S (2, 3) = true then 1 else 0) +
      (if S (3, 4) = true then 1 else 0) + (if S (4, 5) = true then 1 else 0) := by
    rcases hb1 with h | h | h <;> simp [h] <;> omega
  have h67 : 1 ≤ (if S (5, 6) = true then 1 else 0) +
      (if S (6, 7) = true then 1 else 0) + (if S (7, 8) = true then 1 else 0) := by
    rcases hb2 with h | h | h <;> simp [h] <;> omega
  have h910 : 1 ≤ (if S (8, 9) = true then 1 else 0) +
      (if S (9, 10) = true then 1 else 0) + (if S (10, 11) = true then 1 else 0) := by
    rcases hb3 with h | h | h <;> simp [h] <;> omega
  omega

/-! ## Section 4: Exact `ℤ[√3]` Arithmetic & Complete Orthogonal Eigenbasis of `A(C₁₂)` -/

/-- Element `a + b * √3 ∈ ℤ[√3] ⊂ ℝ`. -/
private abbrev Z3 := Int × Int

private def addZ3 (x y : Z3) : Z3 := (x.1 + y.1, x.2 + y.2)

private def mulZ3 (x y : Z3) : Z3 := (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private def scaleZ3 (c : Int) (x : Z3) : Z3 := (c * x.1, c * x.2)

private def sumZ3 : List Z3 → Z3
  | [] => (0, 0)
  | x :: xs => addZ3 x (sumZ3 xs)

private def dotZ3 (x y : Fin 12 → Z3) : Z3 :=
  sumZ3 ((List.finRange 12).map (fun k => mulZ3 (x k) (y k)))

private def adjMulZ3 (x : Fin 12 → Z3) (u : Fin 12) : Z3 :=
  sumZ3 ((List.finRange 12).map (fun k => if cycle12.adj u k then x k else (0, 0)))

private noncomputable def evalZ3 (x : Z3) : ℝ :=
  (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 3

private theorem evalZ3_zero : evalZ3 (0, 0) = 0 := by
  simp [evalZ3]

private theorem evalZ3_add (x y : Z3) :
    evalZ3 (addZ3 x y) = evalZ3 x + evalZ3 y := by
  simp only [evalZ3, addZ3, Int.cast_add]
  ring

private theorem evalZ3_scale (c : Int) (x : Z3) :
    evalZ3 (scaleZ3 c x) = (c : ℝ) * evalZ3 x := by
  simp only [evalZ3, scaleZ3, Int.cast_mul]
  ring

private theorem evalZ3_mul (x y : Z3) :
    evalZ3 (mulZ3 x y) = evalZ3 x * evalZ3 y := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  simp only [evalZ3, mulZ3, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  calc
    (x.1 : ℝ) * y.1 + 3 * x.2 * y.2 + ((x.1 : ℝ) * y.2 + x.2 * y.1) * Real.sqrt 3
      = (x.1 : ℝ) * y.1 + (Real.sqrt 3 * Real.sqrt 3) * x.2 * y.2 +
          ((x.1 : ℝ) * y.2 + x.2 * y.1) * Real.sqrt 3 := by rw [hsq]
    _ = ((x.1 : ℝ) + x.2 * Real.sqrt 3) * ((y.1 : ℝ) + y.2 * Real.sqrt 3) := by ring

private theorem evalZ3_sum (L : List Z3) :
    evalZ3 (sumZ3 L) = listSumReal (L.map evalZ3) := by
  induction L with
  | nil => exact evalZ3_zero
  | cons a t ih =>
    simp only [sumZ3, List.map_cons, listSumReal, evalZ3_add, ih]

private theorem dotReal_evalZ3 (x y : Fin 12 → Z3) :
    dotReal (fun k => evalZ3 (x k)) (fun k => evalZ3 (y k)) = evalZ3 (dotZ3 x y) := by
  unfold dotReal dotZ3
  rw [evalZ3_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  exact (evalZ3_mul (x k) (y k)).symm

private theorem adjMul_evalZ3 (x : Fin 12 → Z3) (u : Fin 12) :
    adjMul cycle12 (fun k => evalZ3 (x k)) u = evalZ3 (adjMulZ3 x u) := by
  unfold adjMul adjMulZ3
  rw [evalZ3_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  cases hadj : cycle12.adj u k <;> simp [hadj, evalZ3_zero]

private theorem listSumReal_add {α : Type} (L : List α) (f g : α → ℝ) :
    listSumReal (L.map (fun a => f a + g a)) =
      listSumReal (L.map f) + listSumReal (L.map g) := by
  induction L with
  | nil => simp [listSumReal]
  | cons a t ih =>
    simp only [List.map_cons, listSumReal, ih]
    ring

private theorem listSumReal_mul_right {α : Type} (L : List α) (f : α → ℝ) (c : ℝ) :
    listSumReal (L.map (fun a => f a * c)) = listSumReal (L.map f) * c := by
  induction L with
  | nil => simp [listSumReal]
  | cons a t ih =>
    simp only [List.map_cons, listSumReal, ih]
    ring

private theorem listSumReal_mul_left {α : Type} (L : List α) (c : ℝ) (f : α → ℝ) :
    listSumReal (L.map (fun a => c * f a)) = c * listSumReal (L.map f) := by
  induction L with
  | nil => simp [listSumReal]
  | cons a t ih =>
    simp only [List.map_cons, listSumReal, ih]
    ring

private theorem listSumReal_swap {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → ℝ) :
    listSumReal (L1.map (fun a => listSumReal (L2.map (fun b => f a b)))) =
      listSumReal (L2.map (fun b => listSumReal (L1.map (fun a => f a b)))) := by
  induction L1 with
  | nil =>
    simp only [List.map_nil, listSumReal]
    induction L2 with
    | nil => rfl
    | cons b t2 ih2 =>
      simp only [List.map_cons, listSumReal, zero_add]
      exact ih2
  | cons a t1 ih1 =>
    simp only [List.map_cons, listSumReal, ih1, listSumReal_add]

private theorem listSumReal_kronecker (x : Fin 12 → ℝ) (u : Fin 12) :
    listSumReal ((List.finRange 12).map (fun w => x w * if u = w then (1 : ℝ) else 0)) = x u := by
  have hfin : List.finRange 12 =
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
       ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩,
       ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩] := by decide
  rw [hfin]
  rcases u with ⟨u, hu⟩
  match u, hu with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
  | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ => simp [listSumReal]

/-- The 12 eigenvalues of `A(C₁₂)` encoded in `ℤ[√3]`:
`2, -2, 0, 0, 1, 1, -1, -1, √3, √3, -√3, -√3`. -/
private def valsZ3 : Fin 12 → Z3
  | ⟨0, _⟩ => (2, 0)
  | ⟨1, _⟩ => (-2, 0)
  | ⟨2, _⟩ => (0, 0)
  | ⟨3, _⟩ => (0, 0)
  | ⟨4, _⟩ => (1, 0)
  | ⟨5, _⟩ => (1, 0)
  | ⟨6, _⟩ => (-1, 0)
  | ⟨7, _⟩ => (-1, 0)
  | ⟨8, _⟩ => (0, 1)
  | ⟨9, _⟩ => (0, 1)
  | ⟨10, _⟩ => (0, -1)
  | ⟨11, _⟩ => (0, -1)

/-- Explicit pairwise orthogonal nonzero eigenvectors of `A(C₁₂)` in `ℤ[√3]¹²`. -/
private def vecsZ3 (i k : Fin 12) : Z3 :=
  match i.val with
  | 0 => (1, 0)
  | 1 => if k.val % 2 = 0 then (1, 0) else (-1, 0)
  | 2 => match k.val % 4 with | 0 => (1, 0) | 2 => (-1, 0) | _ => (0, 0)
  | 3 => match k.val % 4 with | 1 => (1, 0) | 3 => (-1, 0) | _ => (0, 0)
  | 4 => match k.val % 6 with | 0 => (2, 0) | 1 => (1, 0) | 2 => (-1, 0) | 3 => (-2, 0) | 4 => (-1, 0) | _ => (1, 0)
  | 5 => match k.val % 6 with | 1 => (1, 0) | 2 => (1, 0) | 4 => (-1, 0) | 5 => (-1, 0) | _ => (0, 0)
  | 6 => match k.val % 3 with | 0 => (2, 0) | _ => (-1, 0)
  | 7 => match k.val % 3 with | 1 => (1, 0) | 2 => (-1, 0) | _ => (0, 0)
  | 8 => match k.val with
         | 0 => (2, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (0, 0) | 4 => (-1, 0) | 5 => (0, -1)
         | 6 => (-2, 0) | 7 => (0, -1) | 8 => (-1, 0) | 9 => (0, 0) | 10 => (1, 0) | _ => (0, 1)
  | 9 => match k.val with
         | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (2, 0) | 4 => (0, 1) | 5 => (1, 0)
         | 6 => (0, 0) | 7 => (-1, 0) | 8 => (0, -1) | 9 => (-2, 0) | 10 => (0, -1) | _ => (-1, 0)
  | 10 => match k.val with
         | 0 => (2, 0) | 1 => (0, -1) | 2 => (1, 0) | 3 => (0, 0) | 4 => (-1, 0) | 5 => (0, 1)
         | 6 => (-2, 0) | 7 => (0, 1) | 8 => (-1, 0) | 9 => (0, 0) | 10 => (1, 0) | _ => (0, -1)
  | _ => match k.val with
         | 0 => (0, 0) | 1 => (-1, 0) | 2 => (0, 1) | 3 => (-2, 0) | 4 => (0, 1) | 5 => (-1, 0)
         | 6 => (0, 0) | 7 => (1, 0) | 8 => (0, -1) | 9 => (2, 0) | 10 => (0, -1) | _ => (1, 0)

/-- Exact integer weights `24 / ‖v_i‖²` (every `‖v_i‖² ∈ {6, 8, 12, 24}` divides 24). -/
private def weightZ3 (i : Fin 12) : Int :=
  match i.val with
  | 0 => 2 | 1 => 2 | 2 => 4 | 3 => 4
  | 4 => 1 | 5 => 3 | 6 => 1 | 7 => 3
  | _ => 1

private theorem vecsZ3_orth :
    ∀ i j : Fin 12, i ≠ j → dotZ3 (vecsZ3 i) (vecsZ3 j) = (0, 0) := by
  decide

private theorem vecsZ3_norm_pos :
    ∀ i : Fin 12, 0 < (dotZ3 (vecsZ3 i) (vecsZ3 i)).1 ∧ (dotZ3 (vecsZ3 i) (vecsZ3 i)).2 = 0 := by
  decide

private theorem vecsZ3_norm_weight :
    ∀ i : Fin 12, (dotZ3 (vecsZ3 i) (vecsZ3 i)).1 * weightZ3 i = 24 := by
  decide

private theorem vecsZ3_eig :
    ∀ i u : Fin 12, adjMulZ3 (vecsZ3 i) u = mulZ3 (valsZ3 i) (vecsZ3 i u) := by
  decide

private theorem vecsZ3_completeness :
    ∀ u w : Fin 12,
      sumZ3 ((List.finRange 12).map (fun i =>
        scaleZ3 (weightZ3 i) (mulZ3 (vecsZ3 i w) (vecsZ3 i u)))) =
      if u = w then (24, 0) else (0, 0) := by
  decide

private noncomputable def c12Vecs (i k : Fin 12) : ℝ := evalZ3 (vecsZ3 i k)

private noncomputable def c12Vals (i : Fin 12) : ℝ := evalZ3 (valsZ3 i)

private theorem c12Vecs_inv_norm (i : Fin 12) :
    (dotReal (c12Vecs i) (c12Vecs i))⁻¹ = (weightZ3 i : ℝ) / (24 : ℝ) := by
  change (dotReal (fun k => evalZ3 (vecsZ3 i k)) (fun k => evalZ3 (vecsZ3 i k)))⁻¹ = _
  rw [dotReal_evalZ3]
  rcases vecsZ3_norm_pos i with ⟨hpos, hzero⟩
  have hw := vecsZ3_norm_weight i
  simp only [evalZ3, hzero, Int.cast_zero, zero_mul, add_zero]
  have hne : ((dotZ3 (vecsZ3 i) (vecsZ3 i)).1 : ℝ) ≠ 0 := by
    exact ne_of_gt (Int.cast_pos.mpr hpos)
  have hmul : ((dotZ3 (vecsZ3 i) (vecsZ3 i)).1 : ℝ) * (weightZ3 i : ℝ) = (24 : ℝ) := by
    exact_mod_cast hw
  rw [eq_div_iff (by norm_num : (24 : ℝ) ≠ 0)]
  apply mul_left_cancel₀ hne
  calc
    ((dotZ3 (vecsZ3 i) (vecsZ3 i)).1 : ℝ) * (((dotZ3 (vecsZ3 i) (vecsZ3 i)).1 : ℝ)⁻¹ * 24)
      = 24 := by field_simp [hne]
    _ = ((dotZ3 (vecsZ3 i) (vecsZ3 i)).1 : ℝ) * (weightZ3 i : ℝ) := hmul.symm

private theorem cycle12_eigenbasis : IsRealEigenbasis cycle12 c12Vecs c12Vals := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    change dotReal (fun k => evalZ3 (vecsZ3 i k)) (fun k => evalZ3 (vecsZ3 j k)) = 0
    rw [dotReal_evalZ3, vecsZ3_orth i j hij, evalZ3_zero]
  · intro i
    change 0 < dotReal (fun k => evalZ3 (vecsZ3 i k)) (fun k => evalZ3 (vecsZ3 i k))
    rw [dotReal_evalZ3]
    rcases vecsZ3_norm_pos i with ⟨hpos, hzero⟩
    simp only [evalZ3, hzero, Int.cast_zero, zero_mul, add_zero]
    exact Int.cast_pos.mpr hpos
  · intro i u
    change adjMul cycle12 (fun k => evalZ3 (vecsZ3 i k)) u =
      evalZ3 (valsZ3 i) * evalZ3 (vecsZ3 i u)
    rw [adjMul_evalZ3, vecsZ3_eig i u, evalZ3_mul]
  · intro x u
    -- Expand `dotReal x (c12Vecs i)` and swap the two finite sums over `Fin 12`.
    have hstep1 :
        listSumReal ((List.finRange 12).map (fun i =>
          (dotReal x (c12Vecs i) / dotReal (c12Vecs i) (c12Vecs i)) * c12Vecs i u)) =
        listSumReal ((List.finRange 12).map (fun i =>
          listSumReal ((List.finRange 12).map (fun w =>
            x w * ((c12Vecs i w * c12Vecs i u) * ((weightZ3 i : ℝ) / 24)))))) := by
      congr 1
      apply List.map_congr_left
      intro i _
      rw [div_eq_mul_inv, c12Vecs_inv_norm i]
      unfold dotReal
      rw [mul_assoc, ← listSumReal_mul_right]
      congr 1
      apply List.map_congr_left
      intro w _
      ring
    rw [hstep1, listSumReal_swap]
    have hinner : ∀ w : Fin 12,
        listSumReal ((List.finRange 12).map (fun i =>
          x w * ((c12Vecs i w * c12Vecs i u) * ((weightZ3 i : ℝ) / 24)))) =
        x w * (if u = w then (1 : ℝ) else 0) := by
      intro w
      rw [listSumReal_mul_left]
      congr 1
      have hfactor :
          listSumReal ((List.finRange 12).map (fun i =>
            (c12Vecs i w * c12Vecs i u) * ((weightZ3 i : ℝ) / 24))) =
          listSumReal ((List.finRange 12).map (fun i =>
            evalZ3 (scaleZ3 (weightZ3 i) (mulZ3 (vecsZ3 i w) (vecsZ3 i u))))) * (24 : ℝ)⁻¹ := by
        rw [← listSumReal_mul_right]
        congr 1
        apply List.map_congr_left
        intro i _
        rw [evalZ3_scale, evalZ3_mul]
        unfold c12Vecs
        ring
      have hsum := evalZ3_sum ((List.finRange 12).map (fun i =>
        scaleZ3 (weightZ3 i) (mulZ3 (vecsZ3 i w) (vecsZ3 i u))))
      rw [List.map_map] at hsum
      rw [hfactor]
      change listSumReal ((List.finRange 12).map (evalZ3 ∘ fun i =>
        scaleZ3 (weightZ3 i) (mulZ3 (vecsZ3 i w) (vecsZ3 i u)))) * (24 : ℝ)⁻¹ = _
      rw [← hsum, vecsZ3_completeness u w]
      by_cases huw : u = w <;> simp [huw, evalZ3]
    have hmap :
        (List.finRange 12).map (fun w =>
          listSumReal ((List.finRange 12).map (fun i =>
            x w * ((c12Vecs i w * c12Vecs i u) * ((weightZ3 i : ℝ) / 24))))) =
        (List.finRange 12).map (fun w => x w * if u = w then (1 : ℝ) else 0) := by
      apply List.map_congr_left
      intro w _
      exact hinner w
    rw [hmap, listSumReal_kronecker]

/-! ## Section 5: Exact Energy Bounds & Main Target Theorem -/

private theorem cycle12_energy_eq :
    graphEnergy c12Vals = 8 + 4 * Real.sqrt 3 := by
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have habs_s : |Real.sqrt 3| = Real.sqrt 3 := abs_of_nonneg hs
  have habs_ns : |-Real.sqrt 3| = Real.sqrt 3 := by rw [abs_neg, habs_s]
  have hfin : List.finRange 12 =
      [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
       ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩,
       ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩] := by decide
  unfold graphEnergy
  rw [hfin]
  simp only [List.map_cons, List.map_nil, listSumReal, c12Vals, valsZ3, evalZ3,
    Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one,
    zero_mul, one_mul, neg_mul, add_zero, zero_add, abs_zero, abs_one, abs_neg,
    habs_s, habs_ns]
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  rw [h2]
  ring

private theorem four_sqrt3_bounds :
    (13 / 2 : ℝ) ≤ 4 * Real.sqrt 3 ∧ 4 * Real.sqrt 3 < 7 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h48 : (4 * Real.sqrt 3) * (4 * Real.sqrt 3) = 48 := by
    calc (4 * Real.sqrt 3) * (4 * Real.sqrt 3)
      = 16 * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 16 * 3 := by rw [hsq]
      _ = 48 := by norm_num
  have hs_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor
  · by_contra hlt
    have hgt : 4 * Real.sqrt 3 < (13 / 2 : ℝ) := lt_of_not_ge hlt
    have hmul : (4 * Real.sqrt 3) * (4 * Real.sqrt 3) ≤ (13 / 2 : ℝ) * (13 / 2 : ℝ) :=
      mul_le_mul (le_of_lt hgt) (le_of_lt hgt) (by linarith) (by norm_num)
    rw [h48] at hmul
    norm_num at hmul
  · by_contra hge
    have hle : (7 : ℝ) ≤ 4 * Real.sqrt 3 := le_of_not_gt hge
    have hmul : (7 : ℝ) * 7 ≤ (4 * Real.sqrt 3) * (4 * Real.sqrt 3) :=
      mul_le_mul hle hle (by norm_num) (by linarith)
    rw [h48] at hmul
    norm_num at hmul

private theorem cycle12_nearest_int_15 :
    |((15 : Int) : ℝ) - graphEnergy c12Vals| ≤ (1 / 2 : ℝ) := by
  rw [cycle12_energy_eq]
  rcases four_sqrt3_bounds with ⟨hlo, hhi⟩
  rw [abs_le]
  constructor <;> norm_num <;> linarith

private theorem cycle12_energy_halfSlack_lt :
    graphEnergy c12Vals + (1 / 2 : ℝ) < (2 : ℝ) * ((12 : ℝ) - (4 : ℝ)) := by
  rw [cycle12_energy_eq]
  rcases four_sqrt3_bounds with ⟨_, hhi⟩
  linarith

/-- Complete formal disproof of Written on the Wall III (WoW3) Conjecture GT.8 via the 12-cycle
`C₁₂`: simultaneously refutes `ConjectureGT8HalfSlack`, `ConjectureGT8Unrounded`, and
`ConjectureGT8Rounded` (`E(C₁₂) = 8 + 4√3`, nearest integer `15`, `E(C₁₂) + 1/2 < 16 = 2*(12-4)`). -/
theorem target_proof : TargetProp := by
  have hnotHalf : ¬ ConjectureGT8HalfSlack := by
    intro hconj
    have hle := hconj 12 2 cycle12 4 c12Vecs c12Vals
      cycle12_connected cycle12_regular cycle12_lineIndepDom cycle12_eigenbasis
    have hlt := cycle12_energy_halfSlack_lt
    linarith
  have hnotUnrounded : ¬ ConjectureGT8Unrounded := by
    intro hconj
    apply hnotHalf
    intro n r G m v lam hc hr hm heig
    exact unrounded_implies_halfSlack_bound _ _ (hconj n r G m v lam hc hr hm heig)
  have hnotRounded : ¬ ConjectureGT8Rounded := by
    intro hconj
    have hle := hconj 12 2 cycle12 4 c12Vecs c12Vals 15
      cycle12_connected cycle12_regular cycle12_lineIndepDom cycle12_eigenbasis
      cycle12_nearest_int_15
    have hhalf := rounded_implies_halfSlack_bound _ _ 15 cycle12_nearest_int_15 hle
    have hlt := cycle12_energy_halfSlack_lt
    linarith
  exact ⟨hnotHalf, hnotUnrounded, hnotRounded⟩

end WoW3GT8
