import problems.wow3_gt11.Statement

namespace WoW3GT11

/-!
# Complete Formal Disproof of Written on the Wall III (WoW3) Conjecture GT.11

We prove three results with zero imports beyond Lean 4 core (`Init`), zero `sorry`,
and zero `native_decide`:
1. `target_proof : TargetProp` — direct refutation of `ConjectureGT11` via the
   8-vertex connected corona graph `K₄ ∘ K₁` (`γ = 4 > 3 = sl₂ = sl_{sl}`).
2. `gt11_holds_for_order_lt_8` — exact order minimality: every connected graph on
   `n < 8` vertices satisfies `γ(G) ≤ sl_{sl(G)}(G)` (proved via Ore's Theorem).
3. `gt11_unbounded_corona_family` — for every `m ≥ 4`, the connected corona
   `K_m ∘ K₁` on `2m` vertices satisfies `γ = m`, `sl = 2`, and
   `sl₂ = 3` (for `4 ≤ m ≤ 6`) or `sl₂ = 4` (for `m ≥ 7`), giving unbounded
   additive gap `m - 4 → ∞` and unbounded multiplicative ratio `m / 4 → ∞`.
-/

/-! ## Section 1: List, Counting, and Sorting Helpers -/

private theorem countP_finRange_eq_sum {n : Nat} (p : Fin n → Bool) :
    (List.finRange n).countP p =
      listSum ((List.finRange n).map (fun v => if p v then 1 else 0)) := by
  suffices ∀ (L : List (Fin n)),
      L.countP p = listSum (L.map (fun v => if p v then 1 else 0)) from this _
  intro L
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, List.map_cons, listSum]
    cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem countP_add_not {α : Type} (L : List α) (p : α → Bool) :
    L.countP p + L.countP (fun x => !p x) = L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem countP_le_length {α : Type} (L : List α) (p : α → Bool) :
    L.countP p ≤ L.length := by
  have := countP_add_not L p
  omega

private theorem countP_mono {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = true → q x = true) :
    L.countP p ≤ L.countP q := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.countP_cons]
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (List.mem_cons_self)
    cases hp : p a
    · cases q a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · have hq : q a = true := ha hp
      rw [hq]
      simp only [↓reduceIte]
      omega

private theorem countP_lt_of_witness {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = true → q x = true)
    (w : α) (hw : w ∈ L) (hpw : p w = false) (hqw : q w = true) :
    L.countP p < L.countP q := by
  induction L with
  | nil => cases hw
  | cons a t ih =>
    simp only [List.countP_cons]
    cases hw with
    | head =>
      rw [hpw, hqw]
      have iht := countP_mono t p q (fun x hx => h x (List.mem_cons_of_mem w hx))
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    | tail _ hwt =>
      have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hwt
      have ha := h a (List.mem_cons_self)
      cases hp : p a
      · cases q a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · have hq : q a = true := ha hp
        rw [hq]
        simp only [↓reduceIte]
        omega

private theorem countP_eq_zero_iff {α : Type} (L : List α) (p : α → Bool) :
    L.countP p = 0 ↔ ∀ x ∈ L, p x = false := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.mem_cons, forall_eq_or_imp]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, true_and]
      exact ih
    · simp only [↓reduceIte, Bool.true_eq_false, false_and, iff_false]
      omega

private theorem countP_pos_iff {α : Type} (L : List α) (p : α → Bool) :
    0 < L.countP p ↔ ∃ x ∈ L, p x = true := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.mem_cons, exists_eq_or_imp]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, false_or]
      exact ih
    · simp only [↓reduceIte, true_or, iff_true]
      omega

private theorem mem_finRange_all {n : Nat} (v : Fin n) : v ∈ List.finRange n := by
  exact List.mem_finRange v

private theorem length_finRange_eq (n : Nat) : (List.finRange n).length = n := by
  exact List.length_finRange

private theorem countP_singleton_fin {n : Nat} (a : Fin n) :
    (List.finRange n).countP (fun v => decide (v = a)) = 1 := by
  have h1 : ∀ (k : Nat) (hk : k ≤ n) (a : Fin n),
      ((List.finRange n).take k).countP (fun v => decide (v = a)) =
        if a.val < k then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro _ a
      simp
    | succ k ih =>
      intro hk a
      have hlt : k < n := Nat.lt_of_succ_le hk
      have htake : (List.finRange n).take (k + 1) =
          (List.finRange n).take k ++ [⟨k, hlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact hlt)]
        simp
      rw [htake, List.countP_append, ih (Nat.le_of_succ_le hk) a]
      simp only [List.countP_cons, List.countP_nil]
      by_cases hEq : (⟨k, hlt⟩ : Fin n) = a
      · subst hEq
        simp
      · have hne : a.val ≠ k := fun h => hEq (Fin.ext h.symm)
        simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases hlt' : a.val < k
        · have : a.val < k + 1 := Nat.lt_succ_of_lt hlt'
          simp [hlt', this]
        · have : ¬ a.val < k + 1 := by omega
          simp [hlt', this]
  have hfull := h1 n (Nat.le_refl n) a
  rw [List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl n)] at hfull
  rw [hfull]
  simp [a.isLt]

private theorem cardSet_compl {n : Nat} (D : Fin n → Bool) :
    cardSet D + cardSet (fun v => !D v) = n := by
  unfold cardSet
  rw [countP_add_not, length_finRange_eq]

private theorem deg_le_pred {n : Nat} (G : FinGraph n) (v : Fin n) :
    deg G v ≤ n - 1 := by
  unfold deg
  have hlt : (List.finRange n).countP (fun u => G.adj v u) <
      (List.finRange n).countP (fun _ => true) :=
    countP_lt_of_witness (List.finRange n) (fun u => G.adj v u) (fun _ => true)
      (fun _ _ _ => rfl) v (mem_finRange_all v) (G.loopless v) rfl
  have hlen : (List.finRange n).countP (fun _ => true) = n := by
    rw [List.countP_true, length_finRange_eq]
  omega

private theorem adj_of_reachable_ne {n : Nat} (G : FinGraph n) {u w : Fin n}
    (h : Reachable G u w) (hne : u ≠ w) : ∃ x : Fin n, G.adj u x = true := by
  cases h with
  | refl => exact False.elim (hne rfl)
  | step hadj _ => exact ⟨_, hadj⟩

private theorem deg_pos_of_connected {n : Nat} (G : FinGraph n) (hc : IsConnected G)
    (hn : 2 ≤ n) (v : Fin n) :
    ∃ u : Fin n, G.adj v u = true := by
  let w : Fin n := if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hvw : v ≠ w := by
    intro h
    dsimp [w] at h
    split at h
    · rename_i hv0
      have := congrArg Fin.val h
      simp [hv0] at this
    · rename_i hv0
      have := congrArg Fin.val h
      simp at this
      exact hv0 this
  exact adj_of_reachable_ne G (hc.2 v w) hvw

/-! ## Section 2: Sorting Properties of `insertDesc` and `sortDesc` -/

private theorem insertDesc_length (x : Nat) (L : List Nat) :
    (insertDesc x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
    unfold insertDesc
    split <;> simp [ih]

private theorem sortDesc_length (L : List Nat) :
    (sortDesc L).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp [sortDesc, insertDesc_length, ih]

private theorem mem_insertDesc (x z : Nat) (L : List Nat) :
    z ∈ insertDesc x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    unfold insertDesc
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · intro h
        rcases h with rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · intro h
        rcases h with rfl | rfl | h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

private theorem mem_sortDesc (z : Nat) (L : List Nat) :
    z ∈ sortDesc L ↔ z ∈ L := by
  induction L with
  | nil => simp [sortDesc]
  | cons x xs ih =>
    simp only [sortDesc, mem_insertDesc, ih, List.mem_cons]

private def IsDesc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => b ≤ a ∧ IsDesc (b :: t)

private theorem isDesc_head_ge_all {a : Nat} {t : List Nat} (hd : IsDesc (a :: t)) :
    ∀ z ∈ t, z ≤ a := by
  induction t generalizing a with
  | nil => intro z hz; cases hz
  | cons b bs ih =>
    intro z hz
    rcases hd with ⟨hba, hdt⟩
    cases hz with
    | head => exact hba
    | tail _ hz' => exact Nat.le_trans (ih hdt z hz') hba

private theorem isDesc_insertDesc (x : Nat) (L : List Nat) (hL : IsDesc L) :
    IsDesc (insertDesc x L) := by
  induction L with
  | nil => trivial
  | cons y ys ih =>
    unfold insertDesc
    split
    · rename_i hyx
      exact ⟨hyx, hL⟩
    · rename_i hnot
      cases ys with
      | nil =>
        exact ⟨by omega, trivial⟩
      | cons y2 ys2 =>
        rcases hL with ⟨hy2y, htail⟩
        have iht := ih htail
        unfold insertDesc at iht ⊢
        by_cases hy2x : y2 ≤ x
        · simp only [hy2x, ↓reduceIte] at iht ⊢
          exact ⟨by omega, hy2x, htail⟩
        · simp only [hy2x, ↓reduceIte] at iht ⊢
          exact ⟨hy2y, iht⟩

private theorem isDesc_sortDesc (L : List Nat) : IsDesc (sortDesc L) := by
  induction L with
  | nil => trivial
  | cons x xs ih => exact isDesc_insertDesc x (sortDesc xs) ih

private theorem insertDesc_replicate_ge (x m : Nat) (a : Nat) (h : a ≤ x) :
    insertDesc x (List.replicate m a) = x :: List.replicate m a := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [List.replicate_succ, insertDesc, h, ↓reduceIte]

private theorem insertDesc_append_replicate_le (x : Nat) (L : List Nat) (hL : ∀ z ∈ L, x < z) :
    insertDesc x L = L ++ [x] := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
    have hxy : x < y := hL y List.mem_cons_self
    have hnot : ¬ (y ≤ x) := by omega
    simp only [insertDesc, hnot, ↓reduceIte, List.cons_append]
    rw [ih (fun z hz => hL z (List.mem_cons_of_mem y hz))]

private theorem sortDesc_replicate_append (a b k1 k2 : Nat) (hab : b < a) :
    sortDesc (List.replicate k1 a ++ List.replicate k2 b) =
      List.replicate k1 a ++ List.replicate k2 b := by
  induction k1 with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    induction k2 with
    | zero => rfl
    | succ k2 ih2 =>
      simp only [List.replicate_succ, sortDesc, ih2]
      exact insertDesc_replicate_ge b k2 b (Nat.le_refl b)
  | succ k1 ih1 =>
    simp only [List.replicate_succ, List.cons_append, sortDesc, ih1]
    cases k1 with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      cases k2 with
      | zero => rfl
      | succ k2 =>
        have hba : b ≤ a := Nat.le_of_lt hab
        simp only [List.replicate_succ, insertDesc, hba, ↓reduceIte]
    | succ k1 =>
      simp only [List.replicate_succ, List.cons_append, insertDesc, Nat.le_refl, ↓reduceIte]

private theorem listSum_replicate (k a : Nat) :
    listSum (List.replicate k a) = k * a := by
  induction k with
  | zero => simp [listSum]
  | succ k ih =>
    simp only [List.replicate_succ, listSum, ih]
    rw [Nat.succ_mul]
    omega

private theorem topDegreeSum_bound_two {n : Nat} (G : FinGraph n) (d1 d2 : Nat)
    (h : degreeSeqDesc G = d1 :: d2 :: rest) :
    d2 ≤ d1 ∧ topDegreeSum G 2 = d1 + d2 := by
  have hd := isDesc_sortDesc ((List.finRange n).map (deg G))
  change IsDesc (degreeSeqDesc G) at hd
  rw [h] at hd
  refine ⟨hd.1, ?_⟩
  unfold topDegreeSum
  rw [h]
  simp [listSum]

private theorem exists_vertex_of_mem_degreeSeq {n : Nat} (G : FinGraph n) (d : Nat)
    (h : d ∈ degreeSeqDesc G) : ∃ v : Fin n, deg G v = d := by
  unfold degreeSeqDesc at h
  rw [mem_sortDesc, List.mem_map] at h
  rcases h with ⟨v, _, hv⟩
  exact ⟨v, hv⟩

/-! ## Section 3: The Corona Graph Family `K_m ∘ K₁` -/

/-- Adjacency predicate for the corona `K_m ∘ K₁` on `Fin (2 * m)`:
vertices `0, ..., m - 1` form a clique `K_m`, and each `i < m` has a unique pendant leaf `m + i`. -/
def coronaAdj (m : Nat) (u v : Fin (2 * m)) : Bool :=
  if u.val < m then
    if v.val < m then u.val != v.val else v.val == u.val + m
  else
    if v.val < m then u.val == v.val + m else false

def coronaKm (m : Nat) : FinGraph (2 * m) where
  adj := coronaAdj m
  symm := by
    intro u v
    unfold coronaAdj
    by_cases hu : u.val < m <;> by_cases hv : v.val < m <;> simp [hu, hv]
    · by_cases hEq : u.val = v.val
      · rw [hEq]
      · have h1 : (u.val != v.val) = true := bne_iff_ne.mpr hEq
        have h2 : (v.val != u.val) = true := bne_iff_ne.mpr (fun h => hEq h.symm)
        rw [h1, h2]
  loopless := by
    intro v
    unfold coronaAdj
    by_cases hv : v.val < m <;> simp [hv]

private theorem coronaKm_connected (m : Nat) (hm : 1 ≤ m) :
    IsConnected (coronaKm m) := by
  have hm0 : 0 < m := by omega
  refine ⟨by omega, ?_⟩
  have toZero : ∀ u : Fin (2 * m), Reachable (coronaKm m) u ⟨0, by omega⟩ := by
    intro u
    by_cases hu : u.val < m
    · by_cases h0 : u.val = 0
      · have : u = ⟨0, by omega⟩ := Fin.ext h0
        rw [this]
        exact Reachable.refl _
      · refine Reachable.step ?_ (Reachable.refl _)
        simp [coronaKm, coronaAdj, hu, hm0, bne_iff_ne, h0]
    · have hbase : u.val - m < m := by omega
      have hadj1 : (coronaKm m).adj u ⟨u.val - m, by omega⟩ = true := by
        simp [coronaKm, coronaAdj, hu, hbase]
        omega
      by_cases hb0 : u.val - m = 0
      · have hEq : (⟨u.val - m, by omega⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := Fin.ext hb0
        rw [hEq] at hadj1
        exact Reachable.step hadj1 (Reachable.refl _)
      · refine Reachable.step hadj1 (Reachable.step ?_ (Reachable.refl _))
        simp [coronaKm, coronaAdj, hbase, hm0, bne_iff_ne, hb0]
  have fromZero : ∀ v : Fin (2 * m), Reachable (coronaKm m) ⟨0, by omega⟩ v := by
    intro v
    by_cases hv : v.val < m
    · by_cases h0 : v.val = 0
      · have : v = ⟨0, by omega⟩ := Fin.ext h0
        rw [this]
        exact Reachable.refl _
      · refine Reachable.step ?_ (Reachable.refl _)
        have hne : 0 ≠ v.val := fun h => h0 h.symm
        simp [coronaKm, coronaAdj, hv, hm0, bne_iff_ne, hne]
    · have hbase : v.val - m < m := by omega
      have hadj2 : (coronaKm m).adj ⟨v.val - m, by omega⟩ v = true := by
        simp [coronaKm, coronaAdj, hv, hbase]
        omega
      by_cases hb0 : v.val - m = 0
      · have hEq : (⟨v.val - m, by omega⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := Fin.ext hb0
        rw [hEq] at hadj2
        exact Reachable.step hadj2 (Reachable.refl _)
      · have hne : 0 ≠ v.val - m := fun h => hb0 h.symm
        refine Reachable.step ?_ (Reachable.step hadj2 (Reachable.refl _))
        simp [coronaKm, coronaAdj, hbase, hm0, bne_iff_ne, hne]
  have transReach : ∀ {a b c : Fin (2 * m)},
      Reachable (coronaKm m) a b → Reachable (coronaKm m) b c → Reachable (coronaKm m) a c := by
    intro a b c hab hbc
    induction hab with
    | refl => exact hbc
    | step h _ ih => exact Reachable.step h (ih hbc)
  intro u v
  exact transReach (toZero u) (fromZero v)

private theorem countP_finRange_split (m : Nat) (p : Fin (2 * m) → Bool) :
    (List.finRange (2 * m)).countP p =
      (List.finRange m).countP (fun i => p ⟨i.val, by omega⟩) +
      (List.finRange m).countP (fun i => p ⟨m + i.val, by omega⟩) := by
  have htake : ∀ (k : Nat) (hk : k ≤ m),
      ((List.finRange (2 * m)).take k).countP p =
        ((List.finRange m).take k).countP (fun i => p ⟨i.val, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : k < 2 * m := by omega
      have h2 : k < m := by omega
      rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact h1),
          List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact h2),
          List.countP_append, List.countP_append, ih (Nat.le_of_succ_le hk)]
      simp
  have hdrop : ∀ (k : Nat) (hk : k ≤ m),
      ((List.finRange (2 * m)).take (m + k)).countP p =
        ((List.finRange (2 * m)).take m).countP p +
        ((List.finRange m).take k).countP (fun i => p ⟨m + i.val, by omega⟩) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : m + k < 2 * m := by omega
      have h2 : k < m := by omega
      have hmk : m + (k + 1) = (m + k) + 1 := by omega
      rw [hmk,
          List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact h1),
          List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact h2),
          List.countP_append, List.countP_append, ih (Nat.le_of_succ_le hk)]
      have hpEq : p ((List.finRange (2 * m))[m + k]'(by rw [List.length_finRange]; exact h1)) =
          p ⟨m + ((List.finRange m)[k]'(by rw [List.length_finRange]; exact h2)).val, by omega⟩ := by
        congr 1
        apply Fin.ext
        simp
      simp only [List.countP_cons, List.countP_nil]
      rw [hpEq]
      omega
  have hfull := hdrop m (Nat.le_refl m)
  have h2m : m + m = 2 * m := by omega
  rw [h2m,
      List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl (2 * m)),
      htake m (Nat.le_refl m),
      List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl m)] at hfull
  exact hfull

private theorem coronaKm_deg (m : Nat) (v : Fin (2 * m)) :
    deg (coronaKm m) v = if v.val < m then m else 1 := by
  unfold deg
  rw [countP_finRange_split]
  by_cases hv : v.val < m
  · simp only [hv, ↓reduceIte]
    have hfirst : (List.finRange m).countP (fun i => (coronaKm m).adj v ⟨i.val, by omega⟩) = m - 1 := by
      have hEq : (fun i : Fin m => (coronaKm m).adj v ⟨i.val, by omega⟩) =
          (fun i : Fin m => !(decide (i = ⟨v.val, hv⟩))) := by
        funext i
        simp only [coronaKm, coronaAdj, hv, i.isLt, ↓reduceIte]
        by_cases hvi : v.val = i.val
        · have hi : i = ⟨v.val, hv⟩ := Fin.ext hvi.symm
          rw [hi]
          simp [bne]
        · have hi : i ≠ ⟨v.val, hv⟩ := fun h => hvi (congrArg Fin.val h).symm
          have h1 : (v.val != i.val) = true := bne_iff_ne.mpr hvi
          rw [h1]
          simp [hi]
      rw [hEq]
      have hsum := countP_add_not (List.finRange m) (fun i : Fin m => decide (i = ⟨v.val, hv⟩))
      rw [countP_singleton_fin ⟨v.val, hv⟩, length_finRange_eq] at hsum
      omega
    have hsecond : (List.finRange m).countP (fun i => (coronaKm m).adj v ⟨m + i.val, by omega⟩) = 1 := by
      have hEq : (fun i : Fin m => (coronaKm m).adj v ⟨m + i.val, by omega⟩) =
          (fun i : Fin m => decide (i = ⟨v.val, hv⟩)) := by
        funext i
        have hge : ¬ (m + i.val < m) := by omega
        simp only [coronaKm, coronaAdj, hv, hge, ↓reduceIte]
        by_cases hvi : m + i.val = v.val + m
        · have hi : i = ⟨v.val, hv⟩ := Fin.ext (by dsimp; omega)
          have h1 : (m + i.val == v.val + m) = true := beq_iff_eq.mpr hvi
          rw [h1, hi]
          simp
        · have hi : i ≠ ⟨v.val, hv⟩ := fun h => hvi (by have := congrArg Fin.val h; dsimp at this; omega)
          have h1 : (m + i.val == v.val + m) = false := beq_false_of_ne hvi
          rw [h1]
          simp [hi]
      rw [hEq, countP_singleton_fin ⟨v.val, hv⟩]
    rw [hfirst, hsecond]
    omega
  · simp only [hv, ↓reduceIte]
    have hbase : v.val - m < m := by omega
    have hfirst : (List.finRange m).countP (fun i => (coronaKm m).adj v ⟨i.val, by omega⟩) = 1 := by
      have hEq : (fun i : Fin m => (coronaKm m).adj v ⟨i.val, by omega⟩) =
          (fun i : Fin m => decide (i = ⟨v.val - m, hbase⟩)) := by
        funext i
        simp only [coronaKm, coronaAdj, hv, i.isLt, ↓reduceIte]
        by_cases hvi : v.val = i.val + m
        · have hi : i = ⟨v.val - m, hbase⟩ := Fin.ext (by dsimp; omega)
          have h1 : (v.val == i.val + m) = true := beq_iff_eq.mpr hvi
          rw [h1, hi]
          simp
        · have hi : i ≠ ⟨v.val - m, hbase⟩ := fun h => hvi (by have := congrArg Fin.val h; dsimp at this; omega)
          have h1 : (v.val == i.val + m) = false := beq_false_of_ne hvi
          rw [h1]
          simp [hi]
      rw [hEq, countP_singleton_fin ⟨v.val - m, hbase⟩]
    have hsecond : (List.finRange m).countP (fun i => (coronaKm m).adj v ⟨m + i.val, by omega⟩) = 0 := by
      rw [countP_eq_zero_iff]
      intro i _
      have hge : ¬ (m + i.val < m) := by omega
      simp [coronaKm, coronaAdj, hv, hge]
    rw [hfirst, hsecond]

private theorem coronaKm_degList (m : Nat) :
    (List.finRange (2 * m)).map (deg (coronaKm m)) =
      List.replicate m m ++ List.replicate m 1 := by
  have htake1 : ∀ (k : Nat) (hk : k ≤ m),
      ((List.finRange (2 * m)).take k).map (deg (coronaKm m)) = List.replicate k m := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : k < 2 * m := by omega
      have h2 : k < m := by omega
      rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact h1),
          List.map_append, ih (Nat.le_of_succ_le hk)]
      simp only [List.getElem_finRange, List.map_cons, List.map_nil, coronaKm_deg, Fin.val_cast, h2, ↓reduceIte]
      rw [List.replicate_succ']
  have htake2 : ∀ (k : Nat) (hk : k ≤ m),
      ((List.finRange (2 * m)).take (m + k)).map (deg (coronaKm m)) =
        List.replicate m m ++ List.replicate k 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [htake1 m (Nat.le_refl m)]
    | succ k ih =>
      intro hk
      have h1 : m + k < 2 * m := by omega
      have hge : ¬ (m + k < m) := by omega
      have hmk : m + (k + 1) = (m + k) + 1 := by omega
      rw [hmk,
          List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact h1),
          List.map_append, ih (Nat.le_of_succ_le hk)]
      simp only [List.getElem_finRange, List.map_cons, List.map_nil, coronaKm_deg, Fin.val_cast, hge, ↓reduceIte]
      rw [List.append_assoc, ← List.replicate_succ']
  have hfull := htake2 m (Nat.le_refl m)
  have h2m : m + m = 2 * m := by omega
  rw [h2m,
      List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl (2 * m))] at hfull
  exact hfull

private theorem coronaKm_degreeSeqDesc (m : Nat) (hm : 2 ≤ m) :
    degreeSeqDesc (coronaKm m) = List.replicate m m ++ List.replicate m 1 := by
  unfold degreeSeqDesc
  rw [coronaKm_degList]
  exact sortDesc_replicate_append m 1 m m (by omega)

private theorem coronaKm_topDegreeSum (m t : Nat) (hm : 2 ≤ m) (ht : t ≤ m) :
    topDegreeSum (coronaKm m) t = t * m := by
  unfold topDegreeSum
  rw [coronaKm_degreeSeqDesc m hm]
  rw [List.take_append_of_le_length (by rw [List.length_replicate]; exact ht)]
  rw [List.take_replicate, Nat.min_eq_left ht, listSum_replicate]

private theorem coronaKm_slater (m : Nat) (hm : 2 ≤ m) :
    IsSlaterNumber (coronaKm m) 2 := by
  refine ⟨⟨by omega, by omega, ?_⟩, ?_⟩
  · rw [coronaKm_topDegreeSum m 2 hm hm]
    omega
  · intro t ht
    rcases ht with ⟨_, _, hsum⟩
    by_cases hlt : t < 2
    · have htm : t ≤ m := by omega
      rw [coronaKm_topDegreeSum m t hm htm] at hsum
      have ht01 : t = 0 ∨ t = 1 := by omega
      rcases ht01 with rfl | rfl <;> omega
    · omega

private theorem coronaKm_kSlater_small (m : Nat) (hm1 : 4 ≤ m) (hm2 : m ≤ 6) :
    IsKSlaterNumber (coronaKm m) 2 3 := by
  refine ⟨⟨by omega, by omega, ?_⟩, ?_⟩
  · rw [coronaKm_topDegreeSum m 3 (by omega) (by omega)]
    omega
  · intro t ht
    rcases ht with ⟨_, _, hsum⟩
    by_cases hlt : t < 3
    · have htm : t ≤ m := by omega
      rw [coronaKm_topDegreeSum m t (by omega) htm] at hsum
      have ht012 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht012 with rfl | rfl | rfl <;> omega
    · omega

private theorem coronaKm_kSlater_large (m : Nat) (hm : 7 ≤ m) :
    IsKSlaterNumber (coronaKm m) 2 4 := by
  refine ⟨⟨by omega, by omega, ?_⟩, ?_⟩
  · rw [coronaKm_topDegreeSum m 4 (by omega) (by omega)]
    omega
  · intro t ht
    rcases ht with ⟨_, _, hsum⟩
    by_cases hlt : t < 4
    · have htm : t ≤ m := by omega
      rw [coronaKm_topDegreeSum m t (by omega) htm] at hsum
      have ht0123 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht0123 with rfl | rfl | rfl | rfl <;> omega
    · omega

private theorem coronaKm_dominationNumber (m : Nat) :
    IsDominationNumber (coronaKm m) m := by
  constructor
  · refine ⟨fun v => decide (v.val < m), ?_, ?_⟩
    · intro v
      by_cases hv : v.val < m
      · exact Or.inl (by simp [hv])
      · refine Or.inr ⟨⟨v.val - m, by omega⟩, by simp; omega, ?_⟩
        have hbase : v.val - m < m := by omega
        simp [coronaKm, coronaAdj, hv, hbase]
        omega
    · unfold cardSet
      rw [countP_finRange_split]
      have h1 : (List.finRange m).countP (fun i => decide (i.val < m)) = m := by
        have hEq : (fun i : Fin m => decide (i.val < m)) = (fun _ => true) := by
          funext i; simp [i.isLt]
        rw [hEq, List.countP_true, length_finRange_eq]
      have h2 : (List.finRange m).countP (fun i => decide (m + i.val < m)) = 0 := by
        rw [countP_eq_zero_iff]
        intro i _
        have : ¬ (m + i.val < m) := by omega
        simp [this]
      rw [h1, h2, Nat.add_zero]
  · intro D hD
    unfold cardSet
    rw [countP_finRange_split]
    -- Every leaf `m + i` is dominated only by `i` or `m + i`, so at least one of them is in `D`.
    have hpair : ∀ i : Fin m,
        D ⟨i.val, by omega⟩ = true ∨ D ⟨m + i.val, by omega⟩ = true := by
      intro i
      have hdom := hD ⟨m + i.val, by omega⟩
      rcases hdom with hleaf | ⟨u, huD, hadj⟩
      · exact Or.inr hleaf
      · have hge : ¬ (m + i.val < m) := by omega
        by_cases hu : u.val < m
        · simp only [coronaKm, coronaAdj, hu, hge, ↓reduceIte, beq_iff_eq] at hadj
          have hEq : u = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [← hEq]
          exact Or.inl huD
        · simp [coronaKm, coronaAdj, hu, hge] at hadj
    -- Sum of two counts >= length (List.finRange m) = m.
    suffices ∀ (L : List (Fin m)),
        L.length ≤ L.countP (fun i => D ⟨i.val, by omega⟩) +
                   L.countP (fun i => D ⟨m + i.val, by omega⟩) by
      have h := this (List.finRange m)
      rw [length_finRange_eq] at h
      exact h
    intro L
    induction L with
    | nil => exact Nat.le_refl 0
    | cons a t ih =>
      simp only [List.length_cons, List.countP_cons]
      rcases hpair a with h1 | h2
      · rw [h1]
        cases D ⟨m + a.val, by omega⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · rw [h2]
        cases D ⟨a.val, by omega⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-! ## Section 4: Main Target Theorem (Disproof of WoW3 Conjecture GT.11) -/

/-- Disproof of WoW3 Conjecture GT.11 via the 8-vertex connected corona `K₄ ∘ K₁`:
`γ(K₄ ∘ K₁) = 4 > 3 = sl₂(K₄ ∘ K₁) = sl_{sl(K₄ ∘ K₁)}(K₄ ∘ K₁)`. -/
theorem target_proof : TargetProp := by
  intro hconj
  have hle := hconj 8 (coronaKm 4) 4 2 3
    (coronaKm_connected 4 (by omega))
    (coronaKm_dominationNumber 4)
    (coronaKm_slater 4 (by omega))
    (coronaKm_kSlater_small 4 (by omega) (by omega))
  omega

/-! ## Section 5: Companion Theorem 1 — Exact Order Minimality (`n < 8`) -/

private def setRemove {n : Nat} (D : Fin n → Bool) (x : Fin n) : Fin n → Bool :=
  fun v => if v = x then false else D v

private theorem cardSet_setRemove_lt {n : Nat} (D : Fin n → Bool) (x : Fin n)
    (hx : D x = true) : cardSet (setRemove D x) < cardSet D := by
  unfold cardSet
  apply countP_lt_of_witness (List.finRange n) (setRemove D x) D
  · intro v _ hv
    unfold setRemove at hv
    split at hv
    · contradiction
    · exact hv
  · exact mem_finRange_all x
  · simp [setRemove]
  · exact hx

/-- Finite descent: every graph has a minimal dominating set. -/
private theorem exists_minimal_dominating_set {n : Nat} (G : FinGraph n) :
    ∃ D : Fin n → Bool, IsDominatingSet G D ∧
      ∀ x : Fin n, D x = true → ¬ IsDominatingSet G (setRemove D x) := by
  suffices ∀ (k : Nat) (D : Fin n → Bool),
      cardSet D ≤ k → IsDominatingSet G D →
      ∃ D' : Fin n → Bool, IsDominatingSet G D' ∧
        ∀ x : Fin n, D' x = true → ¬ IsDominatingSet G (setRemove D' x) by
    exact this n (fun _ => true)
      (by unfold cardSet; rw [List.countP_true, length_finRange_eq]; exact Nat.le_refl n)
      (fun _ => Or.inl rfl)
  intro k
  induction k with
  | zero =>
    intro D hDk hD
    refine ⟨D, hD, ?_⟩
    intro x hx
    have hlt := cardSet_setRemove_lt D x hx
    omega
  | succ k ih =>
    intro D hDk hD
    by_cases hred : ∃ x : Fin n, D x = true ∧ IsDominatingSet G (setRemove D x)
    · rcases hred with ⟨x, hx, hrem⟩
      have hlt := cardSet_setRemove_lt D x hx
      exact ih (setRemove D x) (by omega) hrem
    · refine ⟨D, hD, ?_⟩
      intro x hx hrem
      exact hred ⟨x, hx, hrem⟩

/-- Ore's Theorem (1962): every connected graph on `n ≥ 2` vertices has `2 * γ(G) ≤ n`. -/
private theorem ore_theorem {n : Nat} (G : FinGraph n) (hc : IsConnected G) (hn : 2 ≤ n)
    {g : Nat} (hg : IsDominationNumber G g) : 2 * g ≤ n := by
  rcases exists_minimal_dominating_set G with ⟨D, hD, hmin⟩
  let D' : Fin n → Bool := fun v => !D v
  have hD' : IsDominatingSet G D' := by
    intro v
    cases hDv : D v
    · exact Or.inl (by simp [D', hDv])
    · have hnot := hmin v hDv
      have hex : ∃ w : Fin n, ¬ (setRemove D v w = true ∨
          ∃ u : Fin n, setRemove D v u = true ∧ G.adj u w = true) := by
        -- Classical negation of finite universal quantification
        by_cases h : ∀ w : Fin n, setRemove D v w = true ∨
            ∃ u : Fin n, setRemove D v u = true ∧ G.adj u w = true
        · exact False.elim (hnot h)
        · exact Classical.not_forall.mp h
      rcases hex with ⟨w, hw⟩
      by_cases hwv : w = v
      · subst hwv
        rcases deg_pos_of_connected G hc hn w with ⟨u, hadj⟩
        have huv : u ≠ w := by
          intro hEq
          subst hEq
          rw [G.loopless] at hadj
          contradiction
        have hDu : D u = false := by
          cases hDu' : D u
          · rfl
          · exfalso
            apply hw
            refine Or.inr ⟨u, ?_, by rw [G.symm]; exact hadj⟩
            simp [setRemove, huv, hDu']
        exact Or.inr ⟨u, by simp [D', hDu], by rw [G.symm]; exact hadj⟩
      · have hDw : D w = false := by
          cases hDw' : D w
          · rfl
          · exfalso
            apply hw
            exact Or.inl (by simp [setRemove, hwv, hDw'])
        have hadjwv : G.adj w v = true := by
          rcases hD w with hDw_t | ⟨u, huD, hadjuw⟩
          · rw [hDw] at hDw_t; contradiction
          · by_cases huv : u = v
            · subst huv
              rw [G.symm]
              exact hadjuw
            · exfalso
              apply hw
              refine Or.inr ⟨u, ?_, hadjuw⟩
              simp [setRemove, huv, huD]
        exact Or.inr ⟨w, by simp [D', hDw], hadjwv⟩
  have h1 : g ≤ cardSet D := hg.2 D hD
  have h2 : g ≤ cardSet D' := hg.2 D' hD'
  have hsum : cardSet D + cardSet D' = n := cardSet_compl D
  omega

/-- If a vertex `u` has degree `n - 1`, then `{u}` is a dominating set (`γ(G) ≤ 1`). -/
private theorem dom_le_one_of_deg_pred {n : Nat} (G : FinGraph n) (u : Fin n)
    (hu : deg G u = n - 1) {g : Nat} (hg : IsDominationNumber G g) : g ≤ 1 := by
  let D : Fin n → Bool := fun v => decide (v = u)
  have hD : IsDominatingSet G D := by
    intro v
    by_cases hvu : v = u
    · exact Or.inl (by simp [D, hvu])
    · refine Or.inr ⟨u, by simp [D], ?_⟩
      cases hadj : G.adj u v
      · exfalso
        -- Both u and v fail `G.adj u ·`, so deg G u ≤ n - 2, contradicting hu.
        have hlt1 : (List.finRange n).countP (fun w => G.adj u w) <
            (List.finRange n).countP (fun w => decide (w ≠ u)) :=
          countP_lt_of_witness (List.finRange n) (fun w => G.adj u w) (fun w => decide (w ≠ u))
            (fun w _ hw => by
              simp only [decide_eq_true_eq]
              intro hEq
              subst hEq
              rw [G.loopless] at hw
              contradiction)
            v (mem_finRange_all v) hadj (by simp [hvu])
        have hcnt : (List.finRange n).countP (fun w => decide (w ≠ u)) = n - 1 := by
          have hsum := countP_add_not (List.finRange n) (fun w : Fin n => decide (w = u))
          rw [countP_singleton_fin u, length_finRange_eq] at hsum
          have hEq : (fun w : Fin n => !(decide (w = u))) = (fun w : Fin n => decide (w ≠ u)) := by
            funext w; by_cases h : w = u <;> simp [h]
          rw [hEq] at hsum
          omega
        unfold deg at hu
        omega
      · rfl
  have hle := hg.2 D hD
  have hcard : cardSet D = 1 := countP_singleton_fin u
  omega

/-- If a vertex `u` has degree `n - 2`, then there exists `w` such that `{u, w}` is a dominating
set (`γ(G) ≤ 2`). -/
private theorem dom_le_two_of_deg_sub_two {n : Nat} (G : FinGraph n) (hn : 2 ≤ n) (u : Fin n)
    (hu : deg G u = n - 2) {g : Nat} (hg : IsDominationNumber G g) : g ≤ 2 := by
  -- Find a vertex w ≠ u with G.adj u w = false (exists since deg G u = n - 2 < n - 1).
  have hex : ∃ w : Fin n, w ≠ u ∧ G.adj u w = false := by
    by_cases h : ∀ w : Fin n, w ≠ u → G.adj u w = true
    · exfalso
      have hEq : (fun w : Fin n => G.adj u w) = (fun w : Fin n => decide (w ≠ u)) := by
        funext w
        by_cases hw : w = u
        · subst hw; simp [G.loopless]
        · simp [hw, h w hw]
      have hcnt : deg G u = n - 1 := by
        unfold deg
        rw [hEq]
        have hsum := countP_add_not (List.finRange n) (fun w : Fin n => decide (w = u))
        rw [countP_singleton_fin u, length_finRange_eq] at hsum
        have hEq2 : (fun w : Fin n => !(decide (w = u))) = (fun w : Fin n => decide (w ≠ u)) := by
          funext w; by_cases h' : w = u <;> simp [h']
        rw [hEq2] at hsum
        omega
      omega
    · rcases Classical.not_forall.mp h with ⟨w, hw⟩
      have h1 : w ≠ u ∧ G.adj u w ≠ true := Classical.not_imp.mp hw
      exact ⟨w, h1.1, Bool.eq_false_iff.mpr h1.2⟩
  rcases hex with ⟨w, hwu, hnotuw⟩
  -- Every vertex x ∉ {u, w} MUST be adjacent to u (else deg G u ≤ n - 3).
  let D : Fin n → Bool := fun v => decide (v = u || v = w)
  have hD : IsDominatingSet G D := by
    intro x
    by_cases hxu : x = u
    · exact Or.inl (by simp [D, hxu])
    · by_cases hxw : x = w
      · exact Or.inl (by simp [D, hxw])
      · refine Or.inr ⟨u, by simp [D], ?_⟩
        cases hadj : G.adj u x
        · exfalso
          let q : Fin n → Bool := fun v => decide (v ≠ u ∧ v ≠ w)
          have hlt : (List.finRange n).countP (fun v => G.adj u v) <
              (List.finRange n).countP q :=
            countP_lt_of_witness (List.finRange n) (fun v => G.adj u v) q
              (fun v _ hv => by
                simp only [q, decide_eq_true_eq]
                refine ⟨?_, ?_⟩
                · intro hEq; subst hEq; rw [G.loopless] at hv; contradiction
                · intro hEq; subst hEq; rw [hnotuw] at hv; contradiction)
              x (mem_finRange_all x) hadj (by simp [q, hxu, hxw])
          have hqcard : (List.finRange n).countP q = n - 2 := by
            have hsum := countP_add_not (List.finRange n) D
            have hDcard : (List.finRange n).countP D = 2 := by
              have hsplit : ∀ (L : List (Fin n)),
                  L.countP D + L.countP (fun v => decide (v = u) && decide (v = w)) =
                  L.countP (fun v => decide (v = u)) + L.countP (fun v => decide (v = w)) := by
                intro L
                induction L with
                | nil => rfl
                | cons a t ih =>
                  simp only [List.countP_cons]
                  have ha : D a = decide (a = u || a = w) := rfl
                  rw [ha]
                  by_cases ha1 : a = u <;> by_cases ha2 : a = w <;>
                    simp only [ha1, ha2, decide_true, decide_false,
                      Bool.true_or, Bool.or_true, Bool.or_false,
                      Bool.true_and, Bool.and_true, Bool.and_false,
                      Bool.false_eq_true, ↓reduceIte] <;> omega
              have hs := hsplit (List.finRange n)
              have hzero : (List.finRange n).countP (fun v => decide (v = u) && decide (v = w)) = 0 := by
                rw [countP_eq_zero_iff]
                intro v _
                by_cases h1 : v = u
                · have hne : u ≠ w := fun h => hwu h.symm
                  simp [h1, hne]
                · simp [h1]
              rw [hzero, countP_singleton_fin u, countP_singleton_fin w] at hs
              omega
            have hnotD : (fun v : Fin n => !D v) = q := by
              funext v
              by_cases h1 : v = u <;> by_cases h2 : v = w <;> simp [D, q, h1, h2]
            rw [hDcard, hnotD, length_finRange_eq] at hsum
            omega
          unfold deg at hu
          omega
        · rfl
  have hle := hg.2 D hD
  have hcard : cardSet D ≤ 2 := by
    unfold cardSet
    have hsub : ∀ (L : List (Fin n)),
        L.countP D ≤ L.countP (fun v => decide (v = u)) + L.countP (fun v => decide (v = w)) := by
      intro L
      induction L with
      | nil => exact Nat.le_refl 0
      | cons a t ih =>
        simp only [List.countP_cons]
        have ha : D a = decide (a = u || a = w) := rfl
        rw [ha]
        by_cases h1 : a = u <;> by_cases h2 : a = w <;> simp [h1, h2] <;> omega
    have hs := hsub (List.finRange n)
    rw [countP_singleton_fin u, countP_singleton_fin w] at hs
    exact hs
  omega

/-- Exact order minimality: WoW3 Conjecture GT.11 holds for every connected graph of order `n < 8`. -/
theorem gt11_holds_for_order_lt_8 (n : Nat) (G : FinGraph n) (g k s : Nat)
    (hn8 : n < 8)
    (hc : IsConnected G)
    (hg : IsDominationNumber G g)
    (hk : IsSlaterNumber G k)
    (hs : IsKSlaterNumber G k s) : g ≤ s := by
  have hn_pos : 0 < n := hc.1
  have hk_pos : 0 < k := hs.1.1
  -- Case n = 1: s ≥ 1 and g ≤ 1.
  by_cases hn1 : n = 1
  · subst hn1
    have hg1 : g ≤ 1 := by
      have := hg.2 (fun _ => true) (fun _ => Or.inl rfl)
      unfold cardSet at this
      rw [List.countP_true, length_finRange_eq] at this
      exact this
    have hs1 : 1 ≤ s := by
      rcases hs.1 with ⟨_, _, hsum⟩
      by_cases hs0 : s = 0
      · subst hs0
        simp [topDegreeSum, listSum] at hsum
        omega
      · omega
    omega
  -- Now 2 ≤ n ≤ 7, so by Ore's Theorem g ≤ 3.
  have hn2 : 2 ≤ n := by omega
  have hore : 2 * g ≤ n := ore_theorem G hc hn2 hg
  have hg3 : g ≤ 3 := by omega
  -- If s ≥ 3 we are immediately done.
  by_cases hs3 : 3 ≤ s
  · omega
  -- Otherwise s ≤ 2. Check s = 0, 1, 2.
  have hlen : (degreeSeqDesc G).length = n := by
    unfold degreeSeqDesc
    rw [sortDesc_length, List.length_map, length_finRange_eq]
  rcases hds : degreeSeqDesc G with _ | ⟨d1, rest1⟩
  · rw [hds] at hlen; simp at hlen; omega
  rcases hrest : rest1 with _ | ⟨d2, rest2⟩
  · rw [hds, hrest] at hlen; simp at hlen; omega
  have hdegSeq : degreeSeqDesc G = d1 :: d2 :: rest2 := by rw [hds, hrest]
  have hd2_le_d1 : d2 ≤ d1 := (topDegreeSum_bound_two G d1 d2 hdegSeq).1
  have htop2 : topDegreeSum G 2 = d1 + d2 := (topDegreeSum_bound_two G d1 d2 hdegSeq).2
  have htop1 : topDegreeSum G 1 = d1 := by
    unfold topDegreeSum
    rw [hdegSeq]
    simp [listSum]
  have ⟨u1, hu1⟩ := exists_vertex_of_mem_degreeSeq G d1 (by rw [hdegSeq]; exact List.mem_cons_self)
  have hd1_le : d1 ≤ n - 1 := by rw [← hu1]; exact deg_le_pred G u1
  -- Case s = 0: impossible since n * k > 0.
  by_cases hs0 : s = 0
  · rcases hs.1 with ⟨_, _, hsum⟩
    subst hs0
    simp [topDegreeSum, listSum] at hsum
    have : 0 < n * k := Nat.mul_pos hn_pos hk_pos
    omega
  -- Case s = 1: forces k = 1 and d1 = n - 1, hence g ≤ 1.
  by_cases hs1 : s = 1
  · rcases hs.1 with ⟨_, _, hsum⟩
    subst hs1
    rw [htop1] at hsum
    -- If k ≥ 2 then n * k ≥ k + n > k + (n - 1) ≥ k + d1, impossible.
    have hk1 : k = 1 := by
      by_cases hk2 : 2 ≤ k
      · have : n * k = (n - 1) * k + k := by
          have h1 : (n - 1) + 1 = n := by omega
          calc n * k = ((n - 1) + 1) * k := by rw [h1]
            _ = (n - 1) * k + 1 * k := Nat.add_mul (n - 1) 1 k
            _ = (n - 1) * k + k := by rw [Nat.one_mul]
        have : 2 * (n - 1) ≤ (n - 1) * k := by
          rw [Nat.mul_comm 2 (n - 1)]
          exact Nat.mul_le_mul_left (n - 1) hk2
        omega
      · omega
    subst hk1
    have hd1_eq : d1 = n - 1 := by omega
    rw [← hu1] at hd1_eq
    exact dom_le_one_of_deg_pred G u1 hd1_eq hg
  -- Remaining case: s = 2.
  have hs2 : s = 2 := by omega
  subst hs2
  -- If n = 2, Ore gives 2 * g ≤ 2 => g ≤ 1 ≤ 2.
  by_cases hn2eq : n = 2
  · omega
  have hn3 : 3 ≤ n := by omega
  -- If k = 1: IsSlaterNumber G 1 gives 1 + d1 ≥ n, so d1 = n - 1, so g ≤ 1 ≤ 2.
  by_cases hk1 : k = 1
  · subst hk1
    rcases hk.1 with ⟨_, _, hksum⟩
    rw [htop1] at hksum
    have hd1_eq : d1 = n - 1 := by omega
    rw [← hu1] at hd1_eq
    have := dom_le_one_of_deg_pred G u1 hd1_eq hg
    omega
  -- Otherwise k ≥ 2, so t = 1 fails KSlaterCond G 1 1, hence 1 + d1 < n, i.e., d1 ≤ n - 2.
  have hk2 : 2 ≤ k := by omega
  have hd1_le2 : d1 ≤ n - 2 := by
    by_cases h : d1 = n - 1
    · exfalso
      have hcond1 : KSlaterCond G 1 1 := by
        refine ⟨by omega, by omega, ?_⟩
        rw [htop1]
        omega
      have hk_le1 := hk.2 1 hcond1
      omega
    · omega
  -- Now hs.1 gives n * k ≤ 2 * k + d1 + d2 ≤ 2 * k + 2 * (n - 2).
  rcases hs.1 with ⟨_, _, hsum⟩
  rw [htop2] at hsum
  -- Since n ≥ 3 and k ≥ 2, (n - 2) * k ≤ 2 * (n - 2) forces k = 2 and d1 = n - 2!
  have hmul : (n - 2) * k + 2 * k = n * k := by
    have : (n - 2) + 2 = n := by omega
    rw [← Nat.add_mul, this]
  have h2n2 : (n - 2) * 2 ≤ (n - 2) * k := Nat.mul_le_mul_left (n - 2) hk2
  have hd1_eq2 : d1 = n - 2 := by omega
  rw [← hu1] at hd1_eq2
  exact dom_le_two_of_deg_sub_two G hn2 u1 hd1_eq2 hg

/-! ## Section 6: Companion Theorem 2 — Unbounded Infinite Counterexample Family -/

/-- Unbounded infinite counterexample family for WoW3 Conjecture GT.11:
for every `m ≥ 4`, the connected corona `K_m ∘ K₁` on `2m` vertices has `γ = m`, `sl = 2`,
and `sl₂ = 3` (for `4 ≤ m ≤ 6`) or `sl₂ = 4` (for `m ≥ 7`), so `γ - sl_{sl} ≥ m - 4 → ∞`. -/
theorem gt11_unbounded_corona_family (m : Nat) (hm : 4 ≤ m) :
    ∃ (G : FinGraph (2 * m)) (s : Nat),
      IsConnected G ∧
      IsDominationNumber G m ∧
      IsSlaterNumber G 2 ∧
      IsKSlaterNumber G 2 s ∧
      s ≤ 4 ∧
      s < m := by
  by_cases hm6 : m ≤ 6
  · exact ⟨coronaKm m, 3,
      coronaKm_connected m (by omega),
      coronaKm_dominationNumber m,
      coronaKm_slater m (by omega),
      coronaKm_kSlater_small m hm hm6,
      by omega, by omega⟩
  · exact ⟨coronaKm m, 4,
      coronaKm_connected m (by omega),
      coronaKm_dominationNumber m,
      coronaKm_slater m (by omega),
      coronaKm_kSlater_large m (by omega),
      by omega, by omega⟩

end WoW3GT11
