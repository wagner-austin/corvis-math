import problems.baldouski_prob415.Statement

namespace BaldouskiProblem4_15

private abbrev adjProp (n u v : Nat) : Prop :=
  u ≠ v ∧
  ((u < n ∧ v < n) ∨
   (u = 0 ∧ (v = n ∨ v = n + 2 ∨ v = n + 4)) ∨
   (v = 0 ∧ (u = n ∨ u = n + 2 ∨ u = n + 4)) ∨
   (u = n ∧ v = n + 1) ∨ (u = n + 1 ∧ v = n) ∨
   (u = n + 2 ∧ v = n + 3) ∨ (u = n + 3 ∧ v = n + 2) ∨
   (u = n + 4 ∧ v = n + 5) ∨ (u = n + 5 ∧ v = n + 4))

private def adjBool (n u v : Nat) : Bool := decide (adjProp n u v)

private theorem adjBool_eq_true {n u v : Nat} : adjBool n u v = true ↔ adjProp n u v := decide_eq_true_iff
private theorem adjBool_eq_false {n u v : Nat} : adjBool n u v = false ↔ ¬ adjProp n u v := decide_eq_false_iff_not
private theorem adjBool_refl (n u : Nat) : adjBool n u u = false := adjBool_eq_false.mpr (fun h => h.1 rfl)

private theorem adjProp_symm {n u v : Nat} (h : adjProp n u v) : adjProp n v u := by
  refine ⟨Ne.symm h.1, ?_⟩
  rcases h.2 with ⟨a, b⟩ | h2 | h3 | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    first | exact Or.inl ⟨b, a⟩ | exact Or.inr (Or.inr (Or.inl h2)) | exact Or.inr (Or.inl h3)
          | omega

private theorem adjBool_symm (n u v : Nat) : adjBool n u v = adjBool n v u := by
  unfold adjBool; exact decide_eq_decide.mpr ⟨adjProp_symm, adjProp_symm⟩

private def familyGraph (n : Nat) : SimpleGraph (n + 6) where
  adj u v := adjBool n u.val v.val
  loopless v := adjBool_refl n v.val
  symm u v := adjBool_symm n u.val v.val

private theorem adj_iff {n : Nat} {u v : Fin (n + 6)} : (familyGraph n).adj u v = true ↔ adjProp n u.val v.val := adjBool_eq_true
private theorem nonadj_iff {n : Nat} {u v : Fin (n + 6)} : (familyGraph n).adj u v = false ↔ ¬ adjProp n u.val v.val := adjBool_eq_false

private theorem reachable_trans {m : Nat} {G : SimpleGraph m} {u v w : Fin m}
    (h1 : Reachable G u v) (h2 : Reachable G v w) : Reachable G u w := by
  induction h1 with
  | refl => exact h2
  | step hadj _ ih => exact Reachable.step hadj (ih h2)

private theorem reachable_symm {m : Nat} {G : SimpleGraph m} {u v : Fin m}
    (h : Reachable G u v) : Reachable G v u := by
  induction h with
  | refl => exact Reachable.refl _
  | step hadj _ ih =>
    exact reachable_trans ih (Reachable.step (by rw [G.symm]; exact hadj) (Reachable.refl _))

private theorem familyGraph_connected {n : Nat} (hn : 3 ≤ n) : Connected (familyGraph n) := by
  let z : Fin (n + 6) := ⟨0, by omega⟩
  have hto0 : ∀ v : Fin (n + 6), Reachable (familyGraph n) v z := by
    intro v
    by_cases hv0 : v.val = 0
    · rw [show v = z from Fin.ext hv0]; exact Reachable.refl z
    · by_cases hvn : v.val < n
      · exact Reachable.step (adj_iff.mpr (by dsimp [z]; omega)) (Reachable.refl z)
      · have hc : v.val = n ∨ v.val = n + 1 ∨ v.val = n + 2 ∨
                  v.val = n + 3 ∨ v.val = n + 4 ∨ v.val = n + 5 := by omega
        rcases hc with h | h | h | h | h | h
        · exact Reachable.step (adj_iff.mpr (by dsimp [z]; omega)) (Reachable.refl z)
        · exact Reachable.step (v := ⟨n, by omega⟩) (adj_iff.mpr (by dsimp; omega))
            (Reachable.step (adj_iff.mpr (by dsimp [z]; omega)) (Reachable.refl z))
        · exact Reachable.step (adj_iff.mpr (by dsimp [z]; omega)) (Reachable.refl z)
        · exact Reachable.step (v := ⟨n + 2, by omega⟩) (adj_iff.mpr (by dsimp; omega))
            (Reachable.step (adj_iff.mpr (by dsimp [z]; omega)) (Reachable.refl z))
        · exact Reachable.step (adj_iff.mpr (by dsimp [z]; omega)) (Reachable.refl z)
        · exact Reachable.step (v := ⟨n + 4, by omega⟩) (adj_iff.mpr (by dsimp; omega))
            (Reachable.step (adj_iff.mpr (by dsimp [z]; omega)) (Reachable.refl z))
  intro u v
  exact reachable_trans (hto0 u) (reachable_symm (hto0 v))

private def colNat (n v : Nat) : Nat :=
  if v < n then 0 else if v ≤ n + 1 then 1 else if v ≤ n + 3 then 2 else 3

private theorem colNat_lt (n v : Nat) : colNat n v < 4 := by
  unfold colNat
  by_cases h1 : v < n
  · simp [h1]
  · by_cases h2 : v ≤ n + 1
    · simp [h1, h2]
    · by_cases h3 : v ≤ n + 3 <;> simp [h1, h2, h3]

private theorem colNat_eq_adj {n u v : Nat} (hu : u < n + 6) (hv : v < n + 6)
    (hne : u ≠ v) (hcv : colNat n u = colNat n v) : adjProp n u v := by
  unfold colNat at hcv
  by_cases hu1 : u < n <;> by_cases hv1 : v < n <;> simp only [hu1, hv1, ↓reduceIte] at hcv
  · exact ⟨hne, Or.inl ⟨hu1, hv1⟩⟩
  · by_cases hv2 : v ≤ n + 1
    · simp only [hv2, ↓reduceIte] at hcv; omega
    · by_cases hv3 : v ≤ n + 3 <;> simp only [hv2, hv3, ↓reduceIte] at hcv <;> omega
  · by_cases hu2 : u ≤ n + 1
    · simp only [hu2, ↓reduceIte] at hcv; omega
    · by_cases hu3 : u ≤ n + 3 <;> simp only [hu2, hu3, ↓reduceIte] at hcv <;> omega
  · by_cases hu2 : u ≤ n + 1 <;> by_cases hv2 : v ≤ n + 1 <;> simp only [hu2, hv2, ↓reduceIte] at hcv
    · exact ⟨hne, by omega⟩
    · by_cases hv3 : v ≤ n + 3 <;> simp only [hv3, ↓reduceIte] at hcv <;> omega
    · by_cases hu3 : u ≤ n + 3 <;> simp only [hu3, ↓reduceIte] at hcv <;> omega
    · by_cases hu3 : u ≤ n + 3 <;> by_cases hv3 : v ≤ n + 3 <;>
        simp only [hu3, hv3, ↓reduceIte] at hcv <;> first | omega | exact ⟨hne, by omega⟩

private theorem familyGraph_cliqueCoverNumberEq {n : Nat} (hn : 3 ≤ n) :
    CliqueCoverNumberEq (familyGraph n) 4 := by
  constructor
  · refine ⟨fun v => ⟨colNat n v.val, colNat_lt n v.val⟩, ?_⟩
    intro u v huv hcu
    exact adj_iff.mpr (colNat_eq_adj u.isLt v.isLt (fun h => huv (Fin.ext h)) (congrArg Fin.val hcu))
  · intro m hm ⟨c, hc⟩
    let x0 : Fin (n + 6) := ⟨1, by omega⟩
    let x1 : Fin (n + 6) := ⟨n + 1, by omega⟩
    let x2 : Fin (n + 6) := ⟨n + 3, by omega⟩
    let x3 : Fin (n + 6) := ⟨n + 5, by omega⟩
    have hna : ∀ a b : Fin (n + 6), ¬ adjProp n a.val b.val → a.val ≠ b.val →
        (c a).val ≠ (c b).val := fun a b hnp hne hce =>
      hnp (adj_iff.mp (hc a b (fun h => hne (congrArg Fin.val h)) (Fin.ext hce)))
    have h01 := hna x0 x1 (by dsimp [x0, x1]; omega) (by dsimp [x0, x1]; omega)
    have h02 := hna x0 x2 (by dsimp [x0, x2]; omega) (by dsimp [x0, x2]; omega)
    have h03 := hna x0 x3 (by dsimp [x0, x3]; omega) (by dsimp [x0, x3]; omega)
    have h12 := hna x1 x2 (by dsimp [x1, x2]; omega) (by dsimp [x1, x2]; omega)
    have h13 := hna x1 x3 (by dsimp [x1, x3]; omega) (by dsimp [x1, x3]; omega)
    have h23 := hna x2 x3 (by dsimp [x2, x3]; omega) (by dsimp [x2, x3]; omega)
    have := (c x0).isLt; have := (c x1).isLt; have := (c x2).isLt; have := (c x3).isLt
    omega

-- Product-degree evaluation helper via recursive `prodUpTo`.
private def prodUpTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | k + 1, f => prodUpTo k f * f k

private theorem foldl_finRange_eq_prodUpTo :
    ∀ (m : Nat) (f : Fin m → Nat),
      (List.finRange m).foldl (fun acc u => acc * f u) 1 =
      prodUpTo m (fun i => if h : i < m then f ⟨i, h⟩ else 1) := by
  intro m; induction m with
  | zero => intro f; simp [List.finRange, prodUpTo]
  | succ m ih =>
    intro f
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
    simp only [prodUpTo, Nat.lt_succ_self, ↓reduceDIte]
    congr 1; rw [ih (fun u => f u.castSucc)]
    have hcongr : ∀ k, k ≤ m →
        prodUpTo k (fun i => if h : i < m then f ⟨i, Nat.lt_succ_of_lt h⟩ else 1) =
        prodUpTo k (fun i => if h : i < m + 1 then f ⟨i, h⟩ else 1) := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [prodUpTo]; rw [ihk (by omega)]
        simp [show k < m by omega, show k < m + 1 by omega]
    exact hcongr m (Nat.le_refl m)

private theorem prodDeg_eq_prodUpTo {m : Nat} (G : SimpleGraph m)
    (w : Fin m → Fin m → Nat) (v : Fin m) :
    prodDeg G w v =
      prodUpTo m (fun i => if h : i < m then (if G.adj v ⟨i, h⟩ then w v ⟨i, h⟩ else 1) else 1) := by
  unfold prodDeg
  have hstep : ∀ (L : List (Fin m)) (a : Nat),
      L.foldl (fun acc u => if G.adj v u then acc * w v u else acc) a =
      L.foldl (fun acc u => acc * (if G.adj v u then w v u else 1)) a := by
    intro L; induction L with
    | nil => intro a; rfl
    | cons x xs ih => intro a; simp only [List.foldl_cons]; cases G.adj v x <;> simp [ih]
  rw [hstep]
  exact foldl_finRange_eq_prodUpTo m (fun u => if G.adj v u then w v u else 1)

private theorem prodUpTo_congr {k : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < k → f i = g i) : prodUpTo k f = prodUpTo k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [prodUpTo]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem prodUpTo_eq_one {k : Nat} {f : Nat → Nat}
    (h : ∀ i, i < k → f i = 1) : prodUpTo k f = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [prodUpTo]; rw [ih (fun i hi => h i (by omega)), h k (by omega), Nat.mul_one]

private theorem prodUpTo_single {k a : Nat} {f : Nat → Nat}
    (ha : a < k) (h : ∀ i, i < k → i ≠ a → f i = 1) : prodUpTo k f = f a := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [prodUpTo]
    by_cases hka : k = a
    · subst hka
      rw [prodUpTo_eq_one (fun i hi => h i (by omega) (by omega)), Nat.one_mul]
    · rw [ih (by omega) (fun i hi hne => h i (by omega) hne), h k (by omega) hka, Nat.mul_one]

private theorem prodUpTo_pair {k a b : Nat} {f : Nat → Nat}
    (hab : a < b) (hb : b < k) (h : ∀ i, i < k → i ≠ a → i ≠ b → f i = 1) :
    prodUpTo k f = f a * f b := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [prodUpTo]
    by_cases hkb : k = b
    · subst hkb
      rw [prodUpTo_single hab (fun i hi hne => h i (by omega) hne (by omega))]
    · rw [ih (by omega) (fun i hi h1 h2 => h i (by omega) h1 h2), h k (by omega) (by omega) hkb,
          Nat.mul_one]

private theorem prodDeg_unique_nbr {m : Nat} (G : SimpleGraph m) (w : Fin m → Fin m → Nat)
    (v a : Fin m) (h : ∀ u : Fin m, G.adj v u = true ↔ u = a) :
    prodDeg G w v = w v a := by
  rw [prodDeg_eq_prodUpTo]
  rw [prodUpTo_single a.isLt]
  · simp [a.isLt, (h a).mpr rfl]
  · intro i hi hne
    have hna : G.adj v ⟨i, hi⟩ = false := by
      cases hc : G.adj v ⟨i, hi⟩
      · rfl
      · exfalso; exact hne (congrArg Fin.val ((h ⟨i, hi⟩).mp hc))
    simp [hi, hna]

private theorem prodDeg_two_nbrs {m : Nat} (G : SimpleGraph m) (w : Fin m → Fin m → Nat)
    (v a b : Fin m) (hab : a.val < b.val)
    (h : ∀ u : Fin m, G.adj v u = true ↔ u = a ∨ u = b) :
    prodDeg G w v = w v a * w v b := by
  rw [prodDeg_eq_prodUpTo]
  rw [prodUpTo_pair hab b.isLt]
  · simp [a.isLt, b.isLt, (h a).mpr (Or.inl rfl), (h b).mpr (Or.inr rfl)]
  · intro i hi h1 h2
    have hna : G.adj v ⟨i, hi⟩ = false := by
      cases hc : G.adj v ⟨i, hi⟩
      · rfl
      · exfalso
        rcases (h ⟨i, hi⟩).mp hc with he | he
        · exact h1 (congrArg Fin.val he)
        · exact h2 (congrArg Fin.val he)
    simp [hi, hna]

private theorem prodDeg_leaf {n : Nat} (hn : 3 ≤ n) (w : Fin (n + 6) → Fin (n + 6) → Nat)
    (off : Nat) (hoff : off = 0 ∨ off = 2 ∨ off = 4) :
    prodDeg (familyGraph n) w ⟨n + off + 1, by omega⟩ =
      w ⟨n + off + 1, by omega⟩ ⟨n + off, by omega⟩ := by
  apply prodDeg_unique_nbr
  intro u; rw [adj_iff]; constructor
  · intro h; dsimp at h; apply Fin.ext; dsimp; omega
  · intro h; subst h; dsimp; omega

private theorem prodDeg_pendant_inner {n : Nat} (hn : 3 ≤ n)
    (w : Fin (n + 6) → Fin (n + 6) → Nat)
    (off : Nat) (hoff : off = 0 ∨ off = 2 ∨ off = 4) :
    prodDeg (familyGraph n) w ⟨n + off, by omega⟩ =
      w ⟨n + off, by omega⟩ ⟨0, by omega⟩ * w ⟨n + off, by omega⟩ ⟨n + off + 1, by omega⟩ := by
  apply prodDeg_two_nbrs (familyGraph n) w ⟨n + off, by omega⟩
    ⟨0, by omega⟩ ⟨n + off + 1, by omega⟩ (by dsimp; omega)
  intro u; rw [adj_iff]; constructor
  · intro h; dsimp at h
    have : u.val = 0 ∨ u.val = n + off + 1 := by omega
    rcases this with hu | hu
    · exact Or.inl (Fin.ext hu)
    · exact Or.inr (Fin.ext hu)
  · rintro (rfl | rfl) <;> (dsimp; omega)

private theorem no_labeling_le3 {n : Nat} (hn : 3 ≤ n) (s' : Nat) (hs' : s' < 4) :
    ¬ ∃ w : Fin (n + 6) → Fin (n + 6) → Nat, IsProductIrregularLabeling (familyGraph n) s' w := by
  rintro ⟨w, hsymm, hrange, _, hinj⟩
  let z : Fin (n + 6) := ⟨0, by omega⟩
  let b1 : Fin (n + 6) := ⟨n, by omega⟩; let a1 : Fin (n + 6) := ⟨n + 1, by omega⟩
  let b2 : Fin (n + 6) := ⟨n + 2, by omega⟩; let a2 : Fin (n + 6) := ⟨n + 3, by omega⟩
  let b3 : Fin (n + 6) := ⟨n + 4, by omega⟩; let a3 : Fin (n + 6) := ⟨n + 5, by omega⟩
  have hpa1 : prodDeg (familyGraph n) w a1 = w a1 b1 := prodDeg_leaf hn w 0 (Or.inl rfl)
  have hpa2 : prodDeg (familyGraph n) w a2 = w a2 b2 := prodDeg_leaf hn w 2 (Or.inr (Or.inl rfl))
  have hpa3 : prodDeg (familyGraph n) w a3 = w a3 b3 := prodDeg_leaf hn w 4 (Or.inr (Or.inr rfl))
  have hpb1 : prodDeg (familyGraph n) w b1 = w b1 z * w b1 a1 := prodDeg_pendant_inner hn w 0 (Or.inl rfl)
  have hpb2 : prodDeg (familyGraph n) w b2 = w b2 z * w b2 a2 := prodDeg_pendant_inner hn w 2 (Or.inr (Or.inl rfl))
  have hpb3 : prodDeg (familyGraph n) w b3 = w b3 z * w b3 a3 := prodDeg_pendant_inner hn w 4 (Or.inr (Or.inr rfl))
  have hr_a1 := hrange a1 b1 (adj_iff.mpr (by dsimp [a1, b1]; omega))
  have hr_a2 := hrange a2 b2 (adj_iff.mpr (by dsimp [a2, b2]; omega))
  have hr_a3 := hrange a3 b3 (adj_iff.mpr (by dsimp [a3, b3]; omega))
  have hr_b1 := hrange b1 z (adj_iff.mpr (by dsimp [b1, z]; omega))
  have hr_b2 := hrange b2 z (adj_iff.mpr (by dsimp [b2, z]; omega))
  have hr_b3 := hrange b3 z (adj_iff.mpr (by dsimp [b3, z]; omega))
  have hd12 : w a1 b1 ≠ w a2 b2 := by rw [← hpa1, ← hpa2]; exact hinj a1 a2 (fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega)
  have hd13 : w a1 b1 ≠ w a3 b3 := by rw [← hpa1, ← hpa3]; exact hinj a1 a3 (fun h => by have := congrArg Fin.val h; dsimp [a1, a3] at this; omega)
  have hd23 : w a2 b2 ≠ w a3 b3 := by rw [← hpa2, ← hpa3]; exact hinj a2 a3 (fun h => by have := congrArg Fin.val h; dsimp [a2, a3] at this; omega)
  have hcollide : ∀ b a : Fin (n + 6),
      b.val ≠ a1.val → b.val ≠ a2.val → b.val ≠ a3.val →
      prodDeg (familyGraph n) w b = w b z * w b a →
      1 ≤ w b z → w b z ≤ s' → w a b = 1 → False := by
    intro b a hne1 hne2 hne3 hpb h1 h2 hwa
    have hpb' : prodDeg (familyGraph n) w b = w b z := by rw [hpb, hsymm b a, hwa, Nat.mul_one]
    have hhit : w b z = w a1 b1 ∨ w b z = w a2 b2 ∨ w b z = w a3 b3 := by omega
    rcases hhit with h | h | h
    · exact hinj b a1 (fun e => hne1 (congrArg Fin.val e)) (by rw [hpb', hpa1, h])
    · exact hinj b a2 (fun e => hne2 (congrArg Fin.val e)) (by rw [hpb', hpa2, h])
    · exact hinj b a3 (fun e => hne3 (congrArg Fin.val e)) (by rw [hpb', hpa3, h])
  have hone : w a1 b1 = 1 ∨ w a2 b2 = 1 ∨ w a3 b3 = 1 := by omega
  rcases hone with h1 | h2 | h3
  · exact hcollide b1 a1 (by dsimp [b1, a1]; omega) (by dsimp [b1, a2]; omega) (by dsimp [b1, a3]; omega) hpb1 hr_b1.1 hr_b1.2 h1
  · exact hcollide b2 a2 (by dsimp [b2, a1]; omega) (by dsimp [b2, a2]; omega) (by dsimp [b2, a3]; omega) hpb2 hr_b2.1 hr_b2.2 h2
  · exact hcollide b3 a3 (by dsimp [b3, a1]; omega) (by dsimp [b3, a2]; omega) (by dsimp [b3, a3]; omega) hpb3 hr_b3.1 hr_b3.2 h3

-- Explicit 4-labeling proving ps(familyGraph n) = 4 for all n >= 3.
private def labelNat (n u v : Nat) : Nat :=
  if adjBool n u v then
    if u < n ∧ v < n then
      if u = 0 then (if 2 * v < n then 3 else 2)
      else if v = 0 then (if 2 * u < n then 3 else 2)
      else if u + v ≥ n then 3 else 1
    else if (u = 0 ∧ (v = n ∨ v = n + 2 ∨ v = n + 4)) ∨
            (v = 0 ∧ (u = n ∨ u = n + 2 ∨ u = n + 4)) then 4
    else if (u = n ∧ v = n + 1) ∨ (u = n + 1 ∧ v = n) then 1
    else if (u = n + 2 ∧ v = n + 3) ∨ (u = n + 3 ∧ v = n + 2) then 2
    else 3
  else 0

private def labelFn (n : Nat) (u v : Fin (n + 6)) : Nat := labelNat n u.val v.val

private theorem labelNat_symm (n u v : Nat) : labelNat n u v = labelNat n v u := by
  unfold labelNat; rw [adjBool_symm n u v]
  split
  · by_cases hlt : u < n ∧ v < n
    · have hlt' : v < n ∧ u < n := ⟨hlt.2, hlt.1⟩
      rw [if_pos hlt, if_pos hlt']
      by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0 <;> simp [hu0, hv0, Nat.add_comm]
    · have hlt' : ¬ (v < n ∧ u < n) := fun h => hlt ⟨h.2, h.1⟩
      rw [if_neg hlt, if_neg hlt']
      have h1 : ((u = 0 ∧ (v = n ∨ v = n + 2 ∨ v = n + 4)) ∨
                 (v = 0 ∧ (u = n ∨ u = n + 2 ∨ u = n + 4))) ↔
                ((v = 0 ∧ (u = n ∨ u = n + 2 ∨ u = n + 4)) ∨
                 (u = 0 ∧ (v = n ∨ v = n + 2 ∨ v = n + 4))) := by omega
      have h2 : ((u = n ∧ v = n + 1) ∨ (u = n + 1 ∧ v = n)) ↔
                ((v = n ∧ u = n + 1) ∨ (v = n + 1 ∧ u = n)) := by omega
      have h3 : ((u = n + 2 ∧ v = n + 3) ∨ (u = n + 3 ∧ v = n + 2)) ↔
                ((v = n + 2 ∧ u = n + 3) ∨ (v = n + 3 ∧ u = n + 2)) := by omega
      simp only [h1, h2, h3]
  · rfl

private theorem labelNat_range (n u v : Nat) (hadj : adjBool n u v = true) :
    1 ≤ labelNat n u v ∧ labelNat n u v ≤ 4 := by
  unfold labelNat; simp only [hadj, ↓reduceIte]
  repeat (first | split | omega)

private theorem labelNat_nonedge (n u v : Nat) (hno : adjBool n u v = false) :
    labelNat n u v = 0 := by
  unfold labelNat; simp [hno]

private def countUpTo : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, p => countUpTo k p + (if p k then 1 else 0)

private theorem prodUpTo_pow3 (k : Nat) (p : Nat → Bool) :
    prodUpTo k (fun i => if p i then 3 else 1) = 3 ^ countUpTo k p := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [prodUpTo, countUpTo]; rw [ih]; cases p k <;> simp [Nat.pow_succ]

private theorem countUpTo_interval (k lo : Nat) (hlo : 1 ≤ lo) (hk : lo ≤ k) :
    countUpTo k (fun i => decide (lo ≤ i)) = k - lo := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [countUpTo]
    by_cases h : lo ≤ k
    · rw [ih h]; simp [h]; omega
    · have hzero : ∀ j, j ≤ k → countUpTo j (fun i => decide (lo ≤ i)) = 0 := by
        intro j hj; induction j with
        | zero => rfl
        | succ j ihj => simp only [countUpTo]; rw [ihj (by omega)]; simp [show ¬ (lo ≤ j) by omega]
      rw [hzero k (Nat.le_refl k)]; simp [show ¬ (lo ≤ k) by omega]; omega

private theorem countUpTo_remove_one (k u : Nat) (p : Nat → Bool) (hu : u < k) (hpu : p u = true) :
    countUpTo k (fun i => decide (i ≠ u) && p i) + 1 = countUpTo k p := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [countUpTo]
    by_cases hku : k = u
    · subst hku
      have hsame : ∀ j, j ≤ k → countUpTo j (fun i => decide (i ≠ k) && p i) = countUpTo j p := by
        intro j hj; induction j with
        | zero => rfl
        | succ j ihj =>
          simp only [countUpTo]; rw [ihj (by omega)]
          have hd : decide (j ≠ k) = true := decide_eq_true (by omega)
          simp [hd]
      rw [hsame k (Nat.le_refl k)]; simp [hpu]
    · have hih := ih (by omega)
      have hd : decide (k ≠ u) = true := decide_eq_true hku
      simp only [hd, Bool.true_and]; omega

private theorem pow3_odd (e : Nat) : (3 ^ e) % 2 = 1 := by
  induction e with | zero => rfl | succ e ih => rw [Nat.pow_succ]; omega

private theorem pow3_inj {a b : Nat} (h : 3 ^ a = 3 ^ b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b' => have := Nat.one_le_pow b' 3 (by omega); rw [Nat.pow_succ] at h; simp at h; omega
  | succ a' ih =>
    cases b with
    | zero => have := Nat.one_le_pow a' 3 (by omega); rw [Nat.pow_succ] at h; simp at h; omega
    | succ b' => rw [Nat.pow_succ, Nat.pow_succ] at h; exact congrArg Nat.succ (ih (by omega))

private theorem prodUpTo_split_zero : ∀ (k : Nat), 1 ≤ k → ∀ (f : Nat → Nat),
    prodUpTo k f = f 0 * prodUpTo k (fun i => if i = 0 then 1 else f i) := by
  intro k hk f; induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [prodUpTo]
    | succ k' =>
      change prodUpTo (k' + 1) f * f (k' + 1) =
        f 0 * (prodUpTo (k' + 1) (fun i => if i = 0 then 1 else f i) *
               (if k' + 1 = 0 then 1 else f (k' + 1)))
      rw [ih (by omega)]; simp [Nat.mul_assoc]

private theorem prodDeg_core {n : Nat} (hn : 3 ≤ n) (u : Fin (n + 6))
    (hu1 : 1 ≤ u.val) (hun : u.val < n) :
    prodDeg (familyGraph n) (labelFn n) u =
      if 2 * u.val < n then 3 ^ (u.val + 1) else 2 * 3 ^ (u.val - 1) := by
  rw [prodDeg_eq_prodUpTo]; simp only [prodUpTo]
  have hpend : ∀ j : Nat, (hj : j < n + 6) → n ≤ j → (familyGraph n).adj u ⟨j, hj⟩ = false :=
    fun j hj hjn => nonadj_iff.mpr (by dsimp; omega)
  simp only [show n < n + 6 by omega, show n + 1 < n + 6 by omega,
             show n + 2 < n + 6 by omega, show n + 3 < n + 6 by omega,
             show n + 4 < n + 6 by omega, show n + 5 < n + 6 by omega, ↓reduceDIte,
             hpend n (by omega) (by omega), hpend (n + 1) (by omega) (by omega),
             hpend (n + 2) (by omega) (by omega), hpend (n + 3) (by omega) (by omega),
             hpend (n + 4) (by omega) (by omega), hpend (n + 5) (by omega) (by omega),
             Bool.false_eq_true, ↓reduceIte, Nat.mul_one]
  rw [prodUpTo_split_zero n (by omega)]
  have hf0 : (if h : 0 < n + 6 then
      (if (familyGraph n).adj u ⟨0, h⟩ then labelFn n u ⟨0, h⟩ else 1) else 1) =
      (if 2 * u.val < n then 3 else 2) := by
    have hadj : (familyGraph n).adj u ⟨0, by omega⟩ = true := adj_iff.mpr (by dsimp; omega)
    simp only [show 0 < n + 6 by omega, ↓reduceDIte, hadj, ↓reduceIte, labelFn, labelNat]
    have ha : adjBool n u.val 0 = true := hadj
    simp [ha, hun, show 0 < n by omega, show u.val ≠ 0 by omega]
  rw [hf0]
  have hrest : prodUpTo n (fun i => if i = 0 then 1 else
      if h : i < n + 6 then (if (familyGraph n).adj u ⟨i, h⟩ then labelFn n u ⟨i, h⟩ else 1) else 1) =
      prodUpTo n (fun i => if (decide (i ≠ u.val) && decide (n - u.val ≤ i)) then 3 else 1) := by
    apply prodUpTo_congr; intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simp [show ¬ (n - u.val ≤ 0) by omega]
    · have hlt : i < n + 6 := by omega
      simp only [hi0, ↓reduceIte, hlt, ↓reduceDIte]
      by_cases hiu : i = u.val
      · subst hiu; simp [(familyGraph n).loopless u]
      · have hadj : (familyGraph n).adj u ⟨i, hlt⟩ = true := adj_iff.mpr (by dsimp; omega)
        have ha : adjBool n u.val i = true := hadj
        have hcond : (u.val + i ≥ n) ↔ (n - u.val ≤ i) := by omega
        simp [hadj, labelFn, labelNat, ha, hun, hi, show u.val ≠ 0 by omega, hi0, hiu, hcond]
  rw [hrest, prodUpTo_pow3]
  by_cases hlow : 2 * u.val < n
  · simp only [hlow, ↓reduceIte]
    have hdrop : ∀ k, k ≤ n →
        countUpTo k (fun i => decide (i ≠ u.val) && decide (n - u.val ≤ i)) =
        countUpTo k (fun i => decide (n - u.val ≤ i)) := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        simp only [countUpTo]; rw [ih (by omega)]
        by_cases hku : k = u.val
        · subst hku; simp [show ¬ (n - u.val ≤ u.val) by omega]
        · have hd : decide (k ≠ u.val) = true := decide_eq_true hku
          simp [hd]
    rw [hdrop n (Nat.le_refl n), countUpTo_interval n (n - u.val) (by omega) (by omega),
        show n - (n - u.val) = u.val by omega, Nat.pow_succ, Nat.mul_comm]
  · simp only [hlow, ↓reduceIte]
    have hrm := countUpTo_remove_one n u.val (fun i => decide (n - u.val ≤ i)) hun (by simp; omega)
    rw [countUpTo_interval n (n - u.val) (by omega) (by omega)] at hrm
    rw [show countUpTo n (fun i => decide (i ≠ u.val) && decide (n - u.val ≤ i)) = u.val - 1 by omega]

private theorem prodDeg_zero_dvd64 {n : Nat} (hn : 3 ≤ n) :
    64 ∣ prodDeg (familyGraph n) (labelFn n) ⟨0, by omega⟩ := by
  rw [prodDeg_eq_prodUpTo]; simp only [prodUpTo]
  have h1 : (familyGraph n).adj ⟨0, by omega⟩ ⟨n, by omega⟩ = true := adj_iff.mpr (by dsimp; omega)
  have h2 : (familyGraph n).adj ⟨0, by omega⟩ ⟨n + 1, by omega⟩ = false := nonadj_iff.mpr (by dsimp; omega)
  have h3 : (familyGraph n).adj ⟨0, by omega⟩ ⟨n + 2, by omega⟩ = true := adj_iff.mpr (by dsimp; omega)
  have h4 : (familyGraph n).adj ⟨0, by omega⟩ ⟨n + 3, by omega⟩ = false := nonadj_iff.mpr (by dsimp; omega)
  have h5 : (familyGraph n).adj ⟨0, by omega⟩ ⟨n + 4, by omega⟩ = true := adj_iff.mpr (by dsimp; omega)
  have h6 : (familyGraph n).adj ⟨0, by omega⟩ ⟨n + 5, by omega⟩ = false := nonadj_iff.mpr (by dsimp; omega)
  have hw1 : labelFn n ⟨0, by omega⟩ ⟨n, by omega⟩ = 4 := by
    unfold labelFn labelNat; have ha : adjBool n 0 n = true := h1; simp [ha, show ¬ (n < n) by omega]
  have hw3 : labelFn n ⟨0, by omega⟩ ⟨n + 2, by omega⟩ = 4 := by
    unfold labelFn labelNat; have ha : adjBool n 0 (n + 2) = true := h3; simp [ha, show ¬ (n + 2 < n) by omega]
  have hw5 : labelFn n ⟨0, by omega⟩ ⟨n + 4, by omega⟩ = 4 := by
    unfold labelFn labelNat; have ha : adjBool n 0 (n + 4) = true := h5; simp [ha, show ¬ (n + 4 < n) by omega]
  simp only [show n < n + 6 by omega, show n + 1 < n + 6 by omega,
             show n + 2 < n + 6 by omega, show n + 3 < n + 6 by omega,
             show n + 4 < n + 6 by omega, show n + 5 < n + 6 by omega, ↓reduceDIte,
             h1, h2, h3, h4, h5, h6, hw1, hw3, hw5, ↓reduceIte, Bool.false_eq_true, Nat.mul_one]
  let P := prodUpTo n (fun i => if h : i < n + 6 then
      (if (familyGraph n).adj ⟨0, by omega⟩ ⟨i, h⟩
       then labelFn n ⟨0, by omega⟩ ⟨i, h⟩ else 1) else 1)
  change 64 ∣ P * 4 * 4 * 4
  exact ⟨P, by omega⟩

private def pendTarget : Nat → Nat
  | 0 => 4 | 1 => 1 | 2 => 8 | 3 => 2 | 4 => 12 | _ => 3

private theorem prodDeg_pendant_val {n : Nat} (hn : 3 ≤ n) (v : Fin (n + 6)) (hvn : n ≤ v.val) :
    prodDeg (familyGraph n) (labelFn n) v = pendTarget (v.val - n) := by
  have hc : v.val = n ∨ v.val = n + 1 ∨ v.val = n + 2 ∨
            v.val = n + 3 ∨ v.val = n + 4 ∨ v.val = n + 5 := by omega
  rcases hc with h | h | h | h | h | h
  · rw [h, Nat.sub_self, show v = ⟨n + 0, by omega⟩ from Fin.ext (by dsimp; omega),
        prodDeg_pendant_inner hn (labelFn n) 0 (Or.inl rfl)]
    simp [labelFn, labelNat, pendTarget, adjBool_eq_true.mpr (show adjProp n n 0 by omega),
          adjBool_eq_true.mpr (show adjProp n n (n + 1) by omega), show ¬ (n < n) by omega]
  · rw [h, show n + 1 - n = 1 by omega, show v = ⟨n + 0 + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        prodDeg_leaf hn (labelFn n) 0 (Or.inl rfl)]
    simp [labelFn, labelNat, pendTarget, adjBool_eq_true.mpr (show adjProp n (n + 1) n by omega),
          show ¬ (n + 1 < n) by omega]
  · rw [h, show n + 2 - n = 2 by omega, show v = ⟨n + 2, by omega⟩ from Fin.ext (by dsimp; omega),
        prodDeg_pendant_inner hn (labelFn n) 2 (Or.inr (Or.inl rfl))]
    simp [labelFn, labelNat, pendTarget, adjBool_eq_true.mpr (show adjProp n (n + 2) 0 by omega),
          adjBool_eq_true.mpr (show adjProp n (n + 2) (n + 3) by omega), show ¬ (n + 2 < n) by omega]
  · rw [h, show n + 3 - n = 3 by omega, show v = ⟨n + 2 + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        prodDeg_leaf hn (labelFn n) 2 (Or.inr (Or.inl rfl))]
    simp [labelFn, labelNat, pendTarget, adjBool_eq_true.mpr (show adjProp n (n + 3) (n + 2) by omega),
          show ¬ (n + 3 < n) by omega]
  · rw [h, show n + 4 - n = 4 by omega, show v = ⟨n + 4, by omega⟩ from Fin.ext (by dsimp; omega),
        prodDeg_pendant_inner hn (labelFn n) 4 (Or.inr (Or.inr rfl))]
    simp [labelFn, labelNat, pendTarget, adjBool_eq_true.mpr (show adjProp n (n + 4) 0 by omega),
          adjBool_eq_true.mpr (show adjProp n (n + 4) (n + 5) by omega), show ¬ (n + 4 < n) by omega]
  · rw [h, show n + 5 - n = 5 by omega, show v = ⟨n + 4 + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        prodDeg_leaf hn (labelFn n) 4 (Or.inr (Or.inr rfl))]
    simp [labelFn, labelNat, pendTarget, adjBool_eq_true.mpr (show adjProp n (n + 5) (n + 4) by omega),
          show ¬ (n + 5 < n) by omega]

private theorem labeling4_valid {n : Nat} (hn : 3 ≤ n) :
    IsProductIrregularLabeling (familyGraph n) 4 (labelFn n) := by
  refine ⟨fun u v => labelNat_symm n u.val v.val,
          fun u v h => labelNat_range n u.val v.val h,
          fun u v h => labelNat_nonedge n u.val v.val h, ?_⟩
  have hpend_inj : ∀ i j : Fin 6, pendTarget i.val = pendTarget j.val → i = j := by decide
  have hpend_cases : ∀ i : Fin 6,
      pendTarget i.val = 1 ∨ pendTarget i.val = 2 ∨ pendTarget i.val = 3 ∨
      pendTarget i.val = 4 ∨ pendTarget i.val = 8 ∨ pendTarget i.val = 12 := by decide
  have hnot16 : ∀ v : Fin (n + 6), v.val ≠ 0 →
      prodDeg (familyGraph n) (labelFn n) v % 16 ≠ 0 := by
    intro v hv0
    by_cases hvn : v.val < n
    · rw [prodDeg_core hn v (by omega) hvn]; split
      · have := pow3_odd (v.val + 1); omega
      · have := pow3_odd (v.val - 1); omega
    · rw [prodDeg_pendant_val hn v (by omega)]
      have := hpend_cases ⟨v.val - n, by omega⟩; dsimp at this; omega
  have hcore_props : ∀ v : Fin (n + 6), 1 ≤ v.val → v.val < n →
      (prodDeg (familyGraph n) (labelFn n) v ≥ 9 ∧ prodDeg (familyGraph n) (labelFn n) v % 2 = 1) ∨
      (prodDeg (familyGraph n) (labelFn n) v ≥ 6 ∧ prodDeg (familyGraph n) (labelFn n) v % 4 = 2) := by
    intro v hv1 hvn
    rw [prodDeg_core hn v hv1 hvn]
    by_cases hlow : 2 * v.val < n
    · left; rw [if_pos hlow]
      exact ⟨by simpa using Nat.pow_le_pow_right (by omega : 0 < 3) (show 2 ≤ v.val + 1 by omega), pow3_odd _⟩
    · right; rw [if_neg hlow]
      have hle : 3 ≤ 3 ^ (v.val - 1) := by simpa using Nat.pow_le_pow_right (by omega : 0 < 3) (show 1 ≤ v.val - 1 by omega)
      have := pow3_odd (v.val - 1); exact ⟨by omega, by omega⟩
  intro u v huv heq
  by_cases hu0 : u.val = 0
  · have hv0 : v.val ≠ 0 := fun h => huv (Fin.ext (by omega))
    rw [show u = ⟨0, by omega⟩ from Fin.ext hu0] at heq
    rcases prodDeg_zero_dvd64 hn with ⟨k, hk⟩
    exact hnot16 v hv0 (by omega)
  · by_cases hv0 : v.val = 0
    · rw [show v = ⟨0, by omega⟩ from Fin.ext hv0] at heq
      rcases prodDeg_zero_dvd64 hn with ⟨k, hk⟩
      exact hnot16 u hu0 (by omega)
    · by_cases hun : u.val < n <;> by_cases hvn : v.val < n
      · rw [prodDeg_core hn u (by omega) hun, prodDeg_core hn v (by omega) hvn] at heq
        by_cases hul : 2 * u.val < n <;> by_cases hvl : 2 * v.val < n <;> simp only [hul, hvl, ↓reduceIte] at heq
        · exact huv (Fin.ext (by have := pow3_inj heq; omega))
        · have := pow3_odd (u.val + 1); omega
        · have := pow3_odd (v.val + 1); omega
        · exact huv (Fin.ext (by have := pow3_inj (show 3 ^ (u.val - 1) = 3 ^ (v.val - 1) by omega); omega))
      · rw [prodDeg_pendant_val hn v (by omega)] at heq
        have := hpend_cases ⟨v.val - n, by omega⟩; dsimp at this
        rcases hcore_props u (by omega) hun with ⟨hge, hmod⟩ | ⟨hge, hmod⟩ <;> omega
      · rw [prodDeg_pendant_val hn u (by omega)] at heq
        have := hpend_cases ⟨u.val - n, by omega⟩; dsimp at this
        rcases hcore_props v (by omega) hvn with ⟨hge, hmod⟩ | ⟨hge, hmod⟩ <;> omega
      · rw [prodDeg_pendant_val hn u (by omega), prodDeg_pendant_val hn v (by omega)] at heq
        have hsub := congrArg Fin.val (hpend_inj ⟨u.val - n, by omega⟩ ⟨v.val - n, by omega⟩ heq)
        dsimp at hsub
        exact huv (Fin.ext (by omega))

theorem target_proof : TargetProp := by
  intro N hN
  have ⟨n, hEq⟩ : ∃ n : Nat, N = n + 6 := ⟨N - 6, by omega⟩
  subst hEq
  have hn : 3 ≤ n := by omega
  refine ⟨familyGraph n, familyGraph_connected hn, familyGraph_cliqueCoverNumberEq hn, ?_⟩
  exact ⟨⟨labelFn n, labeling4_valid hn⟩, fun s' hs' => no_labeling_le3 hn s' hs'⟩

end BaldouskiProblem4_15
