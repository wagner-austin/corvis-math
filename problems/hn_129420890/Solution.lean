import problems.hn_129420890.Statement

namespace EquationalTheoriesHN129420890

open Classical

section ShellOrder

/-- Shell-order enumeration of `Nat × Nat` in non-decreasing order of `max a b`.
Shell `m` occupies indices `[m^2, (m+1)^2)`. -/
def enumPair (k : Nat) : Nat × Nat :=
  let m := Nat.sqrt k
  let r := k - m * m
  if r ≤ m then (r, m) else (m, r - m - 1)

/-- Inverse of `enumPair`. -/
def pairIdx (p : Nat × Nat) : Nat :=
  let m := max p.1 p.2
  if p.2 = m then m * m + p.1 else m * m + m + 1 + p.2

private theorem sq_succ_expand (m : Nat) : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

private theorem sqrt_eq_of_bounds {k m : Nat} (h1 : m * m ≤ k) (h2 : k < (m + 1) * (m + 1)) :
    Nat.sqrt k = m := by
  have hs1 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have hs2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  by_cases hlt : Nat.sqrt k < m
  · have hle : Nat.sqrt k + 1 ≤ m := hlt
    have hsq : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) ≤ m * m := Nat.mul_le_mul hle hle
    omega
  · by_cases hgt : m < Nat.sqrt k
    · have hle : m + 1 ≤ Nat.sqrt k := hgt
      have hsq : (m + 1) * (m + 1) ≤ Nat.sqrt k * Nat.sqrt k := Nat.mul_le_mul hle hle
      omega
    · omega

private theorem sqrt_mono {a b : Nat} (h : a ≤ b) : Nat.sqrt a ≤ Nat.sqrt b := by
  have hs1 : Nat.sqrt a * Nat.sqrt a ≤ a := Nat.sqrt_le a
  have hs2 : b < (Nat.sqrt b + 1) * (Nat.sqrt b + 1) := Nat.lt_succ_sqrt b
  by_cases hgt : Nat.sqrt b < Nat.sqrt a
  · have hle : Nat.sqrt b + 1 ≤ Nat.sqrt a := hgt
    have hsq : (Nat.sqrt b + 1) * (Nat.sqrt b + 1) ≤ Nat.sqrt a * Nat.sqrt a :=
      Nat.mul_le_mul hle hle
    omega
  · omega

private theorem enumPair_pairIdx (p : Nat × Nat) : enumPair (pairIdx p) = p := by
  cases p with
  | mk a b =>
    dsimp only [pairIdx, enumPair]
    have ha : a ≤ max a b := Nat.le_max_left a b
    have hb : b ≤ max a b := Nat.le_max_right a b
    have hmul : (max a b + 1) * (max a b + 1) = max a b * max a b + 2 * max a b + 1 :=
      sq_succ_expand (max a b)
    by_cases hbm : b = max a b
    · rw [if_pos hbm]
      have hsq : Nat.sqrt (max a b * max a b + a) = max a b :=
        sqrt_eq_of_bounds (by omega) (by omega)
      rw [hsq]
      have hsub : max a b * max a b + a - max a b * max a b = a := by omega
      rw [hsub, if_pos ha]
      exact Prod.ext rfl hbm.symm
    · rw [if_neg hbm]
      have ham : a = max a b := by omega
      have hblt : b < max a b := by omega
      have hsq : Nat.sqrt (max a b * max a b + max a b + 1 + b) = max a b :=
        sqrt_eq_of_bounds (by omega) (by omega)
      rw [hsq]
      have hsub : max a b * max a b + max a b + 1 + b - max a b * max a b = max a b + 1 + b := by
        omega
      rw [hsub, if_neg (by omega)]
      exact Prod.ext ham.symm (by omega)

private theorem max_enumPair (k : Nat) : max (enumPair k).1 (enumPair k).2 = Nat.sqrt k := by
  dsimp only [enumPair]
  have h1 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have h2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  have hmul : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) = Nat.sqrt k * Nat.sqrt k + 2 * Nat.sqrt k + 1 :=
    sq_succ_expand (Nat.sqrt k)
  by_cases hle : k - Nat.sqrt k * Nat.sqrt k ≤ Nat.sqrt k
  · rw [if_pos hle]; omega
  · rw [if_neg hle]; omega

private theorem pairIdx_enumPair (k : Nat) : pairIdx (enumPair k) = k := by
  dsimp only [enumPair, pairIdx]
  have h1 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have h2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  have hmul : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) = Nat.sqrt k * Nat.sqrt k + 2 * Nat.sqrt k + 1 :=
    sq_succ_expand (Nat.sqrt k)
  by_cases hle : k - Nat.sqrt k * Nat.sqrt k ≤ Nat.sqrt k
  · rw [if_pos hle]
    have hmax : max (k - Nat.sqrt k * Nat.sqrt k) (Nat.sqrt k) = Nat.sqrt k := by omega
    rw [hmax, if_pos rfl]
    omega
  · rw [if_neg hle]
    have hmax : max (Nat.sqrt k) (k - Nat.sqrt k * Nat.sqrt k - Nat.sqrt k - 1) = Nat.sqrt k := by
      omega
    have hne : k - Nat.sqrt k * Nat.sqrt k - Nat.sqrt k - 1 ≠ Nat.sqrt k := by omega
    rw [hmax, if_neg hne]
    omega

private theorem max_le_of_pairIdx_le {a b a0 b0 : Nat}
    (h : pairIdx (a, b) ≤ pairIdx (a0, b0)) :
    max a b ≤ max a0 b0 := by
  have h1 : max a b = Nat.sqrt (pairIdx (a, b)) := by
    have ht := max_enumPair (pairIdx (a, b))
    rw [enumPair_pairIdx] at ht; exact ht
  have h2 : max a0 b0 = Nat.sqrt (pairIdx (a0, b0)) := by
    have ht := max_enumPair (pairIdx (a0, b0))
    rw [enumPair_pairIdx] at ht; exact ht
  rw [h1, h2]
  exact sqrt_mono h

end ShellOrder

section PartialMagma

/-- Partial magma state separating non-forced edges `N` and forced edges `F`. -/
structure St where
  N : Nat → Nat → Nat → Prop
  F : Nat → Nat → Nat → Prop
  bound : Nat

/-- Combined partial operation graph. -/
def R (s : St) (a b c : Nat) : Prop := s.N a b c ∨ s.F a b c

/-- The 5 left-spine edges of law #129420890 leading to `a = ((sy ◇ (cy ◇ x)) ◇ z)`. -/
def Spine (G : Nat → Nat → Nat → Prop) (a x y z sy cy u t : Nat) : Prop :=
  G y y sy ∧ G sy y cy ∧ G cy x u ∧ G sy u t ∧ G t z a

/-- Full 6-edge forcing witness for `(a, b) ↦ x` in law #129420890. -/
def ForcedWit (G : Nat → Nat → Nat → Prop) (a b x y z sy cy u t : Nat) : Prop :=
  Spine G a x y z sy cy u t ∧ G y z b

/-- Pair `(a, b)` is forced to output `x` under partial graph `G`. -/
def Forced (G : Nat → Nat → Nat → Prop) (a b x : Nat) : Prop :=
  ∃ y z sy cy u t, ForcedWit G a b x y z sy cy u t

/-- Inductive invariant at step `k`. -/
structure Good (k : Nat) (s : St) : Prop where
  N_lt : ∀ a b c, s.N a b c → a < c ∧ b < c
  func_N : ∀ a b c1 c2, s.N a b c1 → s.N a b c2 → c1 = c2
  func_F : ∀ a b c1 c2, s.F a b c1 → s.F a b c2 → c1 = c2
  disj_NF : ∀ a b c1 c2, s.N a b c1 → s.F a b c2 → False
  inj_N : ∀ a1 b1 a2 b2 c, s.N a1 b1 c → s.N a2 b2 c → a1 = a2 ∧ b1 = b2
  F_shape : ∀ a b x, s.F a b x →
    ∃ y z sy cy u t, Spine s.N a x y z sy cy u t ∧ R s y z b
  sound : ∀ a b x y z sy cy u t w,
    ForcedWit (R s) a b x y z sy cy u t → R s a b w → w = x
  bounded : ∀ a b c, R s a b c → a < s.bound ∧ b < s.bound ∧ c < s.bound
  dom_exact : ∀ a b, (∃ c, R s a b c) ↔ pairIdx (a, b) < k

private theorem spine_N_lt {N : Nat → Nat → Nat → Prop}
    (hN_lt : ∀ a b c, N a b c → a < c ∧ b < c)
    {a x y z sy cy u t : Nat} (hs : Spine N a x y z sy cy u t) :
    y < sy ∧ sy < cy ∧ cy < u ∧ x < u ∧ u < t ∧ t < a ∧ z < a :=
  let ⟨h1, h2, h3, h4, h5⟩ := hs
  ⟨(hN_lt _ _ _ h1).1, (hN_lt _ _ _ h2).1, (hN_lt _ _ _ h3).1, (hN_lt _ _ _ h3).2,
   (hN_lt _ _ _ h4).2, (hN_lt _ _ _ h5).1, (hN_lt _ _ _ h5).2⟩

/-- Core spine-in-`N` theorem parameterized only by `N_lt`, `inj_N`, and `F_shape`,
so it applies uniformly to both `s` and `s'` in the forced step. -/
private theorem spine_in_N_of {s : St}
    (hN_lt : ∀ a b c, s.N a b c → a < c ∧ b < c)
    (hinj : ∀ a1 b1 a2 b2 c, s.N a1 b1 c → s.N a2 b2 c → a1 = a2 ∧ b1 = b2)
    (hF_shape : ∀ a b x, s.F a b x →
      ∃ y z sy cy u t, Spine s.N a x y z sy cy u t ∧ R s y z b)
    {a x y z sy cy u t : Nat} (hs : Spine (R s) a x y z sy cy u t) :
    Spine s.N a x y z sy cy u t := by
  have hF_lt : ∀ a b x, s.F a b x → x < a := by
    intro a b x hf
    have ⟨y, z, sy, cy, u, t, hsp, _⟩ := hF_shape a b x hf
    have hl := spine_N_lt hN_lt hsp
    omega
  have ⟨h1, h2, h3, h4, h5⟩ := hs
  have n1 : s.N y y sy := by
    cases h1 with
    | inl hn => exact hn
    | inr hf =>
      exfalso
      have ⟨y', z', sy', cy', u', t', hsp, hyz⟩ := hF_shape y y sy hf
      have hl := spine_N_lt hN_lt hsp
      cases hyz with
      | inl hn' => have heq := hinj _ _ _ _ _ hsp.2.2.2.2 hn'; omega
      | inr hf' => have hl2 := hF_lt _ _ _ hf'; omega
  have n2 : s.N sy y cy := by
    cases h2 with
    | inl hn => exact hn
    | inr hf =>
      exfalso
      have ⟨y', z', sy', cy', u', t', hsp, hyz⟩ := hF_shape sy y cy hf
      have hl := spine_N_lt hN_lt hsp
      have heq := hinj _ _ _ _ _ n1 hsp.2.2.2.2
      cases hyz with
      | inl hn' => have l := hN_lt _ _ _ hn'; omega
      | inr hf' => have l := hF_lt _ _ _ hf'; omega
  have n3 : s.N cy x u := by
    cases h3 with
    | inl hn => exact hn
    | inr hf =>
      exfalso
      have ⟨y', z', sy', cy', u', t', hsp, _⟩ := hF_shape cy x u hf
      have hl := spine_N_lt hN_lt hsp
      have e1 := hinj _ _ _ _ _ n2 hsp.2.2.2.2
      have hsp4 : s.N sy' u' sy := e1.1 ▸ hsp.2.2.2.1
      have e2 := hinj _ _ _ _ _ n1 hsp4
      omega
  have n4 : s.N sy u t := by
    cases h4 with
    | inl hn => exact hn
    | inr hf =>
      exfalso
      have ⟨y', z', sy', cy', u', t', hsp, hyz⟩ := hF_shape sy u t hf
      have hl := spine_N_lt hN_lt hsp
      have l1 := hN_lt _ _ _ n1
      have l2 := hN_lt _ _ _ n2
      have l3 := hN_lt _ _ _ n3
      have heq := hinj _ _ _ _ _ n1 hsp.2.2.2.2
      cases hyz with
      | inl hn' => have e2 := hinj _ _ _ _ _ n3 hn'; omega
      | inr hf' => have l := hF_lt _ _ _ hf'; omega
  have n5 : s.N t z a := by
    cases h5 with
    | inl hn => exact hn
    | inr hf =>
      exfalso
      have ⟨y', z', sy', cy', u', t', hsp, _⟩ := hF_shape t z a hf
      have hl := spine_N_lt hN_lt hsp
      have e1 := hinj _ _ _ _ _ n4 hsp.2.2.2.2
      have hsp4 : s.N sy' u' sy := e1.1 ▸ hsp.2.2.2.1
      have e2 := hinj _ _ _ _ _ n1 hsp4
      omega
  exact ⟨n1, n2, n3, n4, n5⟩

private theorem spine_unique_x {N : Nat → Nat → Nat → Prop}
    (hinj : ∀ a1 b1 a2 b2 c, N a1 b1 c → N a2 b2 c → a1 = a2 ∧ b1 = b2)
    {a x1 y1 z1 sy1 cy1 u1 t1 x2 y2 z2 sy2 cy2 u2 t2 : Nat}
    (hs1 : Spine N a x1 y1 z1 sy1 cy1 u1 t1)
    (hs2 : Spine N a x2 y2 z2 sy2 cy2 u2 t2) : x1 = x2 := by
  have e5 := hinj _ _ _ _ _ hs1.2.2.2.2 hs2.2.2.2.2
  have h4' : N sy2 u2 t1 := e5.1 ▸ hs2.2.2.2.1
  have e4 := hinj _ _ _ _ _ hs1.2.2.2.1 h4'
  have h3' : N cy2 x2 u1 := e4.2 ▸ hs2.2.2.1
  have e3 := hinj _ _ _ _ _ hs1.2.2.1 h3'
  exact e3.2

/-- Adding a forced edge at `enumPair k` preserves `Good (k + 1)`. -/
private theorem step_forced {k : Nat} {s : St} (h : Good k s)
    {x0 y0 z0 sy0 cy0 u0 t0 : Nat}
    (hw : ForcedWit (R s) (enumPair k).1 (enumPair k).2 x0 y0 z0 sy0 cy0 u0 t0) :
    let a0 := (enumPair k).1
    let b0 := (enumPair k).2
    let s' : St :=
      { N := s.N
        F := fun a b c => s.F a b c ∨ (a = a0 ∧ b = b0 ∧ c = x0)
        bound := s.bound }
    Good (k + 1) s' := by
  intro a0 b0 s'
  have hundef : ∀ c, ¬ R s a0 b0 c := by
    intro c hc
    have hlt := (h.dom_exact a0 b0).mp ⟨c, hc⟩
    rw [pairIdx_enumPair] at hlt; omega
  have hsp0 : Spine s.N a0 x0 y0 z0 sy0 cy0 u0 t0 :=
    spine_in_N_of h.N_lt h.inj_N h.F_shape hw.1
  have hbound_x0 : a0 < s.bound ∧ b0 < s.bound ∧ x0 < s.bound :=
    ⟨(h.bounded _ _ _ (Or.inl hsp0.2.2.2.2)).2.2,
     (h.bounded _ _ _ hw.2).2.2,
     (h.bounded _ _ _ (Or.inl hsp0.2.2.1)).2.1⟩
  have hR' : ∀ a b c, R s' a b c ↔ R s a b c ∨ (a = a0 ∧ b = b0 ∧ c = x0) := fun _ _ _ =>
    ⟨fun hr => hr.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => h2.elim (fun h3 => Or.inl (Or.inr h3)) Or.inr),
     fun hr => hr.elim (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inl h2))) (fun h3 => Or.inr (Or.inr h3))⟩
  have hno_larger : ∀ a b c, R s a b c → ¬ (a0 < a ∧ b0 < a) := by
    intro a b c hr hlt
    have hidx : pairIdx (a, b) < k := (h.dom_exact a b).mp ⟨c, hr⟩
    have hle : pairIdx (a, b) ≤ pairIdx (a0, b0) := by rw [pairIdx_enumPair]; omega
    have hmax := max_le_of_pairIdx_le hle
    omega
  have hfunc_F' : ∀ a b c1 c2, s'.F a b c1 → s'.F a b c2 → c1 = c2 := by
    intro a b c1 c2 h1 h2
    cases h1 with
    | inl h1 => cases h2 with
      | inl h2 => exact h.func_F a b c1 c2 h1 h2
      | inr h2 => have ⟨ha, hb, _⟩ := h2; subst ha; subst hb; exact False.elim (hundef c1 (Or.inr h1))
    | inr h1 =>
      have ⟨ha, hb, hc1⟩ := h1; subst ha; subst hb; subst hc1
      cases h2 with
      | inl h2 => exact False.elim (hundef c2 (Or.inr h2))
      | inr h2 => exact h2.2.2.symm
  have hdisj' : ∀ a b c1 c2, s'.N a b c1 → s'.F a b c2 → False := by
    intro a b c1 c2 h1 h2
    cases h2 with
    | inl h2 => exact h.disj_NF a b c1 c2 h1 h2
    | inr h2 => have ⟨ha, hb, _⟩ := h2; subst ha; subst hb; exact hundef c1 (Or.inl h1)
  have hF_shape' : ∀ a b x, s'.F a b x →
      ∃ y z sy cy u t, Spine s'.N a x y z sy cy u t ∧ R s' y z b := by
    intro a b x hf
    cases hf with
    | inl hf =>
      have ⟨y, z, sy, cy, u, t, hsp, hyz⟩ := h.F_shape a b x hf
      exact ⟨y, z, sy, cy, u, t, hsp, (hR' _ _ _).mpr (Or.inl hyz)⟩
    | inr hnew =>
      have ⟨ha, hb, hx⟩ := hnew; subst ha; subst hb; subst hx
      exact ⟨y0, z0, sy0, cy0, u0, t0, hsp0, (hR' _ _ _).mpr (Or.inl hw.2)⟩
  refine
    { N_lt := h.N_lt, func_N := h.func_N, func_F := hfunc_F', disj_NF := hdisj',
      inj_N := h.inj_N, F_shape := hF_shape', sound := ?_, bounded := ?_, dom_exact := ?_ }
  · intro a b x y z sy cy u t w hw' hr
    have ⟨hsp, hyz⟩ := hw'
    have hspN : Spine s'.N a x y z sy cy u t :=
      @spine_in_N_of s' h.N_lt h.inj_N hF_shape' _ _ _ _ _ _ _ _ hsp
    have hl := spine_N_lt h.N_lt hspN
    rw [hR'] at hr hyz
    cases hr with
    | inl hr_old => cases hyz with
      | inl hyz_old =>
        exact h.sound a b x y z sy cy u t w
          ⟨⟨Or.inl hspN.1, Or.inl hspN.2.1, Or.inl hspN.2.2.1, Or.inl hspN.2.2.2.1,
            Or.inl hspN.2.2.2.2⟩, hyz_old⟩ hr_old
      | inr hnew =>
        have ⟨hy, hz, _⟩ := hnew
        exfalso; exact hno_larger a b w hr_old ⟨by omega, by omega⟩
    | inr hnew =>
      have ⟨ha, _, hw_eq⟩ := hnew; subst ha; subst hw_eq
      exact (spine_unique_x h.inj_N hspN hsp0).symm
  · intro a b c hr
    rw [hR'] at hr
    cases hr with
    | inl hr => exact h.bounded a b c hr
    | inr hnew => have ⟨ha, hb, hc⟩ := hnew; subst ha; subst hb; subst hc; exact hbound_x0
  · intro a b
    constructor
    · intro hex
      have ⟨c, hr⟩ := hex
      rw [hR'] at hr
      cases hr with
      | inl hr => have hlt := (h.dom_exact a b).mp ⟨c, hr⟩; omega
      | inr hnew => have ⟨ha, hb, _⟩ := hnew; subst ha; subst hb; rw [pairIdx_enumPair]; omega
    · intro hlt
      by_cases heq : pairIdx (a, b) = k
      · have hp : (a, b) = enumPair k := by rw [← heq, enumPair_pairIdx]
        exact ⟨x0, (hR' a b x0).mpr (Or.inr ⟨congrArg Prod.fst hp, congrArg Prod.snd hp, rfl⟩)⟩
      · have ⟨c, hc⟩ := (h.dom_exact a b).mpr (by omega)
        exact ⟨c, (hR' a b c).mpr (Or.inl hc)⟩

/-- Adding a fresh edge at `enumPair k` when unforced preserves `Good (k + 1)`. -/
private theorem step_fresh {k : Nat} {s : St} (h : Good k s)
    (hunf : ¬ ∃ x, Forced (R s) (enumPair k).1 (enumPair k).2 x) :
    let a0 := (enumPair k).1
    let b0 := (enumPair k).2
    let w0 := max s.bound (max a0 b0 + 1)
    let s' : St :=
      { N := fun a b c => s.N a b c ∨ (a = a0 ∧ b = b0 ∧ c = w0)
        F := s.F
        bound := w0 + 1 }
    Good (k + 1) s' := by
  intro a0 b0 w0 s'
  have hundef : ∀ c, ¬ R s a0 b0 c := by
    intro c hc
    have hlt := (h.dom_exact a0 b0).mp ⟨c, hc⟩
    rw [pairIdx_enumPair] at hlt; omega
  have ha0_lt : a0 < w0 := by omega
  have hb0_lt : b0 < w0 := by omega
  have hfresh : ∀ a b c, R s a b c → a < w0 ∧ b < w0 ∧ c < w0 := by
    intro a b c hr; have hb := h.bounded a b c hr; omega
  have hR' : ∀ a b c, R s' a b c ↔ R s a b c ∨ (a = a0 ∧ b = b0 ∧ c = w0) := fun _ _ _ =>
    ⟨fun hr => hr.elim (fun h1 => h1.elim (fun h2 => Or.inl (Or.inl h2)) Or.inr) (fun h3 => Or.inl (Or.inr h3)),
     fun hr => hr.elim (fun h1 => h1.elim (fun h2 => Or.inl (Or.inl h2)) Or.inr) (fun h3 => Or.inl (Or.inr h3))⟩
  have hno_left_w0 : ∀ b c, ¬ R s' w0 b c := by
    intro b c hr; rw [hR'] at hr
    cases hr with
    | inl hr => have := (hfresh _ _ _ hr).1; omega
    | inr hnew => have := hnew.1; omega
  have hno_right_w0 : ∀ a c, ¬ R s' a w0 c := by
    intro a c hr; rw [hR'] at hr
    cases hr with
    | inl hr => have := (hfresh _ _ _ hr).2.1; omega
    | inr hnew => have := hnew.2.1; omega
  refine
    { N_lt := ?_, func_N := ?_, func_F := h.func_F, disj_NF := ?_,
      inj_N := ?_, F_shape := ?_, sound := ?_, bounded := ?_, dom_exact := ?_ }
  · intro a b c hn
    cases hn with
    | inl hn => exact h.N_lt a b c hn
    | inr hnew => have ⟨ha, hb, hc⟩ := hnew; subst ha; subst hb; subst hc; exact ⟨ha0_lt, hb0_lt⟩
  · intro a b c1 c2 h1 h2
    cases h1 with
    | inl h1 => cases h2 with
      | inl h2 => exact h.func_N a b c1 c2 h1 h2
      | inr h2 => have ⟨ha, hb, _⟩ := h2; subst ha; subst hb; exact False.elim (hundef c1 (Or.inl h1))
    | inr h1 =>
      have ⟨ha, hb, hc1⟩ := h1; subst ha; subst hb; subst hc1
      cases h2 with
      | inl h2 => exact False.elim (hundef c2 (Or.inl h2))
      | inr h2 => exact h2.2.2.symm
  · intro a b c1 c2 h1 h2
    cases h1 with
    | inl h1 => exact h.disj_NF a b c1 c2 h1 h2
    | inr h1 => have ⟨ha, hb, _⟩ := h1; subst ha; subst hb; exact hundef c2 (Or.inr h2)
  · intro a1 b1 a2 b2 c h1 h2
    cases h1 with
    | inl h1 => cases h2 with
      | inl h2 => exact h.inj_N a1 b1 a2 b2 c h1 h2
      | inr h2 => have ⟨_, _, hc⟩ := h2; subst hc; have := (hfresh _ _ _ (Or.inl h1)).2.2; omega
    | inr h1 =>
      have ⟨ha1, hb1, hc1⟩ := h1; subst ha1; subst hb1; subst hc1
      cases h2 with
      | inl h2 => have := (hfresh _ _ _ (Or.inl h2)).2.2; omega
      | inr h2 => exact ⟨h2.1.symm, h2.2.1.symm⟩
  · intro a b x hf
    have ⟨y, z, sy, cy, u, t, ⟨h1, h2, h3, h4, h5⟩, hyz⟩ := h.F_shape a b x hf
    exact ⟨y, z, sy, cy, u, t, ⟨Or.inl h1, Or.inl h2, Or.inl h3, Or.inl h4, Or.inl h5⟩,
      (hR' _ _ _).mpr (Or.inl hyz)⟩
  · intro a b x y z sy cy u t w hw' hr
    have ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hw'
    have h1_old : R s y y sy :=
      ((hR' _ _ _).mp h1).resolve_right (fun hn => hno_left_w0 _ _ (hn.2.2 ▸ h2))
    have h2_old : R s sy y cy :=
      ((hR' _ _ _).mp h2).resolve_right (fun hn => hno_left_w0 _ _ (hn.2.2 ▸ h3))
    have h3_old : R s cy x u :=
      ((hR' _ _ _).mp h3).resolve_right (fun hn => hno_right_w0 _ _ (hn.2.2 ▸ h4))
    have h4_old : R s sy u t :=
      ((hR' _ _ _).mp h4).resolve_right (fun hn => hno_left_w0 _ _ (hn.2.2 ▸ h5))
    have h5_old : R s t z a :=
      ((hR' _ _ _).mp h5).resolve_right (fun hn => hno_left_w0 _ _ (hn.2.2 ▸ hr))
    have h6_old : R s y z b :=
      ((hR' _ _ _).mp h6).resolve_right (fun hn => hno_right_w0 _ _ (hn.2.2 ▸ hr))
    rw [hR'] at hr
    cases hr with
    | inl hr_old =>
      exact h.sound a b x y z sy cy u t w
        ⟨⟨h1_old, h2_old, h3_old, h4_old, h5_old⟩, h6_old⟩ hr_old
    | inr hnew =>
      have ⟨ha, hb, _⟩ := hnew; subst ha; subst hb
      exact False.elim (hunf ⟨x, y, z, sy, cy, u, t,
        ⟨h1_old, h2_old, h3_old, h4_old, h5_old⟩, h6_old⟩)
  · intro a b c hr
    rw [hR'] at hr
    dsimp only [s']
    cases hr with
    | inl hr => have hb := hfresh a b c hr; omega
    | inr hnew => have ⟨ha, hb, hc⟩ := hnew; subst ha; subst hb; subst hc; omega
  · intro a b
    constructor
    · intro hex
      have ⟨c, hr⟩ := hex; rw [hR'] at hr
      cases hr with
      | inl hr => have hlt := (h.dom_exact a b).mp ⟨c, hr⟩; omega
      | inr hnew => have ⟨ha, hb, _⟩ := hnew; subst ha; subst hb; rw [pairIdx_enumPair]; omega
    · intro hlt
      by_cases heq : pairIdx (a, b) = k
      · have hp : (a, b) = enumPair k := by rw [← heq, enumPair_pairIdx]
        exact ⟨w0, (hR' a b w0).mpr (Or.inr ⟨congrArg Prod.fst hp, congrArg Prod.snd hp, rfl⟩)⟩
      · have ⟨c, hc⟩ := (h.dom_exact a b).mpr (by omega)
        exact ⟨c, (hR' a b c).mpr (Or.inl hc)⟩

/-- Initial empty partial magma at step 0. -/
private def initSt : St :=
  { N := fun _ _ _ => False, F := fun _ _ _ => False, bound := 0 }

private theorem initGood : Good 0 initSt where
  N_lt := fun _ _ _ h => False.elim h
  func_N := fun _ _ _ _ h => False.elim h
  func_F := fun _ _ _ _ h => False.elim h
  disj_NF := fun _ _ _ _ h => False.elim h
  inj_N := fun _ _ _ _ _ h => False.elim h
  F_shape := fun _ _ _ h => False.elim h
  sound := fun _ _ _ _ _ _ _ _ _ _ hw _ =>
    False.elim (by cases hw.2 with | inl h => exact h | inr h => exact h)
  bounded := fun _ _ _ h =>
    False.elim (by cases h with | inl h => exact h | inr h => exact h)
  dom_exact := fun _ _ =>
    ⟨fun ⟨_, h⟩ => False.elim (by cases h with | inl h => exact h | inr h => exact h),
     fun h => False.elim (Nat.not_lt_zero _ h)⟩

/-- One greedy extension step from stage `k` to `k + 1`. -/
private noncomputable def nextSt (k : Nat) (s : St) : St :=
  let a0 := (enumPair k).1
  let b0 := (enumPair k).2
  if hf : ∃ x, Forced (R s) a0 b0 x then
    let x0 := Classical.choose hf
    { N := s.N, F := fun a b c => s.F a b c ∨ (a = a0 ∧ b = b0 ∧ c = x0), bound := s.bound }
  else
    let w0 := max s.bound (max a0 b0 + 1)
    { N := fun a b c => s.N a b c ∨ (a = a0 ∧ b = b0 ∧ c = w0), F := s.F, bound := w0 + 1 }

/-- Sequence of partial magmas along the shell-order completion. -/
private noncomputable def stage : Nat → St
  | 0 => initSt
  | k + 1 => nextSt k (stage k)

private theorem stage_good : ∀ k, Good k (stage k)
  | 0 => initGood
  | k + 1 => by
    have ih := stage_good k
    dsimp only [stage, nextSt]
    by_cases hf : ∃ x, Forced (R (stage k)) (enumPair k).1 (enumPair k).2 x
    · rw [dif_pos hf]
      have ⟨y0, z0, sy0, cy0, u0, t0, hw⟩ := Classical.choose_spec hf
      exact step_forced ih hw
    · rw [dif_neg hf]
      exact step_fresh ih hf

private theorem stage_mono_step (k a b c : Nat) :
    R (stage k) a b c → R (stage (k + 1)) a b c := by
  intro hr
  dsimp only [stage, nextSt]
  by_cases hfc : ∃ x, Forced (R (stage k)) (enumPair k).1 (enumPair k).2 x
  · rw [dif_pos hfc]
    cases hr with
    | inl hn => exact Or.inl hn
    | inr hf => exact Or.inr (Or.inl hf)
  · rw [dif_neg hfc]
    cases hr with
    | inl hn => exact Or.inl (Or.inl hn)
    | inr hf => exact Or.inr hf

private theorem stage_mono {k1 k2 a b c : Nat} (hle : k1 ≤ k2) :
    R (stage k1) a b c → R (stage k2) a b c := by
  induction hle with
  | refl => exact id
  | step _ ih => intro hr; exact stage_mono_step _ _ _ _ (ih hr)

/-- Total limit magma operation on `Nat`. -/
private noncomputable def limOp (a b : Nat) : Nat :=
  Classical.choose (((stage_good (pairIdx (a, b) + 1)).dom_exact a b).mpr (Nat.lt_succ_self _))

private theorem limOp_graph (a b : Nat) : R (stage (pairIdx (a, b) + 1)) a b (limOp a b) :=
  Classical.choose_spec (((stage_good (pairIdx (a, b) + 1)).dom_exact a b).mpr (Nat.lt_succ_self _))

private theorem limOp_in_stage {k a b : Nat} (hk : pairIdx (a, b) < k) :
    R (stage k) a b (limOp a b) :=
  stage_mono (Nat.succ_le_of_lt hk) (limOp_graph a b)

/-- `limOp` satisfies Equation #129420890 everywhere on `Nat`. -/
private theorem limOp_eq129420890 : Eq129420890 limOp := by
  intro x y z
  let sy := limOp y y
  let cy := limOp sy y
  let u := limOp cy x
  let t := limOp sy u
  let a := limOp t z
  let b := limOp y z
  let w := limOp a b
  let K :=
    max (pairIdx (y, y))
      (max (pairIdx (sy, y))
        (max (pairIdx (cy, x))
          (max (pairIdx (sy, u))
            (max (pairIdx (t, z))
              (max (pairIdx (y, z)) (pairIdx (a, b))))))) + 1
  have h1 : R (stage K) y y sy := limOp_in_stage (by omega)
  have h2 : R (stage K) sy y cy := limOp_in_stage (by omega)
  have h3 : R (stage K) cy x u := limOp_in_stage (by omega)
  have h4 : R (stage K) sy u t := limOp_in_stage (by omega)
  have h5 : R (stage K) t z a := limOp_in_stage (by omega)
  have h6 : R (stage K) y z b := limOp_in_stage (by omega)
  have h7 : R (stage K) a b w := limOp_in_stage (by omega)
  exact ((stage_good K).sound a b x y z sy cy u t w ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ h7).symm

/-- `limOp` fails `EqHN` at `(0, 0, 0)` because `0 < limOp 0 v` for every `v`. -/
private theorem limOp_not_eqHN : ¬ EqHN limOp := by
  intro hHN
  let v := limOp (limOp (limOp (limOp 0 0) 0) 0) (limOp (limOp (limOp 0 0) 0) 0)
  have h0 : 0 = limOp 0 v := hHN 0 0 0
  have hg := stage_good (pairIdx (0, v) + 1)
  have hr : R (stage (pairIdx (0, v) + 1)) 0 v (limOp 0 v) := limOp_graph 0 v
  cases hr with
  | inl hn =>
    have hpos : 0 < limOp 0 v := (hg.N_lt 0 v (limOp 0 v) hn).1
    omega
  | inr hf =>
    have ⟨_, _, _, _, _, _, hsp, _⟩ := hg.F_shape 0 v (limOp 0 v) hf
    have hl := spine_N_lt hg.N_lt hsp
    omega

end PartialMagma

/-- Complete unconditional refutation of `Eq129420890 → EqHN` over all magmas. -/
theorem target_proof : TargetProp := by
  intro hall
  exact limOp_not_eqHN (hall Nat limOp limOp_eq129420890)

end EquationalTheoriesHN129420890
