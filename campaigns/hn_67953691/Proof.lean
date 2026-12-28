import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Statement

/-!
# Infinite Non-Ward Countermodel for Higman–Neumann Law #67953691

Proves `HN67953691.TargetProp`: there exists an infinite magma `(ℕ, ◇)` satisfying
Equation 67953691 (`x = (y ◇ y) ◇ (y ◇ ((x ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z)))`) that violates
`Equation42323216` (`E_HN`), unipotence `Equation40`, and group-division representability.

Construction: 1-step greedy partial-magma extension on `ℕ` starting from the closed-world 2-edge
seed `{0 ◇ 0 = 2, 1 ◇ 1 = 3}` with disjoint `free` and `forced` triples bounded by `bound : ℕ`
and mutually inductive invariants, totalized via `Nat.unpair`.
-/

namespace HN67953691

open Classical

private structure PartialMagma where
  bound  : ℕ
  free   : ℕ → ℕ → ℕ → Prop
  forced : ℕ → ℕ → ℕ → Prop

private def PartialMagma.rel (S : PartialMagma) (u v w : ℕ) : Prop :=
  S.free u v w ∨ S.forced u v w

private def PartialMagma.isSq (S : PartialMagma) (w : ℕ) : Prop :=
  ∃ u, S.free u u w

private def PartialMagma.isNdf (S : PartialMagma) (w : ℕ) : Prop :=
  ∃ u v, u ≠ v ∧ S.free u v w

private def PartialMagma.isCube (S : PartialMagma) (w : ℕ) : Prop :=
  ∃ y s, S.free y y s ∧ S.free s y w

private def PartialMagma.isCz (S : PartialMagma) (w : ℕ) : Prop :=
  ∃ c z, S.isCube c ∧ S.free c z w

private def PartialMagma.isD (S : PartialMagma) (w a0 b0 : ℕ) : Prop :=
  ∃ s c z xz cz,
    S.rel a0 a0 s ∧ S.rel s a0 c ∧ S.rel w z xz ∧ S.rel c z cz ∧ S.rel xz cz b0

private structure Valid (S : PartialMagma) : Prop where
  free_bound : ∀ u v w, S.free u v w → u < S.bound ∧ v < S.bound ∧ w < S.bound
  forced_bound : ∀ u v w, S.forced u v w → u < S.bound ∧ v < S.bound ∧ w < S.bound
  free_inj : ∀ u1 v1 u2 v2 w, S.free u1 v1 w → S.free u2 v2 w → u1 = u2 ∧ v1 = v2
  free_lt : ∀ u v w, S.free u v w → u < w ∧ v < w
  forced_lt : ∀ u v w, S.forced u v w → u < v ∧ w < v
  forced_sq : ∀ u v w, S.forced u v w → S.isSq u
  forced_ndf : ∀ u v w, S.forced u v w → S.isNdf v
  forced_v_uniq : ∀ u1 w1 u2 w2 v, S.forced u1 v w1 → S.forced u2 v w2 → u1 = u2 ∧ w1 = w2
  forced_parent : ∀ u v w a0 b0, S.forced u v w → S.free a0 b0 v →
    S.free a0 a0 u ∧ S.isD w a0 b0
  func : ∀ u v w1 w2, S.rel u v w1 → S.rel u v w2 → w1 = w2
  right_inj : ∀ u1 u2 v w, S.rel u1 v w → S.rel u2 v w → u1 = u2
  law : ∀ x y z s c xz cz d e,
    S.rel y y s → S.rel s y c → S.rel x z xz → S.rel c z cz →
    S.rel xz cz d → S.rel y d e → S.rel s e x
  d_inj : ∀ w1 w2 a0 b0, S.isD w1 a0 b0 → S.isD w2 a0 b0 → w1 = w2
  no_cube_is_d : ∀ w a0 c1, S.isCube c1 → ¬ S.isD w a0 c1
  sq_d : ∀ y s1 w a0, S.rel y y s1 → S.isD w a0 s1 →
    a0 < y ∧ ∀ s2 c2, S.rel a0 a0 s2 → S.rel s2 a0 c2 → w = c2
  cube_w_d : ∀ a0 s1 c1 b0, S.rel a0 a0 s1 → S.rel s1 a0 c1 → S.isD c1 a0 b0 → S.isSq b0
  d_free_right_cz : ∀ w a0 b0 p q, S.isD w a0 b0 → S.free p q b0 → S.isCz q
  d_cube_not_cz : ∀ w a0 b0, S.isCube w → S.isD w a0 b0 → ¬ S.isCz b0
  d_never_forced : ∀ a0 s c w z xz cz b0,
    S.rel a0 a0 s → S.rel s a0 c → S.rel w z xz → S.rel c z cz → ¬ S.forced xz cz b0
  no_forced_cube_on_d : ∀ u v w x1 a0, S.forced u v w → S.isCube w → ¬ S.isD x1 a0 v
  no_t5 : ∀ a0 s2 x1 b0 x2, S.isCube a0 → S.rel a0 a0 s2 → S.isD x1 a0 b0 →
    ¬ S.forced x2 b0 s2
  no_t6 : ∀ a0 s1 s2 c2 x1 b0 x2 z2,
    S.rel a0 a0 s1 → S.rel s1 s1 s2 → S.rel s2 s1 c2 →
    S.isD x1 a0 b0 → S.rel x2 z2 a0 → ¬ S.rel c2 z2 b0

/-! ### Elementary helper lemmas on `Valid S` -/

private lemma Valid.rel_bound {S : PartialMagma} (hV : Valid S) {u v w : ℕ}
    (h : S.rel u v w) : u < S.bound ∧ v < S.bound ∧ w < S.bound :=
  h.elim (hV.free_bound u v w) (hV.forced_bound u v w)

private lemma Valid.diag_free {S : PartialMagma} (hV : Valid S) {u w : ℕ}
    (h : S.rel u u w) : S.free u u w :=
  h.elim id fun hf => absurd (hV.forced_lt u u w hf).1 (lt_irrefl u)

private lemma Valid.not_sq_ndf {S : PartialMagma} (hV : Valid S) {w : ℕ}
    (hsq : S.isSq w) (hndf : S.isNdf w) : False := by
  rcases hsq with ⟨u, hu⟩
  rcases hndf with ⟨u1, v1, hne, h1⟩
  rcases hV.free_inj u u u1 v1 w hu h1 with ⟨rfl, rfl⟩
  exact hne rfl

private lemma Valid.cube_ndf {S : PartialMagma} (hV : Valid S) {w : ℕ}
    (hc : S.isCube w) : S.isNdf w := by
  rcases hc with ⟨y, s, hs, hc⟩
  refine ⟨s, y, ?_, hc⟩
  have := (hV.free_lt y y s hs).1
  omega

private lemma Valid.not_sq_cube {S : PartialMagma} (hV : Valid S) {w : ℕ}
    (hsq : S.isSq w) (hc : S.isCube w) : False :=
  hV.not_sq_ndf hsq (hV.cube_ndf hc)

private lemma Valid.not_cube_cz {S : PartialMagma} (hV : Valid S) {w : ℕ}
    (hc : S.isCube w) (hcz : S.isCz w) : False := by
  rcases hc with ⟨y, s, hs, hcw⟩
  rcases hcz with ⟨c, z, hcc, hczw⟩
  rcases hV.free_inj s y c z w hcw hczw with ⟨rfl, _⟩
  exact hV.not_sq_cube ⟨y, hs⟩ hcc

private lemma Valid.cube_free {S : PartialMagma} (hV : Valid S) {y s c : ℕ}
    (hs : S.rel y y s) (hc : S.rel s y c) : S.free y y s ∧ S.free s y c := by
  have hsf := hV.diag_free hs
  refine ⟨hsf, hc.elim id fun hf => ?_⟩
  have h1 := (hV.free_lt y y s hsf).1
  have h2 := (hV.forced_lt s y c hf).1
  omega

private lemma Valid.cz_free {S : PartialMagma} (hV : Valid S) {c z cz : ℕ}
    (hc : S.isCube c) (h : S.rel c z cz) : S.free c z cz :=
  h.elim id fun hf => absurd (hV.forced_sq c z cz hf) (fun hsq => hV.not_sq_cube hsq hc)

private lemma Valid.isD_bound {S : PartialMagma} (hV : Valid S) {w a0 b0 : ℕ}
    (hd : S.isD w a0 b0) : w < S.bound ∧ a0 < S.bound ∧ b0 < S.bound := by
  rcases hd with ⟨s, c, z, xz, cz, hs, _, hxz, _, hb0⟩
  exact ⟨(hV.rel_bound hxz).1, (hV.rel_bound hs).1, (hV.rel_bound hb0).2.2⟩

private lemma Valid.d_is_free {S : PartialMagma} (hV : Valid S) {a0 s c w z xz cz b0 : ℕ}
    (hs : S.rel a0 a0 s) (hc : S.rel s a0 c) (hxz : S.rel w z xz)
    (hcz : S.rel c z cz) (hb0 : S.rel xz cz b0) : S.free xz cz b0 :=
  hb0.elim id fun hf => absurd hf (hV.d_never_forced a0 s c w z xz cz b0 hs hc hxz hcz)

/-! ### 1-Step Greedy Extension -/

private abbrev fr (S : PartialMagma) (a b : ℕ) : ℕ := max S.bound (max a b + 1)

private noncomputable def stepAux (S : PartialMagma) (a b : ℕ) : PartialMagma where
  bound  := fr S a b + 1
  free   := fun u v w => S.free u v w ∨ (u = a ∧ v = b ∧ w = fr S a b)
  forced := fun u v w => S.forced u v w ∨ (v = fr S a b ∧ S.rel a a u ∧ S.isD w a b)

private noncomputable def step (S : PartialMagma) (a b : ℕ) : PartialMagma :=
  if ∃ w, S.rel a b w then S else stepAux S a b

section StepProof

private lemma bound_le_fr (S : PartialMagma) (a b : ℕ) : S.bound ≤ fr S a b := le_max_left _ _
private lemma a_lt_fr (S : PartialMagma) (a b : ℕ) : a < fr S a b :=
  lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left a b)) (le_max_right _ _)
private lemma b_lt_fr (S : PartialMagma) (a b : ℕ) : b < fr S a b :=
  lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right a b)) (le_max_right _ _)

private lemma rel_lt_fr {S : PartialMagma} (a b : ℕ) (hV : Valid S) {u v w : ℕ} (h : S.rel u v w) :
    u < fr S a b ∧ v < fr S a b ∧ w < fr S a b := by
  rcases hV.rel_bound h with ⟨hu, hv, hw⟩
  have hb := bound_le_fr S a b
  exact ⟨lt_of_lt_of_le hu hb, lt_of_lt_of_le hv hb, lt_of_lt_of_le hw hb⟩

private lemma stepAux_rel_mono {S : PartialMagma} {a b u v w : ℕ} (h : S.rel u v w) :
    (stepAux S a b).rel u v w :=
  h.elim (fun hf => Or.inl (Or.inl hf)) (fun hf => Or.inr (Or.inl hf))

private lemma stepAux_isSq_mono {S : PartialMagma} {a b w : ℕ} (h : S.isSq w) :
    (stepAux S a b).isSq w :=
  let ⟨u, hu⟩ := h; ⟨u, Or.inl hu⟩

private lemma stepAux_isNdf_mono {S : PartialMagma} {a b w : ℕ} (h : S.isNdf w) :
    (stepAux S a b).isNdf w :=
  let ⟨u, v, hne, huv⟩ := h; ⟨u, v, hne, Or.inl huv⟩

private lemma stepAux_isCube_mono {S : PartialMagma} {a b w : ℕ} (h : S.isCube w) :
    (stepAux S a b).isCube w :=
  let ⟨y, s, hs, hc⟩ := h; ⟨y, s, Or.inl hs, Or.inl hc⟩

private lemma stepAux_isCz_mono {S : PartialMagma} {a b w : ℕ} (h : S.isCz w) :
    (stepAux S a b).isCz w :=
  let ⟨c, z, hc, hcz⟩ := h; ⟨c, z, stepAux_isCube_mono hc, Or.inl hcz⟩

private lemma stepAux_isD_mono {S : PartialMagma} {a b w a0 b0 : ℕ} (h : S.isD w a0 b0) :
    (stepAux S a b).isD w a0 b0 := by
  rcases h with ⟨s, c, z, xz, cz, h1, h2, h3, h4, h5⟩
  exact ⟨s, c, z, xz, cz, stepAux_rel_mono h1, stepAux_rel_mono h2,
    stepAux_rel_mono h3, stepAux_rel_mono h4, stepAux_rel_mono h5⟩

private lemma stepAux_no_left_fr {S : PartialMagma} {a b v w : ℕ} (hV : Valid S)
    (h : (stepAux S a b).rel (fr S a b) v w) : False := by
  rcases h with (hf | ⟨ha, _, _⟩) | (hf | ⟨_, haa, _⟩)
  · exact absurd (rel_lt_fr a b hV (Or.inl hf)).1 (lt_irrefl _)
  · exact absurd ha (ne_of_gt (a_lt_fr S a b))
  · exact absurd (rel_lt_fr a b hV (Or.inr hf)).1 (lt_irrefl _)
  · exact absurd (rel_lt_fr a b hV haa).2.2 (lt_irrefl _)

private lemma stepAux_isSq_iff {S : PartialMagma} {a b w : ℕ} :
    (stepAux S a b).isSq w ↔ S.isSq w ∨ (w = fr S a b ∧ a = b) := by
  constructor
  · rintro ⟨u, hu | ⟨hua, hub, hwf⟩⟩
    · exact Or.inl ⟨u, hu⟩
    · exact Or.inr ⟨hwf, hua.symm.trans hub⟩
  · rintro (⟨u, hu⟩ | ⟨rfl, hab⟩)
    · exact ⟨u, Or.inl hu⟩
    · exact ⟨a, Or.inr ⟨rfl, hab, rfl⟩⟩

private lemma stepAux_isCube_iff {S : PartialMagma} {a b w : ℕ} (hV : Valid S) :
    (stepAux S a b).isCube w ↔ S.isCube w ∨ (w = fr S a b ∧ S.free b b a) := by
  constructor
  · rintro ⟨y, s, hs | ⟨hya, hyb, hsf⟩, hc | ⟨hsa, hyb2, hwf⟩⟩
    · exact Or.inl ⟨y, s, hs, hc⟩
    · subst hsa; subst hyb2; exact Or.inr ⟨hwf, hs⟩
    · subst hsf; exact False.elim (stepAux_no_left_fr hV (Or.inl (Or.inl hc)))
    · have := a_lt_fr S a b; omega
  · rintro (⟨y, s, hs, hc⟩ | ⟨rfl, hba⟩)
    · exact ⟨y, s, Or.inl hs, Or.inl hc⟩
    · exact ⟨b, a, Or.inl hba, Or.inr ⟨rfl, rfl, rfl⟩⟩

private lemma stepAux_isCz_iff {S : PartialMagma} {a b w : ℕ} (hV : Valid S) :
    (stepAux S a b).isCz w ↔ S.isCz w ∨ (w = fr S a b ∧ S.isCube a) := by
  constructor
  · rintro ⟨c, z, hc, hcz | ⟨hca, _, hwf⟩⟩
    · rcases (stepAux_isCube_iff hV).mp hc with hco | ⟨hcf, _⟩
      · exact Or.inl ⟨c, z, hco, hcz⟩
      · subst hcf; exact False.elim (stepAux_no_left_fr hV (Or.inl (Or.inl hcz)))
    · rcases (stepAux_isCube_iff hV).mp hc with hco | ⟨hcf, _⟩
      · subst hca; exact Or.inr ⟨hwf, hco⟩
      · have := a_lt_fr S a b; omega
  · rintro (⟨c, z, hc, hcz⟩ | ⟨rfl, hca⟩)
    · exact ⟨c, z, stepAux_isCube_mono hc, Or.inl hcz⟩
    · exact ⟨a, b, stepAux_isCube_mono hca, Or.inr ⟨rfl, rfl, rfl⟩⟩

private lemma stepAux_diag_free {S : PartialMagma} {a b u w : ℕ} (hV : Valid S)
    (h : (stepAux S a b).rel u u w) : (stepAux S a b).free u u w := by
  rcases h with hf | (hf | ⟨huf, haa, _⟩)
  · exact hf
  · exact absurd (hV.forced_lt u u w hf).1 (lt_irrefl u)
  · have := (rel_lt_fr a b hV haa).2.2; omega

private lemma stepAux_cube_free {S : PartialMagma} {a b y s c : ℕ} (hV : Valid S)
    (hs : (stepAux S a b).rel y y s) (hc : (stepAux S a b).rel s y c) :
    S.free y y s ∧ (stepAux S a b).free s y c := by
  have hsf := stepAux_diag_free hV hs
  have hsf_old : S.free y y s := by
    rcases hsf with ho | ⟨_, _, hfr⟩
    · exact ho
    · subst hfr; exact False.elim (stepAux_no_left_fr hV hc)
  refine ⟨hsf_old, hc.elim id fun hf => ?_⟩
  rcases hf with ho | ⟨hyf, _, _⟩
  · have := (hV.free_lt y y s hsf_old).1
    have := (hV.forced_lt s y c ho).1
    omega
  · have := (rel_lt_fr a b hV (Or.inl hsf_old)).1; omega

/-- Core classification of `isD` after 1 greedy step: every new `isD` tuple has `b0 = fr S a b`. -/
private lemma stepAux_isD_iff {S : PartialMagma} {a b w a0 b0 : ℕ}
    (hV : Valid S) (hundef : ∀ w, ¬ S.rel a b w) :
    (stepAux S a b).isD w a0 b0 ↔
      S.isD w a0 b0 ∨
      (b0 = fr S a b ∧ ∃ s c z, S.free a0 a0 s ∧ S.free s a0 c ∧ S.rel w z a ∧ S.free c z b) := by
  constructor
  · rintro ⟨s, c, z, xz, cz, hs, hc, hxz, hcz, hb0⟩
    rcases stepAux_cube_free hV hs hc with ⟨hs_old, hc_free⟩
    have hc_old : S.free s a0 c := by
      rcases hc_free with ho | ⟨_, _, hfr⟩
      · exact ho
      · subst hfr; exact False.elim (stepAux_no_left_fr hV hcz)
    have hcube_c : S.isCube c := ⟨a0, s, hs_old, hc_old⟩
    have hcz_free : (stepAux S a b).free c z cz := by
      rcases hcz with hf | (ho | ⟨_, haa, _⟩)
      · exact hf
      · exact absurd (hV.forced_sq c z cz ho) (fun hsq => hV.not_sq_cube hsq hcube_c)
      · exact absurd ⟨a, hV.diag_free haa⟩ (fun hsq => hV.not_sq_cube hsq hcube_c)
    rcases hcz_free with hcz_old | ⟨hca, hzb, hczf⟩
    · have hz_lt : z < fr S a b := (rel_lt_fr a b hV (Or.inl hcz_old)).2.1
      have hxz_old : S.rel w z xz := by
        rcases hxz with (ho | ⟨_, _, hfr⟩) | (ho | ⟨hfr, _, _⟩)
        · exact Or.inl ho
        · subst hfr; exact False.elim (stepAux_no_left_fr hV hb0)
        · exact Or.inr ho
        · omega
      have hcz_lt : cz < fr S a b := (rel_lt_fr a b hV (Or.inl hcz_old)).2.2
      rcases hb0 with (ho | ⟨hxza, hczb, hb0f⟩) | (ho | ⟨hfr, _, _⟩)
      · exact Or.inl ⟨s, c, z, xz, cz, Or.inl hs_old, Or.inl hc_old, hxz_old, Or.inl hcz_old, Or.inl ho⟩
      · subst hxza; subst hczb; exact Or.inr ⟨hb0f, s, c, z, hs_old, hc_old, hxz_old, hcz_old⟩
      · exact Or.inl ⟨s, c, z, xz, cz, Or.inl hs_old, Or.inl hc_old, hxz_old, Or.inl hcz_old, Or.inr ho⟩
      · omega
    · subst c; subst z; subst cz
      rcases hb0 with (ho | ⟨_, hbf, _⟩) | (ho | ⟨_, haa, hdb0⟩)
      · exact absurd (rel_lt_fr a b hV (Or.inl ho)).2.1 (lt_irrefl _)
      · have := b_lt_fr S a b; omega
      · exact absurd (rel_lt_fr a b hV (Or.inr ho)).2.1 (lt_irrefl _)
      · have hxz_old : S.rel w b xz := by
          rcases hxz with (ho | ⟨_, _, hfr⟩) | (ho | ⟨hfr, _, _⟩)
          · exact Or.inl ho
          · have := (rel_lt_fr a b hV haa).2.2; omega
          · exact Or.inr ho
          · have := b_lt_fr S a b; omega
        rcases hxz_old with hxz_free | hxz_forced
        · rcases hV.free_inj w b a a xz hxz_free (hV.diag_free haa) with ⟨_, hba⟩
          rw [hba] at hundef; exact absurd haa (hundef xz)
        · exact absurd hxz_forced (hV.no_t5 a xz b0 b w hcube_c haa hdb0)
  · rintro (hd | ⟨rfl, s, c, z, hs, hc, hxz, hcz⟩)
    · exact stepAux_isD_mono hd
    · exact ⟨s, c, z, a, b, Or.inl (Or.inl hs), Or.inl (Or.inl hc),
        stepAux_rel_mono hxz, Or.inl (Or.inl hcz), Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)⟩

private lemma stepAux_valid {S : PartialMagma} {a b : ℕ}
    (hV : Valid S) (hundef : ∀ w, ¬ S.rel a b w) :
    Valid (stepAux S a b) := by
  let S' := stepAux S a b
  have hS'b : S'.bound = fr S a b + 1 := rfl
  have hb_le : S.bound ≤ fr S a b := bound_le_fr S a b
  have ha_lt : a < fr S a b := a_lt_fr S a b
  have hb_lt : b < fr S a b := b_lt_fr S a b
  have hfree_bound : ∀ u v w, S'.free u v w → u < S'.bound ∧ v < S'.bound ∧ w < S'.bound := by
    rintro u v w (ho | ⟨hu, hv, hw⟩)
    · rcases rel_lt_fr a b hV (Or.inl ho) with ⟨h1, h2, h3⟩; omega
    · omega
  have hforced_bound : ∀ u v w, S'.forced u v w → u < S'.bound ∧ v < S'.bound ∧ w < S'.bound := by
    rintro u v w (ho | ⟨hv, haa, hd⟩)
    · rcases rel_lt_fr a b hV (Or.inr ho) with ⟨h1, h2, h3⟩; omega
    · have hu := (rel_lt_fr a b hV haa).2.2
      have hw := lt_of_lt_of_le (hV.isD_bound hd).1 hb_le
      omega
  have hfree_inj : ∀ u1 v1 u2 v2 w, S'.free u1 v1 w → S'.free u2 v2 w → u1 = u2 ∧ v1 = v2 := by
    rintro u1 v1 u2 v2 w (h1 | ⟨hu1, hv1, hw1⟩) (h2 | ⟨hu2, hv2, hw2⟩)
    · exact hV.free_inj u1 v1 u2 v2 w h1 h2
    · have := (rel_lt_fr a b hV (Or.inl h1)).2.2; omega
    · have := (rel_lt_fr a b hV (Or.inl h2)).2.2; omega
    · exact ⟨hu1.trans hu2.symm, hv1.trans hv2.symm⟩
  have hfree_lt : ∀ u v w, S'.free u v w → u < w ∧ v < w := by
    rintro u v w (ho | ⟨hu, hv, hw⟩)
    · exact hV.free_lt u v w ho
    · omega
  have hforced_lt : ∀ u v w, S'.forced u v w → u < v ∧ w < v := by
    rintro u v w (ho | ⟨hv, haa, hd⟩)
    · exact hV.forced_lt u v w ho
    · have hu := (rel_lt_fr a b hV haa).2.2
      have hw := lt_of_lt_of_le (hV.isD_bound hd).1 hb_le
      omega
  have hforced_sq : ∀ u v w, S'.forced u v w → S'.isSq u := by
    rintro u v w (ho | ⟨_, haa, _⟩)
    · exact stepAux_isSq_mono (hV.forced_sq u v w ho)
    · exact ⟨a, Or.inl (hV.diag_free haa)⟩
  have hforced_ndf : ∀ u v w, S'.forced u v w → S'.isNdf v := by
    rintro u v w (ho | ⟨hv, haa, _⟩)
    · exact stepAux_isNdf_mono (hV.forced_ndf u v w ho)
    · refine ⟨a, b, ?_, Or.inr ⟨rfl, rfl, hv⟩⟩
      intro hab; rw [← hab] at hundef; exact hundef u haa
  have hforced_v_uniq : ∀ u1 w1 u2 w2 v, S'.forced u1 v w1 → S'.forced u2 v w2 →
      u1 = u2 ∧ w1 = w2 := by
    rintro u1 w1 u2 w2 v (h1 | ⟨hv1, ha1, hd1⟩) (h2 | ⟨hv2, ha2, hd2⟩)
    · exact hV.forced_v_uniq u1 w1 u2 w2 v h1 h2
    · have := (rel_lt_fr a b hV (Or.inr h1)).2.1; omega
    · have := (rel_lt_fr a b hV (Or.inr h2)).2.1; omega
    · exact ⟨hV.func a a u1 u2 ha1 ha2, hV.d_inj w1 w2 a b hd1 hd2⟩
  have hforced_parent : ∀ u v w a0 b0, S'.forced u v w → S'.free a0 b0 v →
      S'.free a0 a0 u ∧ S'.isD w a0 b0 := by
    rintro u v w a0 b0 (hf | ⟨hv, haa, hd⟩) (hp | ⟨ha0, hb0, hvf⟩)
    · rcases hV.forced_parent u v w a0 b0 hf hp with ⟨h1, h2⟩
      exact ⟨Or.inl h1, stepAux_isD_mono h2⟩
    · have := (rel_lt_fr a b hV (Or.inr hf)).2.1; omega
    · have := (rel_lt_fr a b hV (Or.inl hp)).2.2; omega
    · rw [ha0, hb0]; exact ⟨Or.inl (hV.diag_free haa), stepAux_isD_mono hd⟩
  have hfunc : ∀ u v w1 w2, S'.rel u v w1 → S'.rel u v w2 → w1 = w2 := by
    rintro u v w1 w2 (h1 | h1) (h2 | h2)
    · rcases h1 with h1o | ⟨hu1, hv1, hw1⟩ <;> rcases h2 with h2o | ⟨hu2, hv2, hw2⟩
      · exact hV.func u v w1 w2 (Or.inl h1o) (Or.inl h2o)
      · rw [hu2, hv2] at h1o; exact False.elim (hundef w1 (Or.inl h1o))
      · rw [hu1, hv1] at h2o; exact False.elim (hundef w2 (Or.inl h2o))
      · exact hw1.trans hw2.symm
    · rcases h1 with h1o | ⟨hu1, hv1, _⟩ <;> rcases h2 with h2o | ⟨hv2, _, _⟩
      · exact hV.func u v w1 w2 (Or.inl h1o) (Or.inr h2o)
      · have := (rel_lt_fr a b hV (Or.inl h1o)).2.1; omega
      · rw [hu1, hv1] at h2o; exact False.elim (hundef w2 (Or.inr h2o))
      · omega
    · rcases h1 with h1o | ⟨hv1, _, _⟩ <;> rcases h2 with h2o | ⟨hu2, hv2, _⟩
      · exact hV.func u v w1 w2 (Or.inr h1o) (Or.inl h2o)
      · rw [hu2, hv2] at h1o; exact False.elim (hundef w1 (Or.inr h1o))
      · have := (rel_lt_fr a b hV (Or.inl h2o)).2.1; omega
      · omega
    · rcases h1 with h1o | ⟨hv1, _, hd1⟩ <;> rcases h2 with h2o | ⟨hv2, _, hd2⟩
      · exact hV.func u v w1 w2 (Or.inr h1o) (Or.inr h2o)
      · have := (rel_lt_fr a b hV (Or.inr h1o)).2.1; omega
      · have := (rel_lt_fr a b hV (Or.inr h2o)).2.1; omega
      · exact hV.d_inj w1 w2 a b hd1 hd2
  have hright_inj : ∀ u1 u2 v w, S'.rel u1 v w → S'.rel u2 v w → u1 = u2 := by
    rintro u1 u2 v w (h1 | h1) (h2 | h2)
    · rcases h1 with h1o | ⟨hu1, _, hw1⟩ <;> rcases h2 with h2o | ⟨hu2, _, hw2⟩
      · exact hV.right_inj u1 u2 v w (Or.inl h1o) (Or.inl h2o)
      · have := (rel_lt_fr a b hV (Or.inl h1o)).2.2; omega
      · have := (rel_lt_fr a b hV (Or.inl h2o)).2.2; omega
      · exact hu1.trans hu2.symm
    · rcases h1 with h1o | ⟨_, _, hw1⟩ <;> rcases h2 with h2o | ⟨hv2, _, hd2⟩
      · exact hV.right_inj u1 u2 v w (Or.inl h1o) (Or.inr h2o)
      · have := (rel_lt_fr a b hV (Or.inl h1o)).2.1; omega
      · have := (rel_lt_fr a b hV (Or.inr h2o)).2.2; omega
      · have := lt_of_lt_of_le (hV.isD_bound hd2).1 hb_le; omega
    · rcases h1 with h1o | ⟨hv1, _, hd1⟩ <;> rcases h2 with h2o | ⟨_, _, hw2⟩
      · exact hV.right_inj u1 u2 v w (Or.inr h1o) (Or.inl h2o)
      · have := (rel_lt_fr a b hV (Or.inr h1o)).2.2; omega
      · have := (rel_lt_fr a b hV (Or.inl h2o)).2.1; omega
      · have := lt_of_lt_of_le (hV.isD_bound hd1).1 hb_le; omega
    · rcases h1 with h1o | ⟨hv1, ha1, _⟩ <;> rcases h2 with h2o | ⟨hv2, ha2, _⟩
      · exact hV.right_inj u1 u2 v w (Or.inr h1o) (Or.inr h2o)
      · have := (rel_lt_fr a b hV (Or.inr h1o)).2.1; omega
      · have := (rel_lt_fr a b hV (Or.inr h2o)).2.1; omega
      · exact hV.func a a u1 u2 ha1 ha2
  have hlaw : ∀ x y z s c xz cz d e,
      S'.rel y y s → S'.rel s y c → S'.rel x z xz → S'.rel c z cz →
      S'.rel xz cz d → S'.rel y d e → S'.rel s e x := by
    intro x y z s c xz cz d e hs hc hxz hcz hd he
    have hd' : S'.isD x y d := ⟨s, c, z, xz, cz, hs, hc, hxz, hcz, hd⟩
    rcases (stepAux_isD_iff hV hundef).mp hd' with hd_old | ⟨hdf, s', c', z', hs', hc', hxz', hcz'⟩
    · have hd_lt : d < fr S a b := lt_of_lt_of_le (hV.isD_bound hd_old).2.2 hb_le
      have hs_old : S.free y y s := by
        rcases stepAux_diag_free hV hs with ho | ⟨_, _, hsf⟩
        · exact ho
        · subst hsf; exact False.elim (stepAux_no_left_fr hV hc)
      rcases he with (heo | ⟨hya, hdb, hef⟩) | (heo | ⟨hfr, _, _⟩)
      · rcases hd_old with ⟨s0, c0, z0, xz0, cz0, hs0, hc0, hxz0, hcz0, hd0⟩
        have hss : s = s0 := hV.func y y s s0 (Or.inl hs_old) hs0
        subst hss
        exact stepAux_rel_mono (hV.law x y z0 s c0 xz0 cz0 d e hs0 hc0 hxz0 hcz0 hd0 (Or.inl heo))
      · rw [hya, hdb] at hd_old; rw [hya] at hs_old
        exact Or.inr (Or.inr ⟨hef, Or.inl hs_old, hd_old⟩)
      · rcases hd_old with ⟨s0, c0, z0, xz0, cz0, hs0, hc0, hxz0, hcz0, hd0⟩
        have hss : s = s0 := hV.func y y s s0 (Or.inl hs_old) hs0
        subst hss
        exact stepAux_rel_mono (hV.law x y z0 s c0 xz0 cz0 d e hs0 hc0 hxz0 hcz0 hd0 (Or.inr heo))
      · omega
    · subst hdf
      rcases he with (ho | ⟨_, hbf, _⟩) | (ho | ⟨_, haa, hde⟩)
      · exact absurd (rel_lt_fr a b hV (Or.inl ho)).2.1 (lt_irrefl _)
      · omega
      · exact absurd (rel_lt_fr a b hV (Or.inr ho)).2.1 (lt_irrefl _)
      · exact absurd (Or.inl hcz') (hV.no_t6 a y s' c' e b x z' haa (Or.inl hs') (Or.inl hc') hde hxz')
  have hd_inj : ∀ w1 w2 a0 b0, S'.isD w1 a0 b0 → S'.isD w2 a0 b0 → w1 = w2 := by
    intro w1 w2 a0 b0 h1 h2
    rcases (stepAux_isD_iff hV hundef).mp h1 with h1o | ⟨hb0f1, s1, c1, z1, hs1, hc1, hxz1, hcz1⟩ <;>
    rcases (stepAux_isD_iff hV hundef).mp h2 with h2o | ⟨hb0f2, s2, c2, z2, hs2, hc2, hxz2, hcz2⟩
    · exact hV.d_inj w1 w2 a0 b0 h1o h2o
    · have := lt_of_lt_of_le (hV.isD_bound h1o).2.2 hb_le; omega
    · have := lt_of_lt_of_le (hV.isD_bound h2o).2.2 hb_le; omega
    · have hss : s1 = s2 := hV.func a0 a0 s1 s2 (Or.inl hs1) (Or.inl hs2)
      subst hss
      have hcc : c1 = c2 := hV.func s1 a0 c1 c2 (Or.inl hc1) (Or.inl hc2)
      subst hcc
      rcases hV.free_inj c1 z1 c1 z2 b hcz1 hcz2 with ⟨_, hzz⟩
      subst hzz
      exact hV.right_inj w1 w2 z1 a hxz1 hxz2
  have hno_cube_is_d : ∀ w a0 c1, S'.isCube c1 → ¬ S'.isD w a0 c1 := by
    intro w a0 c1 hc1 hd
    rcases (stepAux_isCube_iff hV).mp hc1 with hc1o | ⟨hc1f, hba⟩ <;>
    rcases (stepAux_isD_iff hV hundef).mp hd with hdo | ⟨hc1f2, s, c, z, hs, hc, hxz, hcz⟩
    · exact hV.no_cube_is_d w a0 c1 hc1o hdo
    · rcases hc1o with ⟨y, sy, _, hsy⟩
      have := (rel_lt_fr a b hV (Or.inl hsy)).2.2; omega
    · have := lt_of_lt_of_le (hV.isD_bound hdo).2.2 hb_le; omega
    · have hzb := (hV.free_lt c z b hcz).2
      have hba_lt := (hV.free_lt b b a hba).1
      rcases hxz with hxz_f | hxz_fo
      · rcases hV.free_inj w z b b a hxz_f hba with ⟨_, hzb_eq⟩; omega
      · have := (hV.forced_lt w z a hxz_fo).2; omega
  have hsq_d : ∀ y s1 w a0, S'.rel y y s1 → S'.isD w a0 s1 →
      a0 < y ∧ ∀ s2 c2, S'.rel a0 a0 s2 → S'.rel s2 a0 c2 → w = c2 := by
    intro y s1 w a0 hys hd
    have hys_f := stepAux_diag_free hV hys
    rcases hys_f with hyso | ⟨hya, hyb, hs1f⟩ <;>
    rcases (stepAux_isD_iff hV hundef).mp hd with hdo | ⟨hs1f2, s, c, z, hs, hc, hxz, hcz⟩
    · rcases hV.sq_d y s1 w a0 (Or.inl hyso) hdo with ⟨hlt, hwc⟩
      refine ⟨hlt, fun s2 c2 hs2 hc2 => ?_⟩
      rcases stepAux_cube_free hV hs2 hc2 with ⟨hs2o, hc2f⟩
      rcases hc2f with hc2o | ⟨hs2a, ha0b, _⟩
      · exact hwc s2 c2 (Or.inl hs2o) (Or.inl hc2o)
      · rcases hdo with ⟨s0, c0, _, _, _, hs0, hc0, _, _, _⟩
        have hss : s2 = s0 := hV.func a0 a0 s2 s0 (Or.inl hs2o) hs0
        rw [← hss, hs2a, ha0b] at hc0
        exact False.elim (hundef c0 hc0)
    · have := (rel_lt_fr a b hV (Or.inl hyso)).2.2; omega
    · have := lt_of_lt_of_le (hV.isD_bound hdo).2.2 hb_le; omega
    · have hab : a = b := hya.symm.trans hyb
      have hlt1 := (hV.free_lt a0 a0 s hs).1
      have hlt2 := (hV.free_lt s a0 c hc).1
      have hlt3 := (hV.free_lt c z b hcz).1
      refine ⟨by omega, fun s2 c2 hs2 hc2 => ?_⟩
      rcases stepAux_cube_free hV hs2 hc2 with ⟨hs2o, hc2f⟩
      have hs_eq : s2 = s := hV.func a0 a0 s2 s (Or.inl hs2o) (Or.inl hs)
      subst hs_eq
      rcases hc2f with hc2o | ⟨hs2a, ha0b, _⟩
      · have hc_eq : c2 = c := hV.func s2 a0 c2 c (Or.inl hc2o) (Or.inl hc)
        subst hc_eq
        rw [← hab] at hcz
        exact hV.right_inj w c2 z a hxz (Or.inl hcz)
      · rw [hs2a, ha0b] at hc
        exact False.elim (hundef c (Or.inl hc))
  have hcube_w_d : ∀ a0 s1 c1 b0, S'.rel a0 a0 s1 → S'.rel s1 a0 c1 →
      S'.isD c1 a0 b0 → S'.isSq b0 := by
    intro a0 s1 c1 b0 hs1 hc1 hd
    rcases stepAux_cube_free hV hs1 hc1 with ⟨hs1o, hc1f⟩
    rcases (stepAux_isD_iff hV hundef).mp hd with hdo | ⟨hb0f, s, c, z, hs, hc, hxz, hcz⟩
    · rcases hc1f with hc1o | ⟨_, _, hc1fr⟩
      · exact stepAux_isSq_mono (hV.cube_w_d a0 s1 c1 b0 (Or.inl hs1o) (Or.inl hc1o) hdo)
      · have := lt_of_lt_of_le (hV.isD_bound hdo).1 hb_le; omega
    · rcases hc1f with hc1o | ⟨_, _, hc1fr⟩
      · have hss : s1 = s := hV.func a0 a0 s1 s (Or.inl hs1o) (Or.inl hs)
        subst hss
        have hcc : c1 = c := hV.func s1 a0 c1 c (Or.inl hc1o) (Or.inl hc)
        subst hcc
        have hab : a = b := hV.func c1 z a b hxz (Or.inl hcz)
        exact stepAux_isSq_iff.mpr (Or.inr ⟨hb0f, hab⟩)
      · have := (rel_lt_fr a b hV hxz).1; omega
  have hd_free_right_cz : ∀ w a0 b0 p q, S'.isD w a0 b0 → S'.free p q b0 → S'.isCz q := by
    intro w a0 b0 p q hd hpq
    rcases (stepAux_isD_iff hV hundef).mp hd with hdo | ⟨hb0f, s, c, z, hs, hc, _, hcz⟩ <;>
    rcases hpq with hpqo | ⟨_, hqb, hb0f2⟩
    · exact stepAux_isCz_mono (hV.d_free_right_cz w a0 b0 p q hdo hpqo)
    · have := lt_of_lt_of_le (hV.isD_bound hdo).2.2 hb_le; omega
    · have := (rel_lt_fr a b hV (Or.inl hpqo)).2.2; omega
    · rw [hqb]; exact stepAux_isCz_mono ⟨c, z, ⟨a0, s, hs, hc⟩, hcz⟩
  have hd_cube_not_cz : ∀ w a0 b0, S'.isCube w → S'.isD w a0 b0 → ¬ S'.isCz b0 := by
    intro w a0 b0 hcw hd hcz
    rcases (stepAux_isCube_iff hV).mp hcw with hcwo | ⟨hwf, _⟩
    · rcases (stepAux_isD_iff hV hundef).mp hd with hdo | ⟨hb0f, s, c, z, hs, hc, hxz, _⟩
      · rcases (stepAux_isCz_iff hV).mp hcz with hczo | ⟨hb0f2, _⟩
        · exact hV.d_cube_not_cz w a0 b0 hcwo hdo hczo
        · have := lt_of_lt_of_le (hV.isD_bound hdo).2.2 hb_le; omega
      · rcases (stepAux_isCz_iff hV).mp hcz with ⟨c0, z0, _, hcz0⟩ | ⟨_, hca⟩
        · have := (rel_lt_fr a b hV (Or.inl hcz0)).2.2; omega
        · have hxz_f := hV.cz_free hcwo hxz
          exact hV.not_cube_cz hca ⟨w, z, hcwo, hxz_f⟩
    · rcases (stepAux_isD_iff hV hundef).mp hd with hdo | ⟨_, _, _, _, _, _, hxz, _⟩
      · have := lt_of_lt_of_le (hV.isD_bound hdo).1 hb_le; omega
      · have := (rel_lt_fr a b hV hxz).1; omega
  have hd_never_forced : ∀ a0 s c w z xz cz b0,
      S'.rel a0 a0 s → S'.rel s a0 c → S'.rel w z xz → S'.rel c z cz →
      ¬ S'.forced xz cz b0 := by
    intro a0 s c w z xz cz b0 hs hc hxz hcz hf
    rcases stepAux_cube_free hV hs hc with ⟨hso, hcf⟩
    have hco : S.free s a0 c := by
      rcases hcf with ho | ⟨_, _, hfr⟩
      · exact ho
      · subst hfr; exact False.elim (stepAux_no_left_fr hV hcz)
    have hcc : S.isCube c := ⟨a0, s, hso, hco⟩
    have hczf : S'.free c z cz := by
      rcases hcz with h1 | (h2 | ⟨_, haa, _⟩)
      · exact h1
      · exact absurd (hV.forced_sq c z cz h2) (fun hsq => hV.not_sq_cube hsq hcc)
      · exact absurd ⟨a, hV.diag_free haa⟩ (fun hsq => hV.not_sq_cube hsq hcc)
    rcases hczf with hczo | ⟨hca, hzb, hczfr⟩
    · have hcz_lt := (rel_lt_fr a b hV (Or.inl hczo)).2.2
      have hz_lt := (rel_lt_fr a b hV (Or.inl hczo)).2.1
      rcases hf with hfo | ⟨hfr, _, _⟩
      · rcases hxz with (hxzo | ⟨_, _, hxzf⟩) | (hxzo | ⟨hfr, _, _⟩)
        · exact hV.d_never_forced a0 s c w z xz cz b0 (Or.inl hso) (Or.inl hco) (Or.inl hxzo) (Or.inl hczo) hfo
        · have := (rel_lt_fr a b hV (Or.inr hfo)).1; omega
        · exact hV.d_never_forced a0 s c w z xz cz b0 (Or.inl hso) (Or.inl hco) (Or.inr hxzo) (Or.inl hczo) hfo
        · omega
      · omega
    · subst c; subst z; subst cz
      rcases hf with hfo | ⟨_, haa, hdb0⟩
      · exact absurd (rel_lt_fr a b hV (Or.inr hfo)).2.1 (lt_irrefl _)
      · have hxzo : S.rel w b xz := by
          rcases hxz with (ho | ⟨_, _, hfr⟩) | (ho | ⟨hfr, _, _⟩)
          · exact Or.inl ho
          · have := (rel_lt_fr a b hV haa).2.2; omega
          · exact Or.inr ho
          · omega
        rcases hxzo with hxzf | hxzfo
        · rcases hV.free_inj w b a a xz hxzf (hV.diag_free haa) with ⟨_, hba⟩
          rw [hba] at hundef; exact hundef xz haa
        · exact hV.no_t5 a xz b0 b w hcc haa hdb0 hxzfo
  have hno_forced_cube_on_d : ∀ u v w x1 a0,
      S'.forced u v w → S'.isCube w → ¬ S'.isD x1 a0 v := by
    intro u v w x1 a0 hf hcw hd
    rcases (stepAux_isCube_iff hV).mp hcw with hcwo | ⟨hwf, _⟩
    · rcases hf with hfo | ⟨hvf, _, hdw⟩
      · rcases (stepAux_isD_iff hV hundef).mp hd with hdo | ⟨hvf2, _⟩
        · exact hV.no_forced_cube_on_d u v w x1 a0 hfo hcwo hdo
        · have := (rel_lt_fr a b hV (Or.inr hfo)).2.1; omega
      · rcases (stepAux_isD_iff hV hundef).mp hd with hdo | ⟨_, s, c, z, hs, hc, _, hcz⟩
        · have := lt_of_lt_of_le (hV.isD_bound hdo).2.2 hb_le; omega
        · exact hV.d_cube_not_cz w a b hcwo hdw ⟨c, z, ⟨a0, s, hs, hc⟩, hcz⟩
    · have h1 := (hforced_lt u v w hf).2
      have h2 := (hforced_bound u v w hf).2.1
      omega
  have hno_t5 : ∀ a0 s2 x1 b0 x2, S'.isCube a0 → S'.rel a0 a0 s2 →
      S'.isD x1 a0 b0 → ¬ S'.forced x2 b0 s2 := by
    intro a0 s2 x1 b0 x2 hca0 hs2 hd hf
    rcases (stepAux_isCube_iff hV).mp hca0 with hca0o | ⟨ha0f, _⟩
    · have hs2o : S.free a0 a0 s2 := by
        rcases stepAux_diag_free hV hs2 with ho | ⟨_, _, hs2f⟩
        · exact ho
        · have h1 := (hforced_lt x2 b0 s2 hf).2
          have h2 := (hforced_bound x2 b0 s2 hf).2.1
          omega
      rcases (stepAux_isD_iff hV hundef).mp hd with hdo | ⟨hb0f, s, c, z, hs, hc, hxz, hcz⟩
      · rcases hf with hfo | ⟨hb0f2, _, _⟩
        · exact hV.no_t5 a0 s2 x1 b0 x2 hca0o (Or.inl hs2o) hdo hfo
        · have := lt_of_lt_of_le (hV.isD_bound hdo).2.2 hb_le; omega
      · rcases hf with hfo | ⟨_, haa, hds2⟩
        · have := (rel_lt_fr a b hV (Or.inr hfo)).2.1; omega
        · rcases hds2 with ⟨sa, ca, za, xza, cza, hsa, hca, hxza, hcza, hb⟩
          have hb_f := hV.d_is_free hsa hca hxza hcza hb
          rcases hV.free_inj c z xza cza b hcz hb_f with ⟨hcx, hzc⟩
          rw [← hcx] at hxza; rw [← hzc] at hcza
          have hss : s = s2 := hV.func a0 a0 s s2 (Or.inl hs) (Or.inl hs2o)
          rw [hss] at hc
          rcases hV.cube_free hsa hca with ⟨hsaf, hcaf⟩
          have hcza_f := hV.cz_free ⟨a, sa, hsaf, hcaf⟩ hcza
          have h1 := (hV.free_lt a a sa hsaf).1
          have h2 := (hV.free_lt sa a ca hcaf).1
          have h3 := (hV.free_lt ca za z hcza_f).1
          have hxz_fo : S.forced x1 z a := by
            rcases hxz with hxz_f | hxz_fo
            · have := (hV.free_lt x1 z a hxz_f).2; omega
            · exact hxz_fo
          have hda := (hV.forced_parent x1 z a ca za hxz_fo hcza_f).2
          rcases hxza with hxza_f | hxza_fo
          · rcases hV.free_inj s2 za s2 a0 c hxza_f hc with ⟨_, hza⟩
            rw [hza] at hda
            exact hV.no_cube_is_d a ca a0 hca0o hda
          · exact hV.no_forced_cube_on_d s2 za c a ca hxza_fo ⟨a0, s2, hs2o, hc⟩ hda
    · subst ha0f; exact stepAux_no_left_fr hV hs2
  have hno_t6 : ∀ a0 s1 s2 c2 x1 b0 x2 z2,
      S'.rel a0 a0 s1 → S'.rel s1 s1 s2 → S'.rel s2 s1 c2 →
      S'.isD x1 a0 b0 → S'.rel x2 z2 a0 → ¬ S'.rel c2 z2 b0 := by
    intro a0 s1 s2 c2 x1 b0 x2 z2 hs1 hs2 hc2 hd hx2 hc2z
    have hs1_f := stepAux_diag_free hV hs1
    have hs1o : S.free a0 a0 s1 := by
      rcases hs1_f with ho | ⟨_, _, hs1f⟩
      · exact ho
      · subst hs1f; exact False.elim (stepAux_no_left_fr hV hs2)
    rcases stepAux_cube_free hV hs2 hc2 with ⟨hs2o, hc2f⟩
    have hc2o : S.free s2 s1 c2 := by
      rcases hc2f with ho | ⟨_, _, hc2fr⟩
      · exact ho
      · subst hc2fr; exact False.elim (stepAux_no_left_fr hV hc2z)
    have hcc2 : S.isCube c2 := ⟨s1, s2, hs2o, hc2o⟩
    have hc2zf : S'.free c2 z2 b0 := by
      rcases hc2z with h1 | (h2 | ⟨_, haa, _⟩)
      · exact h1
      · exact absurd (hV.forced_sq c2 z2 b0 h2) (fun hsq => hV.not_sq_cube hsq hcc2)
      · exact absurd ⟨a, hV.diag_free haa⟩ (fun hsq => hV.not_sq_cube hsq hcc2)
    rcases (stepAux_isD_iff hV hundef).mp hd with hdo | ⟨hb0f, s, c, z, hs, hc, hxz, hcz⟩
    · rcases hc2zf with hc2zo | ⟨_, _, hb0f2⟩
      · have hz2_lt := (rel_lt_fr a b hV (Or.inl hc2zo)).2.1
        have ha0_lt := (rel_lt_fr a b hV (Or.inl hs1o)).1
        have hx2o : S.rel x2 z2 a0 := by
          rcases hx2 with (ho | ⟨_, _, hfr⟩) | (ho | ⟨hfr, _, _⟩)
          · exact Or.inl ho
          · omega
          · exact Or.inr ho
          · omega
        exact hV.no_t6 a0 s1 s2 c2 x1 b0 x2 z2 (Or.inl hs1o) (Or.inl hs2o) (Or.inl hc2o) hdo hx2o (Or.inl hc2zo)
      · have := lt_of_lt_of_le (hV.isD_bound hdo).2.2 hb_le; omega
    · rcases hc2zf with hc2zo | ⟨hc2a, hz2b, _⟩
      · have := (rel_lt_fr a b hV (Or.inl hc2zo)).2.2; omega
      · have hss : s = s1 := hV.func a0 a0 s s1 (Or.inl hs) (Or.inl hs1o)
        rw [hss] at hc
        have ha0_lt := (rel_lt_fr a b hV (Or.inl hs1o)).1
        have hx2o : S.rel x2 b a0 := by
          rw [hz2b] at hx2
          rcases hx2 with (ho | ⟨_, _, hfr⟩) | (ho | ⟨hfr, _, _⟩)
          · exact Or.inl ho
          · omega
          · exact Or.inr ho
          · omega
        have h1 := (hV.free_lt a0 a0 s1 hs1o).1
        have h2 := (hV.free_lt s1 a0 c hc).1
        have h3 := (hV.free_lt c z b hcz).1
        rcases hx2o with hx2f | hx2fo
        · have := (hV.free_lt x2 b a0 hx2f).2; omega
        · have hda0 := (hV.forced_parent x2 b a0 c z hx2fo hcz).2
          rw [← hc2a] at hxz
          rcases hxz with hxzf | hxzfo
          · rcases hV.free_inj x1 z s2 s1 c2 hxzf hc2o with ⟨_, hzs1⟩
            rw [hzs1] at hda0
            have hlt_ca0 := (hV.sq_d a0 s1 a0 c (Or.inl hs1o) hda0).1
            omega
          · exact hV.no_forced_cube_on_d x1 z c2 a0 c hxzfo hcc2 hda0
  exact {
    free_bound := hfree_bound
    forced_bound := hforced_bound
    free_inj := hfree_inj
    free_lt := hfree_lt
    forced_lt := hforced_lt
    forced_sq := hforced_sq
    forced_ndf := hforced_ndf
    forced_v_uniq := hforced_v_uniq
    forced_parent := hforced_parent
    func := hfunc
    right_inj := hright_inj
    law := hlaw
    d_inj := hd_inj
    no_cube_is_d := hno_cube_is_d
    sq_d := hsq_d
    cube_w_d := hcube_w_d
    d_free_right_cz := hd_free_right_cz
    d_cube_not_cz := hd_cube_not_cz
    d_never_forced := hd_never_forced
    no_forced_cube_on_d := hno_forced_cube_on_d
    no_t5 := hno_t5
    no_t6 := hno_t6
  }

private lemma step_valid {S : PartialMagma} (hV : Valid S) (a b : ℕ) : Valid (step S a b) := by
  unfold step
  split_ifs with h
  · exact hV
  · push Not at h
    exact stepAux_valid hV h

private lemma step_rel_mono {S : PartialMagma} {u v w : ℕ} (a b : ℕ) (h : S.rel u v w) :
    (step S a b).rel u v w := by
  unfold step
  split_ifs
  · exact h
  · exact stepAux_rel_mono h

private lemma step_defined (S : PartialMagma) (a b : ℕ) :
    ∃ w, (step S a b).rel a b w := by
  unfold step
  split_ifs with h
  · exact h
  · exact ⟨fr S a b, Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)⟩

end StepProof

/-! ### Closed-World Two-Edge Non-Unipotent Seed -/

private def seed : PartialMagma where
  bound  := 4
  free   := fun u v w => (u = 0 ∧ v = 0 ∧ w = 2) ∨ (u = 1 ∧ v = 1 ∧ w = 3)
  forced := fun _ _ _ => False

private lemma seed_no_cube {w : ℕ} (h : seed.isCube w) : False := by
  rcases h with ⟨y, s, (⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩), (⟨h1, _, _⟩ | ⟨h1, _, _⟩)⟩ <;> omega

private lemma seed_no_d {w a0 b0 : ℕ} (h : seed.isD w a0 b0) : False := by
  rcases h with ⟨s, c, _, _, _, hs, hc, _, _, _⟩
  rcases hs with hs | hf; swap; exact hf
  rcases hc with hc | hf; swap; exact hf
  exact seed_no_cube ⟨a0, s, hs, hc⟩

private lemma seed_valid : Valid seed where
  free_bound := by
    rintro u v w (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp [seed]
  forced_bound := fun _ _ _ h => h.elim
  free_inj := by
    rintro u1 v1 u2 v2 w (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩) <;>
      first | exact ⟨rfl, rfl⟩ | omega
  free_lt := by rintro u v w (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> omega
  forced_lt := fun _ _ _ h => h.elim
  forced_sq := fun _ _ _ h => h.elim
  forced_ndf := fun _ _ _ h => h.elim
  forced_v_uniq := fun _ _ _ _ _ h => h.elim
  forced_parent := fun _ _ _ _ _ h => h.elim
  func := by
    rintro u v w1 w2 (h1 | h1) (h2 | h2)
    · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases h2 with ⟨h3, _, rfl⟩ | ⟨h3, _, rfl⟩ <;> first | rfl | omega
    · exact h2.elim
    · exact h1.elim
    · exact h1.elim
  right_inj := by
    rintro u1 u2 v w (h1 | h1) (h2 | h2)
    · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, _, h3⟩ | ⟨rfl, _, h3⟩ <;> first | rfl | omega
    · exact h2.elim
    · exact h1.elim
    · exact h1.elim
  law := fun _ _ _ _ _ _ _ _ _ hs hc _ _ _ _ => by
    rcases hs with hs | hf; swap; exact hf.elim
    rcases hc with hc | hf; swap; exact hf.elim
    exact (seed_no_cube ⟨_, _, hs, hc⟩).elim
  d_inj := fun _ _ _ _ h => (seed_no_d h).elim
  no_cube_is_d := fun _ _ _ _ h => seed_no_d h
  sq_d := fun _ _ _ _ _ h => (seed_no_d h).elim
  cube_w_d := fun _ _ _ _ _ _ h => (seed_no_d h).elim
  d_free_right_cz := fun _ _ _ _ _ h => (seed_no_d h).elim
  d_cube_not_cz := fun _ _ _ _ h => (seed_no_d h).elim
  d_never_forced := fun _ _ _ _ _ _ _ _ _ _ _ _ h => h
  no_forced_cube_on_d := fun _ _ _ _ _ h => h.elim
  no_t5 := fun _ _ _ _ _ _ _ _ h => h
  no_t6 := fun _ _ _ _ _ _ _ _ _ _ _ hd => (seed_no_d hd).elim

/-! ### Direct Limit Totalization on `ℕ` -/

private noncomputable def seq : ℕ → PartialMagma
  | 0     => seed
  | n + 1 => step (seq n) (Nat.unpair n).1 (Nat.unpair n).2

private lemma seq_valid : ∀ n, Valid (seq n)
  | 0     => seed_valid
  | n + 1 => step_valid (seq_valid n) _ _

private lemma seq_mono {m n : ℕ} (hmn : m ≤ n) {u v w : ℕ}
    (h : (seq m).rel u v w) : (seq n).rel u v w := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact step_rel_mono _ _ ih

private lemma seq_total (a b : ℕ) : ∃ w, (seq (Nat.pair a b + 1)).rel a b w := by
  have h := step_defined (seq (Nat.pair a b)) a b
  simpa [seq, Nat.unpair_pair] using h

private noncomputable def greedyOp (a b : ℕ) : ℕ :=
  Classical.choose (seq_total a b)

@[instance_reducible]
private noncomputable def greedyMagma : Magma ℕ := ⟨greedyOp⟩

private lemma greedyOp_rel (a b : ℕ) :
    (seq (Nat.pair a b + 1)).rel a b (greedyOp a b) :=
  Classical.choose_spec (seq_total a b)

private lemma greedyOp_eq_of_rel {n a b w : ℕ} (h : (seq n).rel a b w) :
    greedyOp a b = w := by
  let N := max n (Nat.pair a b + 1)
  have h1 : (seq N).rel a b (greedyOp a b) := seq_mono (le_max_right _ _) (greedyOp_rel a b)
  have h2 : (seq N).rel a b w := seq_mono (le_max_left _ _) h
  exact (seq_valid N).func a b (greedyOp a b) w h1 h2

private lemma greedy_eq67953691 : @Equation67953691 ℕ greedyMagma := by
  intro x y z
  set s := greedyOp y y
  set c := greedyOp s y
  set xz := greedyOp x z
  set cz := greedyOp c z
  set d := greedyOp xz cz
  set e := greedyOp y d
  let n1 := Nat.pair y y + 1
  let n2 := Nat.pair s y + 1
  let n3 := Nat.pair x z + 1
  let n4 := Nat.pair c z + 1
  let n5 := Nat.pair xz cz + 1
  let n6 := Nat.pair y d + 1
  let N := max (max (max n1 n2) (max n3 n4)) (max n5 n6)
  have h1 : (seq N).rel y y s := seq_mono (by omega) (greedyOp_rel y y)
  have h2 : (seq N).rel s y c := seq_mono (by omega) (greedyOp_rel s y)
  have h3 : (seq N).rel x z xz := seq_mono (by omega) (greedyOp_rel x z)
  have h4 : (seq N).rel c z cz := seq_mono (by omega) (greedyOp_rel c z)
  have h5 : (seq N).rel xz cz d := seq_mono (by omega) (greedyOp_rel xz cz)
  have h6 : (seq N).rel y d e := seq_mono (by omega) (greedyOp_rel y d)
  have hlaw := (seq_valid N).law x y z s c xz cz d e h1 h2 h3 h4 h5 h6
  exact (greedyOp_eq_of_rel hlaw).symm

private lemma greedy_zero_zero : greedyOp 0 0 = 2 :=
  greedyOp_eq_of_rel (n := 0) (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩))

private lemma greedy_one_one : greedyOp 1 1 = 3 :=
  greedyOp_eq_of_rel (n := 0) (Or.inl (Or.inr ⟨rfl, rfl, rfl⟩))

private lemma greedy_not_eq40 : ¬ @Equation40 ℕ greedyMagma := by
  intro h
  have h01 : greedyOp 0 0 = greedyOp 1 1 := h 0 1
  rw [greedy_zero_zero, greedy_one_one] at h01
  omega

private lemma greedy_not_eq42323216 : ¬ @Equation42323216 ℕ greedyMagma := by
  intro h
  have h0 : (0 : ℕ) = greedyOp 0 (greedyOp (greedyOp (greedyOp (greedyOp 0 0) 0) 0)
      (greedyOp (greedyOp (greedyOp 0 0) 0) 0)) := h 0 0 0
  set t := greedyOp (greedyOp (greedyOp 0 0) 0) 0
  set q := greedyOp t t
  set r := greedyOp 0 q
  let N := max (Nat.pair t t + 1) (Nat.pair 0 q + 1)
  have hq : (seq N).rel t t q := seq_mono (le_max_left _ _) (greedyOp_rel t t)
  have hr : (seq N).rel 0 q r := seq_mono (le_max_right _ _) (greedyOp_rel 0 q)
  have hV := seq_valid N
  have hsq_q : (seq N).isSq q := ⟨t, hV.diag_free hq⟩
  have hr_free : (seq N).free 0 q r :=
    hr.elim id fun hf => False.elim (hV.not_sq_ndf hsq_q (hV.forced_ndf 0 q r hf))
  have hlt : q < r := (hV.free_lt 0 q r hr_free).2
  have h0r : (0 : ℕ) = r := h0
  omega

private lemma not_group_div_of_not_eq40 {G : Type} [Magma G] (h : ¬ Equation40 G) :
    ¬ ∃ (_ : Group G), ∀ x y : G, x ◇ y = x * y⁻¹ := by
  rintro ⟨hG, hdiv⟩
  apply h
  intro x y
  rw [hdiv x x, hdiv y y, mul_inv_cancel, mul_inv_cancel]

/-- Sorry-free Lean 4.33.1 proof of `HN67953691.TargetProp`. -/
theorem target_proof : TargetProp :=
  ⟨ℕ, greedyMagma, greedy_eq67953691, greedy_not_eq42323216, greedy_not_eq40,
    @not_group_div_of_not_eq40 ℕ greedyMagma greedy_not_eq40⟩

end HN67953691
