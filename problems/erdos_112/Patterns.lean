import problems.erdos_112.PatternStatement
import problems.erdos_112.GrownLow
import problems.erdos_112.GrownMid
import problems.erdos_112.GrownHigh
import problems.erdos_112.GrownTop
import Mathlib.Combinatorics.Hall.Basic

namespace Ramsey112

open Finset

variable {M N : Matrix55} {G : Oriented 30}

def level : Nat → List Nat
  | 5 => level5 | 6 => level6 | 7 => level7 | 8 => level8 | 9 => level9 | 10 => level10
  | 11 => level11 | 12 => level12 | 13 => level13 | 14 => level14 | 15 => level15
  | 16 => level16 | 17 => level17 | _ => []

theorem level_masks {t m : Nat} (h : m ∈ level t) : m ∈ masks := by
  unfold masks
  simp only [List.mem_append]
  unfold level at h
  split at h <;> first | (simp only [h, true_or, or_true]) | (simp at h)

theorem level_grows {t : Nat} (h₁ : 5 ≤ t) (h₂ : t < 17) {r : Nat} (hr : r ∈ level t)
    {a b : Fin 5} (empty : decode r a b = false) :
    ∃ m ∈ level (t + 1), Same (put (decode r) a b) (decode m) := by
  interval_cases t
  · exact grows_sound grown5 hr empty
  · exact grows_sound grown6 hr empty
  · exact grows_sound grown7 hr empty
  · exact grows_sound grown8 hr empty
  · exact grows_sound grown9 hr empty
  · exact grows_sound grown10 hr empty
  · exact grows_sound grown11 hr empty
  · exact grows_sound grown12 hr empty
  · exact grows_sound grown13 hr empty
  · exact grows_sound grown14 hr empty
  · exact grows_sound grown15 hr empty
  · exact grows_sound grown16 hr empty

def drop (M : Matrix55) (a b : Fin 5) : Matrix55 :=
  fun i j => M i j && !(decide (i = a) && decide (j = b))

theorem put_drop {a b : Fin 5} (h : M a b = true) : put (drop M a b) a b = M := by
  funext i j
  unfold put drop
  by_cases h₁ : i = a <;> by_cases h₂ : j = b <;> simp_all

theorem triangles_drop {a b : Fin 5} (h : M a b = true) :
    triangles (drop M a b) + 1 = triangles M := by
  unfold triangles
  have : (univ.filter fun p : Fin 5 × Fin 5 => drop M a b p.1 p.2 = true) =
      (univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 = true).erase (a, b) := by
    ext ⟨i, j⟩
    simp only [drop, mem_filter, mem_univ, true_and, mem_erase, Bool.and_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, ne_eq, Prod.mk.injEq]
    tauto
  rw [this]
  exact card_erase_add_one (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem matched (s : Equiv.Perm (Fin 5)) : ∀ (n : Nat) (M : Matrix55), triangles M = n →
    n ≤ 17 → (∀ i, M i (s i) = true) → 5 ≤ n ∧ ∃ m ∈ level n, Same M (decode m) := by
  intro n
  induction n with
  | zero =>
    intro M hn _ hs
    have := card_eq_zero.mp hn
    exact ((filter_eq_empty_iff.mp this) (mem_univ ((0 : Fin 5), s 0)) (hs 0)).elim
  | succ n ih =>
    intro M hn hle hs
    by_cases extra : ∃ a b, M a b = true ∧ b ≠ s a
    · obtain ⟨a, b, hab, hne⟩ := extra
      have count := triangles_drop hab
      obtain ⟨h₁, m, hm, same⟩ := ih (drop M a b) (by omega) (by omega) fun i => by
        unfold drop
        rw [hs, Bool.true_and]
        by_cases hi : i = a
        · subst hi
          simp [hne.symm]
        · simp [hi]
      obtain ⟨c, d, hcd, same⟩ := same.put a b
      rw [put_drop hab] at same
      have empty : decode m c d = false := by
        rw [hcd]
        simp [drop]
      obtain ⟨k, hk, last⟩ := level_grows h₁ (by omega) hm empty
      exact ⟨by omega, k, hk, same.trans last⟩
    · push Not at extra
      have exact_ : ∀ i j, M i j = decide (j = s i) := fun i j => by
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        exact ⟨extra i j, fun h => h ▸ hs i⟩
      have five : triangles M = 5 := by
        unfold triangles
        have : (univ.filter fun p : Fin 5 × Fin 5 => M p.1 p.2 = true) =
            univ.image fun i => (i, s i) := by
          ext ⟨i, j⟩
          simp only [exact_, mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_image,
            Prod.mk.injEq]
          exact ⟨fun h => ⟨i, rfl, h.symm⟩, fun ⟨k, h₁, h₂⟩ => by rw [← h₁, h₂]⟩
        rw [this, card_image_of_injective _ fun i j h => (Prod.mk.inj h).1]
        rfl
      obtain rfl : n = 4 := by omega
      refine ⟨le_rfl, 1118480, List.mem_singleton_self _, false, Equiv.refl _,
        Fin.revPerm.trans s, fun i j => ?_⟩
      have : ∀ i j : Fin 5, decode 1118480 i j = decide (Fin.rev j = i) := by decide
      rw [this]
      simp only [Bool.false_eq_true, ite_false, exact_, Equiv.refl_apply, Equiv.trans_apply,
        Fin.revPerm_apply, EmbeddingLike.apply_eq_iff_eq]

theorem hall (hc : Candidate G) (hr : Rooted M G) :
    ∃ s : Equiv.Perm (Fin 5), ∀ i, M i (s i) = true := by
  let t : Fin 5 → Finset (Fin 5) := fun i => univ.filter fun j => M i j = true
  have cond : ∀ X : Finset (Fin 5), X.card ≤ (X.biUnion t).card := by
    intro X
    let S := X.image (member .A) ∪ (univ \ X.biUnion t).image (member .B)
    have apart : S.card ≤ 5 := card_le_five hc.2 S (by
      intro x hx y hy _
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy <;>
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx <;> obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      · exact side_indep hc.1 hr .A i j
      · rw [hr.cross]
        exact false_of_not fun h => (mem_sdiff.mp hj).2
          (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
      · exact back_cross hc.1 hr j i
      · exact side_indep hc.1 hr .B i j)
    have dis : Disjoint (X.image (member .A)) ((univ \ X.biUnion t).image (member .B)) := by
      rw [disjoint_left]
      intro x h₁ h₂
      obtain ⟨i, _, rfl⟩ := mem_image.mp h₁
      obtain ⟨j, _, h⟩ := mem_image.mp h₂
      have := congrArg Fin.val h
      simp only [member] at this
      omega
    have size := card_union_of_disjoint dis
    rw [card_image_of_injective _ (member_inj .A), card_image_of_injective _ (member_inj .B),
      card_univ_sdiff, Fintype.card_fin] at size
    have : (X.biUnion t).card ≤ 5 := card_le_univ _
    change S.card = _ at size
    omega
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp cond
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    fun i => (mem_filter.mp (hf i)).2⟩

def move (f : Bool) (p q : Fin 5 → Fin 5) (x : Fin 30) : Fin 30 :=
  if h : x.val < 5 then member (if f then .B else .A) (p ⟨x.val, h⟩)
  else if h : x.val < 10 then member (if f then .A else .B) (q ⟨x.val - 5, by omega⟩)
  else x

theorem move_A (f : Bool) (p q : Fin 5 → Fin 5) (i : Fin 5) :
    move f p q (member .A i) = member (if f then .B else .A) (p i) := by
  unfold move
  rw [dite_eq_left (show (member .A i).val < 5 from i.isLt)]
  rfl

theorem move_B (f : Bool) (p q : Fin 5 → Fin 5) (i : Fin 5) :
    move f p q (member .B i) = member (if f then .A else .B) (q i) := by
  unfold move
  rw [dite_eq_right (show ¬ (member .B i).val < 5 by simp only [member]; omega),
    dite_eq_left (show (member .B i).val < 10 by simp only [member]; omega)]
  congr 2
  exact Fin.ext (show 5 + i.val - 5 = i.val by omega)

theorem move_far (f : Bool) (p q : Fin 5 → Fin 5) {x : Fin 30} (h : ¬ x.val < 10) :
    move f p q x = x := by
  unfold move
  rw [dite_eq_right (by omega), dite_eq_right h]

theorem move_inverse (f : Bool) (p q r s : Fin 5 → Fin 5)
    (h₁ : ∀ i, (if f then s else r) (p i) = i) (h₂ : ∀ i, (if f then r else s) (q i) = i)
    (x : Fin 30) : move f r s (move f p q x) = x := by
  by_cases h : x.val < 10
  · rcases near_member h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have := h₁ i
      cases f <;> simp_all [move_A, move_B]
    · have := h₂ i
      cases f <;> simp_all [move_A, move_B]
  · rw [move_far f p q h, move_far f r s h]

def moving (f : Bool) (p q : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 30) where
  toFun := move f p q
  invFun := move f (if f then q.symm else p.symm) (if f then p.symm else q.symm)
  left_inv := move_inverse f _ _ _ _ (by intro i; cases f <;> simp) (by intro i; cases f <;> simp)
  right_inv := move_inverse f _ _ _ _ (by intro i; cases f <;> simp) (by intro i; cases f <;> simp)

theorem moving_range (f : Bool) (p q : Equiv.Perm (Fin 5)) (x : Fin 30) :
    ((moving f p q x).val < 5 ↔ if f then 5 ≤ x.val ∧ x.val < 10 else x.val < 5) ∧
    ((5 ≤ (moving f p q x).val ∧ (moving f p q x).val < 10) ↔
      if f then x.val < 5 else 5 ≤ x.val ∧ x.val < 10) := by
  change ((move f p q x).val < 5 ↔ _) ∧ ((5 ≤ (move f p q x).val ∧ (move f p q x).val < 10) ↔ _)
  by_cases h : x.val < 10
  · rcases near_member h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [move_A]
      cases f <;> simp only [member, Bool.false_eq_true, ite_false, ite_true] <;> omega
    · rw [move_B]
      cases f <;> simp only [member, Bool.false_eq_true, ite_false, ite_true] <;> omega
  · rw [move_far f p q h]
    cases f <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> constructor <;>
      constructor <;> intro _ <;> omega

theorem same_rooted (hr : Rooted M G) (h : Same M N) :
    ∃ H, (H = G ∨ H = reverse G) ∧ ∃ name : Equiv.Perm (Fin 30),
      name root = root ∧ Rooted N (rename H name) := by
  obtain ⟨f, p, q, h⟩ := h
  have hroot : moving f p q root = root :=
    move_far f p q (x := root) (by decide)
  have range := moving_range f p q
  cases f
  · refine ⟨G, .inl rfl, moving false p q, hroot, fun x => ?_, fun x => ?_, fun i j => ?_⟩
    · show G.arc (moving false p q root) (moving false p q x) = _
      rw [hroot, hr.leaving]
      exact decide_eq_decide.mpr (range x).1
    · show G.arc (moving false p q x) (moving false p q root) = _
      rw [hroot, hr.entering]
      exact decide_eq_decide.mpr (range x).2
    · show G.arc (move false p q _) (move false p q _) = _
      rw [move_A, move_B, h]
      exact hr.cross _ _
  · refine ⟨reverse G, .inr rfl, moving true p q, hroot, fun x => ?_, fun x => ?_, fun i j => ?_⟩
    · show G.arc (moving true p q x) (moving true p q root) = _
      rw [hroot, hr.entering]
      exact decide_eq_decide.mpr (range x).2
    · show G.arc (moving true p q root) (moving true p q x) = _
      rw [hroot, hr.leaving]
      exact decide_eq_decide.mpr (range x).1
    · show G.arc (move true p q _) (move true p q _) = _
      rw [move_A, move_B, h]
      exact hr.cross _ _

theorem reverse_candidate (hc : Candidate G) : Candidate (reverse G) :=
  ⟨fun x y z h₁ h₂ => hc.1 z y x h₂ h₁, fun s hn hs =>
    hc.2 s hn fun x hx y hy hxy => hs y hy x hx hxy.symm⟩

theorem reverse_degree (v : Fin 30) : degree (reverse G) v = degree G v := Nat.add_comm _ _

theorem pattern_level (small : FourInFifteen) (G : Oriented 30) (hc : Candidate G)
    (hd : ∀ v, 8 ≤ degree G v) (v : Fin 30) (hv : degree G v = 10) :
    ∃ (first : Equiv.Perm (Fin 30)) (M : Matrix55), first root = v ∧ Rooted M (rename G first) ∧
      ∃ H, (H = G ∨ H = reverse G) ∧ ∃ (name : Equiv.Perm (Fin 30)) (m : Nat),
        m ∈ level (triangles M) ∧ name root = v ∧ Rooted (decode m) (rename H name) ∧
          triangles (decode m) ≤ 17 ∧ ∃ w, Satisfies w (formula (decode m)) := by
  obtain ⟨first, M, hfirst, hr⟩ := rooting hc v hv
  have hc₁ : Candidate (rename G first) := ⟨rename_noTransitive hc.1, rename_noSix hc.2⟩
  have hd₁ : ∀ x, 8 ≤ degree (rename G first) x := fun x => by rw [rename_degree]; exact hd _
  obtain ⟨_, _, _, labelled⟩ := naming M _ hc₁ hd₁ hr
  have slackM := labelled.slack .A
  obtain ⟨s, hs⟩ := hall hc₁ hr
  obtain ⟨_, m, hm, same⟩ := matched s _ M rfl (by omega) hs
  obtain ⟨H, hH, second, hsecond, hr₂⟩ := same_rooted hr same
  obtain ⟨K, hK, hKH⟩ : ∃ K, (K = G ∨ K = reverse G) ∧ H = rename K first := by
    rcases hH with rfl | rfl
    · exact ⟨G, .inl rfl, rfl⟩
    · exact ⟨reverse G, .inr rfl, rfl⟩
  subst hKH
  have hcK : Candidate K := by
    rcases hK with rfl | rfl
    · exact hc
    · exact reverse_candidate hc
  have hdK : ∀ x, 8 ≤ degree K x := by
    rcases hK with rfl | rfl
    · exact hd
    · exact fun x => (reverse_degree x).symm ▸ hd x
  have hc₂ : Candidate (rename (rename K first) second) :=
    ⟨rename_noTransitive (rename_noTransitive hcK.1), rename_noSix (rename_noSix hcK.2)⟩
  have hd₂ : ∀ x, 8 ≤ degree (rename (rename K first) second) x := fun x => by
    rw [rename_degree, rename_degree]
    exact hdK _
  obtain ⟨third, hthird, hr₃, hl⟩ := naming _ _ hc₂ hd₂ hr₂
  have hc₃ : Candidate (rename (rename (rename K first) second) third) :=
    ⟨rename_noTransitive hc₂.1, rename_noSix hc₂.2⟩
  have hd₃ : ∀ x, 8 ≤ degree (rename (rename (rename K first) second) third) x := fun x => by
    rw [rename_degree]
    exact hd₂ _
  have slackm := hl.slack .A
  refine ⟨first, M, hfirst, hr, K, hK, (third.trans second).trans first, m, hm, ?_, hr₃, by omega,
    clause_statement _ _ hc₃.1 hr₃ hl (removed small hc₃ hd₃ hr₃)⟩
  rw [Equiv.trans_apply, Equiv.trans_apply, hthird _ root_not_outer, hsecond, hfirst]

theorem pattern_statement : PatternStatement := by
  intro small G hc hd v hv
  obtain ⟨_, _, _, _, H, hH, name, m, hm, h⟩ := pattern_level small G hc hd v hv
  exact ⟨H, hH, name, m, level_masks hm, h⟩

#print axioms pattern_statement

end Ramsey112
