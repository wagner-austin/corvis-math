import problems.erdos_112.Slack
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.PiLex

namespace Ramsey112

open Finset

variable {M : Matrix55} {G : Oriented 30}

section Rename

variable {name : Equiv.Perm (Fin 30)}

theorem rename_noTransitive (ht : NoTransitive G) : NoTransitive (rename G name) :=
  fun x y z => ht (name x) (name y) (name z)

theorem rename_noSix (h : NoSix G) : NoSix (rename G name) := by
  intro s hn hs
  have := h (s.map name) (hn.map name.injective) (by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact hs a ha b hb fun h => hxy (h ▸ rfl))
  simpa using this

theorem rename_degree (v : Fin 30) : degree (rename G name) v = degree G (name v) := by
  rw [degree_eq, degree_eq]
  congr 1
  · exact card_equiv name fun x =>
      ⟨fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩⟩
  · exact card_equiv name fun x =>
      ⟨fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩⟩

theorem fixes_member (hf : ∀ x, x ∉ outer → name x = x) (s : Side) (i : Fin 5) :
    name (member s i) = member s i := hf _ (member_not_outer s i)

theorem maps_outer (hf : ∀ x, x ∉ outer → name x = x) (x : Fin 30) :
    name x ∈ outer ↔ x ∈ outer := by
  constructor
  · intro h
    by_contra hx
    rw [hf x hx] at h
    exact hx h
  · intro h
    by_contra hx
    have := name.injective (hf _ hx)
    rw [this] at hx
    exact hx h

theorem rename_adj (x y : Fin 30) : adj (rename G name) x y = adj G (name x) (name y) := rfl

theorem rename_contacts (hf : ∀ x, x ∉ outer → name x = x) (s : Side) (x : Fin 30) :
    contacts (rename G name) s x = contacts G s (name x) := by
  simp only [contacts, rename_adj, fixes_member hf]

theorem rename_contact (hf : ∀ x, x ∉ outer → name x = x) (s : Side) (d : Sign) (i : Fin 5)
    (x : Fin 30) : contact (rename G name) s d i x = contact G s d i (name x) := by
  cases s <;> cases d <;> simp only [contact, rename, fixes_member hf]

theorem rename_role (hf : ∀ x, x ∉ outer → name x = x) (s : Side) (d : Sign) (i : Fin 5)
    (x : Fin 30) : Role (rename G name) s d i x ↔ Role G s d i (name x) := by
  simp only [Role, IsPrivate, rename_contacts hf, rename_contact hf, maps_outer hf]

theorem rename_rooted (hr : Rooted M G) (hf : ∀ x, x ∉ outer → name x = x) :
    Rooted M (rename G name) := by
  have hroot : name root = root := hf _ root_not_outer
  refine ⟨fun x => ?_, fun x => ?_, fun i j => ?_⟩
  · show G.arc (name root) (name x) = _
    rw [hroot]
    by_cases hx : x ∈ outer
    · rw [(outer_root hr ((maps_outer hf x).mpr hx)).1]
      have := mem_outer.mp hx
      exact (decide_eq_false (by omega)).symm
    · rw [hf x hx, hr.leaving]
  · show G.arc (name x) (name root) = _
    rw [hroot]
    by_cases hx : x ∈ outer
    · rw [(outer_root hr ((maps_outer hf x).mpr hx)).2]
      have := mem_outer.mp hx
      exact (decide_eq_false (by omega)).symm
    · rw [hf x hx, hr.entering]
  · show G.arc (name _) (name _) = _
    rw [fixes_member hf, fixes_member hf, hr.cross]

end Rename

theorem slot_outer (d : Sign) (i : Fin 5) : slot d i ∈ outer := by
  cases d <;> simp only [mem_outer, slot] <;> omega

theorem slot_lt (d : Sign) (i : Fin 5) : (slot d i).val < 20 := by
  cases d <;> simp only [slot] <;> omega

theorem slot_inj {d e : Sign} {i j : Fin 5} (h : slot d i = slot e j) : d = e ∧ i = j := by
  cases d <;> cases e <;> simp only [slot, Fin.mk.injEq] at h
  · exact ⟨rfl, Fin.ext (by omega)⟩
  · omega
  · omega
  · exact ⟨rfl, Fin.ext (by omega)⟩

theorem role_unique (hc : Candidate G) (hr : Rooted M G) {s : Side} {d : Sign} {i : Fin 5}
    {x y : Fin 30} (hx : Role G s d i x) (hy : Role G s d i y) : x = y := by
  have h := oneRole hc hr s d i
  rw [filled_eq] at h
  exact card_le_one.mp h x (mem_filter.mpr hx) y (mem_filter.mpr hy)

theorem private_role {s : Side} {x : Fin 30} (hx : x ∈ outer) (hp : IsPrivate G s x) :
    ∃ d i, Role G s d i x := by
  obtain ⟨i, hi⟩ := card_eq_one.mp hp
  have : i ∈ univ.filter fun i => adj G x (member s i) = true := hi ▸ mem_singleton_self i
  obtain ⟨d, hd⟩ := adj_contact (mem_filter.mp this).2
  exact ⟨d, i, hx, hp, hd⟩

def Placed (G : Oriented 30) (name : Equiv.Perm (Fin 30)) : Prop :=
  (∀ x, x ∉ outer → name x = x) ∧ ∀ d i x, Role (rename G name) .A d i x → x = slot d i

theorem placed_exists (hc : Candidate G) (hr : Rooted M G) :
    ∃ name : Equiv.Perm (Fin 30), Placed G name := by
  classical
  let f : Fin 30 → Fin 30 := fun x =>
    if h : ∃ p : Sign × Fin 5, Role G .A p.1 p.2 x then slot h.choose.1 h.choose.2 else x
  let S : Finset (Fin 30) :=
    univ.filter fun x => x ∉ outer ∨ ∃ p : Sign × Fin 5, Role G .A p.1 p.2 x
  have fout : ∀ x, x ∉ outer → f x = x := by
    intro x hx
    have : ¬ ∃ p : Sign × Fin 5, Role G .A p.1 p.2 x := fun ⟨p, hp⟩ => hx hp.1
    simp only [f, this, dite_false]
  have fslot : ∀ d i x, Role G .A d i x → f x = slot d i := by
    intro d i x h
    have hex : ∃ p : Sign × Fin 5, Role G .A p.1 p.2 x := ⟨(d, i), h⟩
    have hs := hex.choose_spec
    have hi : hex.choose.2 = i := only_contact h.2.1 (contact_adj hs.2.2) (contact_adj h.2.2)
    have hd : hex.choose.1 = d := by
      have h₁ := hs.2.2
      have h₂ := h.2.2
      rw [hi] at h₁
      have := contact_split (G := G) .A i x
      rw [ite_eq_left (contact_adj h₂)] at this
      cases h₃ : hex.choose.1 <;> cases d <;> simp_all
    simp only [f, hex, dite_true]
    rw [hi, hd]
  have inj : Set.InjOn f S := by
    intro x hx y hy hxy
    rcases (mem_filter.mp hx).2 with hx | ⟨p, hx⟩ <;>
      rcases (mem_filter.mp hy).2 with hy | ⟨q, hy⟩
    · rwa [fout x hx, fout y hy] at hxy
    · rw [fout x hx, fslot _ _ _ hy] at hxy
      exact (hx (hxy ▸ slot_outer _ _)).elim
    · rw [fout y hy, fslot _ _ _ hx] at hxy
      exact (hy (hxy ▸ slot_outer _ _)).elim
    · rw [fslot _ _ _ hx, fslot _ _ _ hy] at hxy
      obtain ⟨h₁, h₂⟩ := slot_inj hxy
      rw [h₁, h₂] at hx
      exact role_unique hc hr hx hy
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset (Fin 30)))
    (by simp) (subset_univ (S.image f)) inj
  let e : Equiv.Perm (Fin 30) := g.trans (Equiv.subtypeUnivEquiv fun x => mem_univ x)
  have he : ∀ x ∈ S, e x = f x := hg
  have fix : ∀ x, x ∉ outer → e.symm x = x := by
    intro x hx
    rw [Equiv.symm_apply_eq, he x (mem_filter.mpr ⟨mem_univ _, .inl hx⟩), fout x hx]
  refine ⟨e.symm, fix, fun d i x h => ?_⟩
  rw [rename_role fix] at h
  have := he _ (mem_filter.mpr ⟨mem_univ _, .inr ⟨(d, i), h⟩⟩)
  rwa [Equiv.apply_symm_apply, fslot d i _ h] at this

def typ (H : Oriented 30) (p q : Fin 30) : Bool :=
  if p ∈ outer ∧ contacts H .A p ≠ 1 ∧ q.val < 20 then bit H p ⟨q.val, by omega⟩ else false

def mat (H : Oriented 30) (p q : Fin 30) : Bool :=
  if p ∈ outer ∧ q ∈ outer then adj H p q else false

abbrev Place := Fin 2 ×ₗ (Fin 30 ×ₗ Fin 30)

def score (H : Oriented 30) (i : Place) : Bool :=
  if (ofLex i).1 = 0 then typ H (ofLex (ofLex i).2).1 (ofLex (ofLex i).2).2
  else mat H (ofLex (ofLex i).2).1 (ofLex (ofLex i).2).2

theorem place_lt {b c : Fin 2} {p q r s : Fin 30} :
    (toLex (b, toLex (p, q)) : Place) < toLex (c, toLex (r, s)) ↔
      b < c ∨ b = c ∧ (p < r ∨ p = r ∧ q < s) := by
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]

section Swap

variable {H : Oriented 30} {name : Equiv.Perm (Fin 30)}

theorem bit_low (hf : ∀ x, x ∉ outer → name x = x) (p : Fin 30) (k : Fin 39) (hk : k.val < 20) :
    bit (rename H name) p k = bit H (name p) k := by
  have low : ∀ (m : Nat) (h : m < 30), m < 10 → name ⟨m, h⟩ = ⟨m, h⟩ := fun m h hm =>
    hf _ (by rw [mem_outer]; simp only; omega)
  unfold bit
  split_ifs with h₁ h₂ h₃
  · rw [rename_adj, low k.val _ (by omega)]
  · show H.arc _ (name _) = _
    rw [low (k.val - 5) _ (by omega)]
  · rw [rename_adj, low (k.val - 5) _ (by omega)]
  · show H.arc _ (name _) = _
    rw [low (k.val - 10) _ (by omega)]

theorem bit_high (p z : Fin 30) (hz : z ∈ outer) :
    bit H p ⟨z.val + 10, by have := mem_outer.mp hz; omega⟩ = adj H p z := by
  have := mem_outer.mp hz
  unfold bit
  simp only [show ¬ z.val + 10 < 5 by omega, show ¬ z.val + 10 < 10 by omega,
    show ¬ z.val + 10 < 15 by omega, show ¬ z.val + 10 < 20 by omega, dite_false,
    Nat.add_sub_cancel]

theorem typ_rename (hf : ∀ x, x ∉ outer → name x = x) (p q : Fin 30) :
    typ (rename H name) p q = typ H (name p) q := by
  unfold typ
  rw [rename_contacts hf]
  simp only [maps_outer hf]
  split_ifs with h
  · exact bit_low hf p _ h.2.2
  · rfl

theorem mat_rename (hf : ∀ x, x ∉ outer → name x = x) (p q : Fin 30) :
    mat (rename H name) p q = mat H (name p) (name q) := by
  unfold mat
  simp only [maps_outer hf, rename_adj]

theorem improve {x y : Fin 30} (hx : x ∈ outer) (hy : y ∈ outer) (hxy : x < y)
    (px : contacts H .A x ≠ 1) (py : contacts H .A y ≠ 1) (h : ¬ NotBelow H x y) :
    ∃ i : Place, (∀ j < i, score H j = score (rename H (Equiv.swap x y)) j) ∧
      score H i < score (rename H (Equiv.swap x y)) i := by
  have hf : ∀ z, z ∉ outer → Equiv.swap x y z = z := fun z hz =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hz (h ▸ hx)) (fun h => hz (h ▸ hy))
  have stay : ∀ {z}, z ≠ x → z ≠ y → Equiv.swap x y z = z := fun h₁ h₂ =>
    Equiv.swap_apply_of_ne_of_ne h₁ h₂
  unfold NotBelow at h
  push Not at h
  obtain ⟨k, hk, same, ytrue, xfalse⟩ := h
  have xfalse : bit H x k = false := by simpa using xfalse
  by_cases hk20 : k.val < 20
  · refine ⟨toLex (0, toLex (x, ⟨k.val, by omega⟩)), ?_, ?_⟩
    · rintro ⟨b, p, q⟩ hj
      rcases place_lt.mp hj with hb | ⟨hb, rest⟩
      · exact absurd hb (by simp)
      · have hb : b = 0 := hb
        subst hb
        show typ H p q = typ _ p q
        rw [typ_rename hf]
        rcases rest with hp | ⟨hp, hq⟩
        · rw [stay (ne_of_lt hp) (ne_of_lt (hp.trans hxy))]
        · rw [hp, Equiv.swap_apply_left]
          have hq' : q.val < k.val := hq
          unfold typ
          rw [ite_eq_left ⟨hx, px, by omega⟩, ite_eq_left ⟨hy, py, by omega⟩]
          exact same ⟨q.val, by omega⟩ hq' (.inl (show q.val < 20 by omega))
    · show typ H x _ < typ _ x _
      rw [typ_rename hf, Equiv.swap_apply_left]
      unfold typ
      rw [ite_eq_left ⟨hx, px, hk20⟩, ite_eq_left ⟨hy, py, hk20⟩]
      show bit H x k < bit H y k
      rw [xfalse, ytrue]
      decide
  · have hc₀ : k.val - 10 < 29 := by omega
    obtain ⟨c, hcval⟩ : ∃ c : Fin 30, c.val = k.val - 10 := ⟨⟨k.val - 10, by omega⟩, rfl⟩
    have hc : c ∈ outer := mem_outer.mpr (by omega)
    have hkc : k = ⟨c.val + 10, by omega⟩ := Fin.ext (by simp only; omega)
    have hcx : c ≠ x := by
      rintro rfl
      rcases hk with hk | hk
      · exact hk20 hk
      · exact hk.1 hcval.symm
    have hcy : c ≠ y := by
      rintro rfl
      rcases hk with hk | hk
      · exact hk20 hk
      · exact hk.2 hcval.symm
    rw [hkc, bit_high _ _ hc] at ytrue xfalse
    have before : ∀ z ∈ outer, z < c → z ≠ x → z ≠ y → adj H x z = adj H y z := by
      intro z hz hzc hzx hzy
      have hzc' : z.val < c.val := hzc
      rw [← bit_high x z hz, ← bit_high y z hz]
      refine same _ (show z.val + 10 < k.val by omega) (.inr ⟨?_, ?_⟩)
      · simpa [Fin.ext_iff] using hzx
      · simpa [Fin.ext_iff] using hzy
    have types : ∀ q, typ H x q = typ H y q := by
      intro q
      unfold typ
      by_cases hq : q.val < 20
      · rw [ite_eq_left ⟨hx, px, hq⟩, ite_eq_left ⟨hy, py, hq⟩]
        exact same ⟨q.val, by omega⟩ (show q.val < k.val by omega) (.inl hq)
      · simp only [hq, and_false, ite_false]
    have types' : ∀ p q, typ H p q = typ (rename H (Equiv.swap x y)) p q := by
      intro p q
      rw [typ_rename hf]
      by_cases hpx : p = x
      · rw [hpx, Equiv.swap_apply_left, types]
      · by_cases hpy : p = y
        · rw [hpy, Equiv.swap_apply_right, types]
        · rw [stay hpx hpy]
    have above : ∀ p q, p < c → p ≠ x → p ≠ y →
        mat H p q = mat (rename H (Equiv.swap x y)) p q := by
      intro p q hpc hpx hpy
      rw [mat_rename hf, stay hpx hpy]
      by_cases hp : p ∈ outer
      · have e := before p hp hpc hpx hpy
        by_cases hqx : q = x
        · rw [hqx, Equiv.swap_apply_left]
          simp only [mat, hp, hx, hy, and_self, ite_true]
          rw [adj_comm p x, adj_comm p y, e]
        · by_cases hqy : q = y
          · rw [hqy, Equiv.swap_apply_right]
            simp only [mat, hp, hx, hy, and_self, ite_true]
            rw [adj_comm p x, adj_comm p y, e]
          · rw [stay hqx hqy]
      · simp only [mat, hp, false_and, ite_false]
    rcases lt_or_gt_of_ne hcx with hlt | hgt
    · refine ⟨toLex (1, toLex (c, x)), ?_, ?_⟩
      · rintro ⟨b, p, q⟩ hj
        rcases place_lt.mp hj with hb | ⟨hb, rest⟩
        · have hb : b = 0 := by
            have : b < (1 : Fin 2) := hb
            omega
          subst hb
          exact types' p q
        · have hb : b = 1 := hb
          subst hb
          show mat H p q = mat _ p q
          rcases rest with hp | ⟨hp, hq⟩
          · exact above p q hp (ne_of_lt (hp.trans hlt)) (ne_of_lt ((hp.trans hlt).trans hxy))
          · rw [hp, mat_rename hf, stay hcx hcy, stay (ne_of_lt hq) (ne_of_lt (hq.trans hxy))]
      · show mat H c x < mat _ c x
        rw [mat_rename hf, stay hcx hcy, Equiv.swap_apply_left]
        simp only [mat, hc, hx, hy, and_self, ite_true]
        rw [adj_comm c x, adj_comm c y, xfalse, ytrue]
        decide
    · refine ⟨toLex (1, toLex (x, c)), ?_, ?_⟩
      · rintro ⟨b, p, q⟩ hj
        rcases place_lt.mp hj with hb | ⟨hb, rest⟩
        · have hb : b = 0 := by
            have : b < (1 : Fin 2) := hb
            omega
          subst hb
          exact types' p q
        · have hb : b = 1 := hb
          subst hb
          show mat H p q = mat _ p q
          rcases rest with hp | ⟨hp, hq⟩
          · exact above p q (hp.trans hgt) (ne_of_lt hp) (ne_of_lt (hp.trans hxy))
          · rw [hp, mat_rename hf, Equiv.swap_apply_left]
            by_cases hqx : q = x
            · rw [hqx, Equiv.swap_apply_left]
              simp only [mat, hx, hy, and_self, ite_true, adj_self]
            · by_cases hqy : q = y
              · rw [hqy, Equiv.swap_apply_right]
                simp only [mat, hx, hy, and_self, ite_true]
                exact adj_comm _ _
              · rw [stay hqx hqy]
                by_cases hq' : q ∈ outer
                · simp only [mat, hx, hy, hq', and_self, ite_true]
                  exact before q hq' hq hqx hqy
                · simp only [mat, hq', and_false, ite_false]
      · show mat H x c < mat _ x c
        rw [mat_rename hf, Equiv.swap_apply_left, stay hcx hcy]
        simp only [mat, hc, hx, hy, and_self, ite_true]
        rw [xfalse, ytrue]
        decide

end Swap

theorem naming : NamingStatement := by
  classical
  intro M G hc hd hr
  obtain ⟨first, hfirst⟩ := placed_exists hc hr
  obtain ⟨name, hname, best⟩ := exists_max_image
    (univ.filter fun e : Equiv.Perm (Fin 30) => Placed G e)
    (fun e => toLex (score (rename G e))) ⟨first, mem_filter.mpr ⟨mem_univ _, hfirst⟩⟩
  obtain ⟨hf, hplace⟩ := (mem_filter.mp hname).2
  have hc' : Candidate (rename G name) := ⟨rename_noTransitive hc.1, rename_noSix hc.2⟩
  have hr' : Rooted M (rename G name) := rename_rooted hr hf
  have hd' : ∀ v, 8 ≤ degree (rename G name) v := fun v => by rw [rename_degree]; exact hd _
  refine ⟨name, hf, hr', ?_⟩
  exact
    { touched := fun s x hx => touched hc' hr' s hx
      oneRole := oneRole hc' hr'
      blocked := blocked hc' hr'
      notAbove := notAbove hc' hr'
      notFarBelow := notFarBelow hc' hr' hd'
      pair := fun s d i j hij => pair hc' hr' s d hij
      slack := slack hc' hr'
      ownSlot := hplace
      slotRole := by
        intro d i hp
        obtain ⟨e, j, h⟩ := private_role (slot_outer d i) hp
        obtain ⟨h₁, h₂⟩ := slot_inj (hplace e j _ h)
        rwa [← h₁, ← h₂] at h
      tail := by
        intro x h₁ h₂
        have hx : x ∈ outer := mem_outer.mpr ⟨by omega, h₂⟩
        have := touched hc' hr' .A hx
        by_contra h
        obtain ⟨d, i, h⟩ := private_role hx (show contacts (rename G name) .A x = 1 by omega)
        have := slot_lt d i
        rw [← hplace d i x h] at this
        omega
      order := by
        intro x hx y hy hxy px py
        by_contra h
        obtain ⟨i, before, better⟩ := improve hx hy hxy px py h
        have fix : ∀ z, z ∉ outer → Equiv.swap x y z = z := fun z hz =>
          Equiv.swap_apply_of_ne_of_ne (fun h => hz (h ▸ hx)) (fun h => hz (h ▸ hy))
        have placed : Placed G ((Equiv.swap x y).trans name) := by
          refine ⟨fun z hz => ?_, fun d j z hz => ?_⟩
          · rw [Equiv.trans_apply, fix z hz, hf z hz]
          · have hz' : Role (rename G name) .A d j (Equiv.swap x y z) :=
              (rename_role (G := rename G name) fix .A d j z).mp hz
            have h₁ : Equiv.swap x y z ≠ x := fun e => px (e ▸ hz'.2.1)
            have h₂ : Equiv.swap x y z ≠ y := fun e => py (e ▸ hz'.2.1)
            have h₃ := Equiv.swap_apply_of_ne_of_ne h₁ h₂
            rw [Equiv.swap_apply_self] at h₃
            rw [h₃]
            exact hplace d j _ hz'
        have := best _ (mem_filter.mpr ⟨mem_univ _, placed⟩)
        exact absurd this (not_le_of_gt ⟨i, before, better⟩) }

#print axioms naming

end Ramsey112
