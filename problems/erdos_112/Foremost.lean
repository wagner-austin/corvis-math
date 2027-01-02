import problems.erdos_112.SymmetryStatement
import problems.erdos_112.Eleven

namespace Ramsey112

open Finset

variable {M : Matrix55} {G : Oriented 30}

section Shown

def Shows (G : Oriented 30) : Trait → Prop
  | .present d i => ∃ x, Role G .A d i x
  | .touch d i j => ∃ x, Role G .A d i x ∧ adj G x (member .B j) = true
  | .leaving d i j => ∃ x, Role G .A d i x ∧ G.arc x (member .B j) = true
  | .joined d i e k => ∃ x y, Role G .A d i x ∧ Role G .A e k y ∧ adj G x y = true

open Classical in
noncomputable def shown (G : Oriented 30) (x : Trait) : Bool := decide (Shows G x)

theorem joined_comm (d : Sign) (i : Fin 5) (e : Sign) (k : Fin 5) :
    Shows G (.joined d i e k) ↔ Shows G (.joined e k d i) := by
  constructor <;> rintro ⟨x, y, hx, hy, h⟩ <;> exact ⟨y, x, hy, hx, by rw [adj_comm]; exact h⟩

structure Carries (n : Equiv.Perm (Fin 30)) (p q : Equiv.Perm (Fin 5)) : Prop where
  onA : ∀ i, n (member .A i) = member .A (p i)
  onB : ∀ j, n (member .B j) = member .B (q j)
  outside : ∀ x, n x ∈ outer ↔ x ∈ outer

variable {n : Equiv.Perm (Fin 30)} {p q : Equiv.Perm (Fin 5)}

theorem Carries.role (h : Carries n p q) (d : Sign) (i : Fin 5) (x : Fin 30) :
    Role (rename G n) .A d i x ↔ Role G .A d (p i) (n x) := by
  have count : contacts (rename G n) .A x = contacts G .A (n x) := by
    unfold contacts
    refine card_equiv p fun i => ?_
    simp only [mem_filter, mem_univ, true_and, rename_adj, h.onA]
  have sign : contact (rename G n) .A d i x = contact G .A d (p i) (n x) := by
    cases d <;> simp only [contact, rename, h.onA]
  simp only [Role, IsPrivate, count, sign, h.outside]

theorem Carries.shows (h : Carries n p q) (t : Trait) :
    Shows (rename G n) t ↔ Shows G (t.move p q) := by
  cases t with
  | present d i =>
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨n x, (h.role d i x).mp hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨n.symm x, (h.role d i _).mpr (by rwa [n.apply_symm_apply])⟩
  | touch d i j =>
    constructor
    · rintro ⟨x, hx, hj⟩
      exact ⟨n x, (h.role d i x).mp hx, by rw [← h.onB]; exact hj⟩
    · rintro ⟨x, hx, hj⟩
      refine ⟨n.symm x, (h.role d i _).mpr (by rwa [n.apply_symm_apply]), ?_⟩
      rw [rename_adj, n.apply_symm_apply, h.onB]
      exact hj
  | leaving d i j =>
    constructor
    · rintro ⟨x, hx, hj⟩
      exact ⟨n x, (h.role d i x).mp hx, by rw [← h.onB]; exact hj⟩
    · rintro ⟨x, hx, hj⟩
      refine ⟨n.symm x, (h.role d i _).mpr (by rwa [n.apply_symm_apply]), ?_⟩
      show G.arc (n _) (n _) = true
      rw [n.apply_symm_apply, h.onB]
      exact hj
  | joined d i e k =>
    have key : Shows (rename G n) (.joined d i e k) ↔ Shows G (.joined d (p i) e (p k)) := by
      constructor
      · rintro ⟨x, y, hx, hy, hj⟩
        exact ⟨n x, n y, (h.role d i x).mp hx, (h.role e k y).mp hy, hj⟩
      · rintro ⟨x, y, hx, hy, hj⟩
        refine ⟨n.symm x, n.symm y, (h.role d i _).mpr (by rwa [n.apply_symm_apply]),
          (h.role e k _).mpr (by rwa [n.apply_symm_apply]), ?_⟩
        rw [rename_adj, n.apply_symm_apply, n.apply_symm_apply]
        exact hj
    rw [key]
    simp only [Trait.move]
    split_ifs
    · exact Iff.rfl
    · exact joined_comm _ _ _ _

end Shown

section Largest

def value : List Bool → Nat
  | [] => 0
  | a :: r => (if a then 2 ^ r.length else 0) + value r

theorem value_lt : ∀ l : List Bool, value l < 2 ^ l.length
  | [] => by simp [value]
  | a :: r => by
    have := value_lt r
    rw [value, List.length_cons, Nat.pow_succ]
    split_ifs <;> omega

theorem falling_value {α : Type} (f g : α → Bool) : ∀ l : List α,
    value (l.map g) ≤ value (l.map f) → Falling (l.map fun x => (f x, g x))
  | [], _ => trivial
  | a :: r, h => by
    have h₁ := value_lt (r.map f)
    have h₂ := value_lt (r.map g)
    simp only [List.map_cons, value, List.length_map] at h h₁ h₂
    refine ⟨fun hg => ?_, fun e => falling_value f g r ?_⟩
    · by_contra hf
      simp only [hg, hf, ite_true, ite_false] at h
      omega
    · rw [e] at h
      omega

def Foremost (G : Oriented 30) (M : Matrix55) : Prop :=
  ∀ s ∈ symmetries M,
    Falling (traits.map fun x => (shown G x, shown G (x.move (pick s.1) (pick s.2))))

theorem orders_injective : ∀ o ∈ orders 5 (List.finRange 5), Function.Injective (pick o) := by
  have : ∀ o ∈ orders 5 (List.finRange 5), ∀ i j : Fin 5, pick o i = pick o j → i = j := by
    decide +kernel
  exact fun o ho i j => this o ho i j

theorem symmetry_perms {s : List (Fin 5) × List (Fin 5)} (h : s ∈ symmetries M) :
    ∃ p q : Equiv.Perm (Fin 5), (p : Fin 5 → Fin 5) = pick s.1 ∧ (q : Fin 5 → Fin 5) = pick s.2 ∧
      ∀ i j, M (p i) (q j) = M i j := by
  obtain ⟨h₁, h₂⟩ := List.mem_filter.mp h
  obtain ⟨a, ha, h₃⟩ := List.mem_flatMap.mp h₁
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h₃
  have keep := (of_decide_eq_true h₂).2
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (orders_injective a ha)),
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (orders_injective b hb)), rfl, rfl, keep⟩

theorem moving_carries (p q : Equiv.Perm (Fin 5)) : Carries (moving false p q) p q where
  onA := move_A false p q
  onB := move_B false p q
  outside x := by
    by_cases h : x.val < 10
    · have := moving_range false p q x
      simp only [Bool.false_eq_true, ite_false] at this
      rw [mem_outer, mem_outer]
      omega
    · rw [show moving false p q x = x from move_far false p q h]

theorem Carries.after {n : Equiv.Perm (Fin 30)} {p q : Equiv.Perm (Fin 5)} (h : Carries n p q)
    {m : Equiv.Perm (Fin 30)} (hm : ∀ x, x ∉ outer → m x = x) : Carries (m.trans n) p q where
  onA i := by rw [Equiv.trans_apply, fixes_member hm, h.onA]
  onB j := by rw [Equiv.trans_apply, fixes_member hm, h.onB]
  outside x := by rw [Equiv.trans_apply, h.outside, maps_outer hm]

theorem moving_rooted (hr : Rooted M G) {p q : Equiv.Perm (Fin 5)}
    (keep : ∀ i j, M (p i) (q j) = M i j) : Rooted M (rename G (moving false p q)) := by
  have hroot : moving false p q root = root := move_far false p q (x := root) (by decide)
  have range := moving_range false p q
  refine ⟨fun x => ?_, fun x => ?_, fun i j => ?_⟩
  · show G.arc (moving false p q root) (moving false p q x) = _
    rw [hroot, hr.leaving]
    exact decide_eq_decide.mpr (range x).1
  · show G.arc (moving false p q x) (moving false p q root) = _
    rw [hroot, hr.entering]
    exact decide_eq_decide.mpr (range x).2
  · show G.arc (move false p q _) (move false p q _) = _
    rw [move_A, move_B]
    exact (hr.cross _ _).trans (keep i j)

theorem rename_candidate (hc : Candidate G) (n : Equiv.Perm (Fin 30)) : Candidate (rename G n) :=
  ⟨rename_noTransitive hc.1, rename_noSix hc.2⟩

theorem foremost_exists (hc : Candidate G) (hd : ∀ v, 8 ≤ degree G v) (hr : Rooted M G) :
    ∃ n : Equiv.Perm (Fin 30), n root = root ∧ Rooted M (rename G n) ∧
      Labelled (rename G n) M ∧ Foremost (rename G n) M := by
  classical
  obtain ⟨first, hf, hr₁, hl₁⟩ := naming M G hc hd hr
  obtain ⟨n, hn, best⟩ := exists_max_image
    (univ.filter fun e : Equiv.Perm (Fin 30) =>
      e root = root ∧ Rooted M (rename G e) ∧ Labelled (rename G e) M)
    (fun e => value (traits.map (shown (rename G e))))
    ⟨first, mem_filter.mpr ⟨mem_univ _, hf _ root_not_outer, hr₁, hl₁⟩⟩
  obtain ⟨hroot, hr₂, hl₂⟩ := (mem_filter.mp hn).2
  refine ⟨n, hroot, hr₂, hl₂, fun s hs => ?_⟩
  obtain ⟨p, q, hp, hq, keep⟩ := symmetry_perms hs
  have hr₃ := moving_rooted hr₂ keep
  have hc₃ := rename_candidate (rename_candidate hc n) (moving false p q)
  have hd₃ : ∀ v, 8 ≤ degree (rename (rename G n) (moving false p q)) v := fun v => by
    rw [rename_degree, rename_degree]
    exact hd _
  obtain ⟨last, hlast, hr₄, hl₄⟩ := naming M _ hc₃ hd₃ hr₃
  have carries := (moving_carries p q).after hlast
  have := best ((last.trans (moving false p q)).trans n) (mem_filter.mpr ⟨mem_univ _, by
    rw [Equiv.trans_apply, Equiv.trans_apply, hlast _ root_not_outer,
      show moving false p q root = root from move_far false p q (x := root) (by decide), hroot],
    hr₄, hl₄⟩)
  refine falling_value _ _ traits ?_
  have same : shown (rename G ((last.trans (moving false p q)).trans n)) =
      fun x => shown (rename G n) (x.move (pick s.1) (pick s.2)) := by
    funext x
    rw [← hp, ← hq]
    exact decide_eq_decide.mpr (carries.shows (G := rename G n) x)
  rwa [same] at this

end Largest

end Ramsey112
