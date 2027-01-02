import problems.erdos_112.CoverStatement
import problems.erdos_112.Subset

namespace Ramsey112

theorem holds_neg {w : Nat → Bool} {x : Int} (hx : x ≠ 0) : holds w (-x) = !holds w x := by
  unfold holds
  rw [Int.natAbs_neg]
  by_cases h : 0 < x
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega), Bool.not_not]

theorem assume_sound {w : Nat → Bool} {x : Int} {l : List (List Int)} (hx : holds w x = true)
    (h : ∃ p ∈ assume x l, ∀ y ∈ p, holds w y = true) : ∃ p ∈ l, ∀ y ∈ p, holds w y = true := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  refine ⟨q, (List.mem_filter.mp hq).1, fun y hy => ?_⟩
  by_cases e : y = x
  · rw [e]
    exact hx
  · exact hw y (List.mem_filter.mpr ⟨hy, by simpa using e⟩)

theorem covers_sound (w : Nat → Bool) : ∀ (n : Nat) (l : List (List Int)), covers n l = true →
    ∃ p ∈ l, ∀ y ∈ p, holds w y = true
  | n, [], h => by cases n <;> simp [covers] at h
  | n, [] :: r, _ => ⟨[], List.mem_cons_self, by simp⟩
  | 0, (x :: p) :: r, h => by simp [covers] at h
  | n + 1, (x :: p) :: r, h => by
    unfold covers at h
    by_cases hx : x = 0
    · simp [hx] at h
    · rw [ite_eq_right hx, Bool.and_eq_true] at h
      cases hw : holds w x with
      | true => exact assume_sound hw (covers_sound w n _ h.1)
      | false =>
        exact assume_sound (by rw [holds_neg hx, hw]; rfl) (covers_sound w n _ h.2)

theorem cover_refutes {f : List (List Int)} {n : Nat} {l : List (List Int)}
    (h : covers n l = true) (r : ∀ p ∈ l, LeafRefuted f p) : ¬ ∃ w, Satisfies w f := by
  rintro ⟨w, hw⟩
  obtain ⟨p, hp, hy⟩ := covers_sound w n l h
  refine r p hp ⟨w, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨y, hyp, rfl⟩ := List.mem_map.mp hc
    exact ⟨y, List.mem_singleton_self _, hy y hyp⟩
  · exact hw c hc

theorem leaf_kept {f g : List (List Int)} (sub : ∀ c ∈ f, c ∈ g) {p : List Int}
    (h : LeafRefuted f p) : LeafRefuted g p := fun ⟨w, hw⟩ => h ⟨w, fun c hc => hw c (by
  rcases List.mem_append.mp hc with hc | hc
  · exact List.mem_append_left _ hc
  · exact List.mem_append_right _ (sub c hc))⟩

theorem cover_statement : CoverStatement := by
  intro m depth leaves h r
  exact cover_refutes h fun p hp => (r p hp).elim (leaf_kept (subset_statement (decode m))) id

#print axioms cover_statement

end Ramsey112
