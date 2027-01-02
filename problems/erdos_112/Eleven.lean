import problems.erdos_112.ElevenStatement
import problems.erdos_112.Patterns

namespace Ramsey112

open Finset

theorem through_triangles {M : Matrix55} {G : Oriented 30} {name : Equiv.Perm (Fin 30)}
    (hr : Rooted M (rename G name)) : through G (name root) = triangles M := by
  unfold through triangles
  symm
  refine card_bij (fun p _ => (name (member .A p.1), name (member .B p.2))) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (root_member hr p.1).1,
      (hr.cross p.1 p.2).trans (mem_filter.mp hp).2, (root_member hr p.2).2⟩
  · intro p _ q _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (member_inj .A (name.injective h₁)) (member_inj .B (name.injective h₂))
  · rintro ⟨x, y⟩ h
    obtain ⟨_, h₁, h₂, h₃⟩ := mem_filter.mp h
    obtain ⟨a, rfl⟩ := name.surjective x
    obtain ⟨b, rfl⟩ := name.surjective y
    have ha : a.val < 5 := of_decide_eq_true ((hr.leaving a).symm.trans h₁)
    have hb : 5 ≤ b.val ∧ b.val < 10 := of_decide_eq_true ((hr.entering b).symm.trans h₃)
    have ea : a = member .A ⟨a.val, ha⟩ := rfl
    have eb : b = member .B ⟨b.val - 5, by omega⟩ :=
      Fin.ext (show b.val = 5 + (b.val - 5) by omega)
    refine ⟨(⟨a.val, ha⟩, ⟨b.val - 5, by omega⟩), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [← hr.cross, ← ea, ← eb]
      exact h₂
    · rw [← ea, ← eb]

theorem level_eleven {t m : Nat} (ht : 11 ≤ t) (h : m ∈ level t) : m ∈ masksFromEleven := by
  unfold masksFromEleven
  simp only [List.mem_append]
  unfold level at h
  split at h <;> first | (exfalso; omega) | (simp only [h, true_or, or_true]) | (simp at h)

theorem eleven_statement : ElevenStatement := by
  intro small good refuted G hc
  obtain ⟨hd, v, hv, ht⟩ := good G hc
  obtain ⟨first, M, hfirst, hr, _, _, _, m, hm, _, _, _, h⟩ := pattern_level small G hc hd v hv
  rw [← hfirst, through_triangles hr] at ht
  exact refuted m (level_eleven ht hm) h

#print axioms eleven_statement

end Ramsey112
