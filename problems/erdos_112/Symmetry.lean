import problems.erdos_112.Kept

namespace Ramsey112

open Finset

variable {M : Matrix55} {G : Oriented 30}

section Chain

section Opaque

attribute [local irreducible] emitKept

private theorem formulaKept_def : formulaKept = fun M => (draftKept M).clauses.reverse := rfl

private theorem draftKept_def : draftKept = fun M => (emitKept M ⟨1, [[1]]⟩).2 := rfl

theorem kept_bounded (ht : NoTransitive G) (hr : Rooted M G) (hl : Labelled G M)
    (hm : Removed G) (hf : Foremost G M) : ∃ v, Satisfies v (formulaKept M) ∧
      ∀ c ∈ formulaKept M, ∀ x ∈ c, 1 ≤ x.natAbs ∧ x.natAbs ≤ (draftKept M).last := by
  rw [congrFun formulaKept_def M, congrFun draftKept_def M]
  exact extract (emitKept M) fun W => wp_emitKept ht hr hl hm hf W

end Opaque

section Closed

attribute [local irreducible] formula formulaKept draftKept

theorem kept_satisfied (ht : NoTransitive G) (hr : Rooted M G) (hl : Labelled G M)
    (hm : Removed G) (hf : Foremost G M) : ∃ w, Satisfies w (formulaKept M) := by
  obtain ⟨v, h⟩ := kept_bounded ht hr hl hm hf
  exact ⟨v, h.1⟩

theorem both_formulas (small : FourInFifteen) (hc : Candidate G) (hd : ∀ v, 8 ≤ degree G v)
    (hr : Rooted M G) :
    (∃ w, Satisfies w (formula M)) ∧ ∃ w, Satisfies w (formulaKept M) := by
  obtain ⟨n, _, hr₁, hl, hf⟩ := foremost_exists hc hd hr
  have hc₁ := rename_candidate hc n
  have hd₁ : ∀ v, 8 ≤ degree (rename G n) v := fun v => by rw [rename_degree]; exact hd _
  have hm := removed small hc₁ hd₁ hr₁
  exact ⟨clause_statement M _ hc₁.1 hr₁ hl hm, kept_satisfied hc₁.1 hr₁ hl hm hf⟩

theorem symmetry_statement : SymmetryStatement := by
  intro small good refuted G hc
  obtain ⟨hd, v, hv, ht⟩ := good G hc
  obtain ⟨first, M, hfirst, hr, H, hH, name, m, hm, _, hr₂, _, _⟩ :=
    pattern_level small G hc hd v hv
  rw [← hfirst, through_triangles hr] at ht
  have hcH : Candidate H := by
    rcases hH with rfl | rfl
    · exact hc
    · exact reverse_candidate hc
  have hdH : ∀ x, 8 ≤ degree H x := by
    rcases hH with rfl | rfl
    · exact hd
    · exact fun x => (reverse_degree x).symm ▸ hd x
  obtain ⟨plain, kept⟩ := both_formulas small (rename_candidate hcH name)
    (fun x => by rw [rename_degree]; exact hdH _) hr₂
  rcases refuted m (level_eleven ht hm) with h | h
  · exact h plain
  · exact h kept

end Closed

end Chain

#print axioms symmetry_statement

end Ramsey112
