import problems.erdos_112.Order
import problems.erdos_112.Sixes

namespace Ramsey112

theorem start (cs : List (List Int)) (h : cs = [[1]]) :
    Good ⟨1, fun _ => true⟩ cs := by
  subst h
  refine ⟨rfl, le_rfl, fun c hc => ?_⟩
  obtain rfl := List.mem_singleton.mp hc
  exact ⟨fun x hx => by
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨by decide, by decide⟩, 1, List.mem_singleton_self _, rfl⟩

theorem wp_emit {M : Matrix55} {G : Oriented 30} (ht : NoTransitive G) (hr : Rooted M G)
    (hl : Labelled G M) (hm : Removed G) (W : World) : Wp (emit M) W Any := by
  refine (wp_arcs G W).bind fun t V _ h => ?_
  refine Wp.withBase fun base => ?_
  have h := named ht hr base h
  refine (wp_triples ht h).bind fun _ V₁ e₁ _ => ?_
  have h := h.mono e₁
  refine (wp_degrees hm h).bind fun _ V₂ e₂ _ => ?_
  have h := h.mono e₂
  refine (wp_side hl h .A).bind fun T V₃ e₃ hT => ?_
  have h := h.mono e₃
  refine (wp_side hl h .B).bind fun _ V₄ e₄ _ => ?_
  have h := h.mono e₄
  refine (wp_ordering hl h (hT.mono e₄)).bind fun _ V₅ e₅ _ => ?_
  exact wp_sixes ht hr hm (h.mono e₅)

theorem extract (m : Emit Unit) (h : ∀ W, Wp m W Any) :
    ∃ v, Satisfies v (m ⟨1, [[1]]⟩).2.clauses.reverse ∧
      ∀ c ∈ (m ⟨1, [[1]]⟩).2.clauses.reverse, ∀ x ∈ c,
        1 ≤ x.natAbs ∧ x.natAbs ≤ (m ⟨1, [[1]]⟩).2.last := by
  obtain ⟨V, _, last, good, _⟩ := h ⟨1, fun _ => true⟩ [[1]] (start _ rfl)
  refine ⟨V.value, fun c hc => (good.all c (List.mem_reverse.mp hc)).2, fun c hc x hx => ?_⟩
  have := (good.all c (List.mem_reverse.mp hc)).1 x hx
  exact ⟨Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr this.1), last ▸ this.2⟩

private theorem formula_def : formula = fun M => (draft M).clauses.reverse := rfl

private theorem draft_def : draft = fun M => (emit M ⟨1, [[1]]⟩).2 := rfl

theorem clauses_bounded (M : Matrix55) (G : Oriented 30) (ht : NoTransitive G) (hr : Rooted M G)
    (hl : Labelled G M) (hm : Removed G) :
    ∃ v, Satisfies v (formula M) ∧
      ∀ c ∈ formula M, ∀ x ∈ c, 1 ≤ x.natAbs ∧ x.natAbs ≤ (draft M).last := by
  rw [congrFun formula_def M, congrFun draft_def M]
  exact extract (emit M) fun W => wp_emit ht hr hl hm W

theorem clause_statement : ClauseStatement := fun M G ht hr hl hm => by
  obtain ⟨v, h, _⟩ := clauses_bounded M G ht hr hl hm
  exact ⟨v, h⟩

theorem formula_of_candidate (small : FourInFifteen) (G : Oriented 30) (hc : Candidate G)
    (hd : ∀ v, 8 ≤ degree G v) (v : Fin 30) (hv : degree G v = 10) :
    ∃ (name : Equiv.Perm (Fin 30)) (M : Matrix55), name root = v ∧ Rooted M (rename G name) ∧
      ∃ w, Satisfies w (formula M) := by
  obtain ⟨name, M, h, hr, hl, hm⟩ := root_statement small G hc hd v hv
  exact ⟨name, M, h, hr, clause_statement M _ (rename_noTransitive hc.1) hr hl hm⟩

#print axioms clause_statement
#print axioms formula_of_candidate

end Ramsey112
