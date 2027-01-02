import problems.erdos_112.SymmetryStatement

namespace Ramsey112

variable {M : Matrix55}

section Subset

def Grows {β : Type} (m : Emit β) : Prop := ∀ s, ∃ l, (m s).2.clauses = l ++ s.clauses

theorem Grows.pure {β : Type} (b : β) : Grows (pure b) := fun _ => ⟨[], rfl⟩

theorem Grows.bind {β γ : Type} {m : Emit β} {f : β → Emit γ} (h : Grows m)
    (k : ∀ b, Grows (f b)) : Grows (m >>= f) := fun s => by
  obtain ⟨l, hl⟩ := h s
  obtain ⟨r, hr⟩ := k (m s).1 (m s).2
  exact ⟨r ++ l, by rw [show (m >>= f) s = f (m s).1 (m s).2 from rfl, hr, hl, List.append_assoc]⟩

theorem grows_clause (row : List Int) : Grows (clause row) := fun s => by
  unfold clause
  split_ifs
  · exact ⟨[], rfl⟩
  · exact ⟨[_], rfl⟩

theorem grows_both (x y : Int) : Grows (both x y) := by
  unfold both
  split_ifs
  · exact Grows.pure _
  · exact Grows.pure _
  · exact Grows.pure _
  · exact Grows.bind (fun s => ⟨[], rfl⟩) fun p => (grows_clause _).bind fun _ =>
      (grows_clause _).bind fun _ => (grows_clause _).bind fun _ => Grows.pure _

theorem grows_each {α : Type} {f : α → Emit Unit} (h : ∀ a, Grows (f a)) :
    ∀ l : List α, Grows (each l f)
  | [] => Grows.pure _
  | a :: r => (h a).bind fun _ => grows_each h r

theorem grows_gather {α β : Type} {f : α → Emit β} (h : ∀ a, Grows (f a)) :
    ∀ l : List α, Grows (gather l f)
  | [] => Grows.pure _
  | a :: r => (h a).bind fun _ => (grows_gather h r).bind fun _ => Grows.pure _

theorem grows_along {α β : Type} {f : β → α → Emit β} (h : ∀ b a, Grows (f b a)) :
    ∀ (l : List α) (b : β), Grows (along l b f)
  | [], _ => Grows.pure _
  | a :: r, b => (h b a).bind fun c => grows_along h r c

theorem grows_foremost (M : Matrix55) (N : Names) (parts : List (List (List Int))) :
    Grows (foremost M N parts) := by
  unfold foremost
  split_ifs
  · exact Grows.pure _
  · refine (grows_gather (fun t => ?_) _).bind fun row => grows_each (fun s => ?_) _
    · cases t with
      | present => exact Grows.pure _
      | touch => exact grows_both _ _
      | leaving => exact grows_both _ _
      | joined => exact (grows_both _ _).bind fun _ => grows_both _ _
    · refine (grows_along (fun pre p => ?_) _ _).bind fun _ => Grows.pure _
      obtain ⟨x, y⟩ := p
      dsimp only
      split_ifs
      · exact Grows.pure _
      · exact (grows_clause _).bind fun _ =>
          ((grows_both _ _).bind fun _ => Grows.pure _).bind fun _ => grows_both _ _

section Locked

attribute [local irreducible] gather between tally role outers triangles

theorem side_parts (N : Names) (s : Side) :
    side M N s = sideParts M N s >>= fun S => pure S.1 := by
  unfold side sideParts
  simp only [bind_assoc, pure_bind]

end Locked

section Prefix

attribute [local irreducible] arcs names triples degrees side sideParts ordering sixes

private theorem emit_eq_aux
    {α β γ δ ε : Type}
    (a : Emit α) (f1 : α → Emit Unit) (f2 : α → Emit Unit)
    (sA : α → Emit β) (sAP : α → Emit (β × γ))
    (hA : ∀ t, sA t = sAP t >>= fun S => pure S.1)
    (sB : α → Emit δ) (ord : α → β → Emit Unit)
    (sx : α → Emit Unit) (res : α → γ → ε) :
    (do let t ← a; f1 t; f2 t; let T ← sA t; let _ ← sB t; ord t T; sx t) =
    (do let t ← a; f1 t; f2 t; let S ← sAP t; let _ ← sB t; ord t S.1; sx t; pure (res t S.2)) >>=
      fun _ => pure () := by
  funext st
  dsimp only [Bind.bind, StateT.bind, Pure.pure, StateT.pure, Id.run]
  cases h1 : a st with
  | mk t st1 =>
    dsimp only
    cases h2 : f1 t st1 with
    | mk u1 st2 =>
      dsimp only
      cases h3 : f2 t st2 with
      | mk u2 st3 =>
        dsimp only
        have hAt : sA t st3 = match sAP t st3 with | (S, st4) => (S.1, st4) := congrFun (hA t) st3
        rw [hAt]
        cases h4 : sAP t st3 with
        | mk S st4 =>
          dsimp only
          cases h5 : sB t st4 with
          | mk u3 st5 =>
            dsimp only
            cases h6 : ord t S.1 st5 with
            | mk u4 st6 =>
              dsimp only
              cases h7 : sx t st6 with
              | mk u5 st7 =>
                cases u5
                rfl

theorem emit_parts : emit M = emitParts M >>= fun _ => pure () :=
  emit_eq_aux arcs
    (fun t => triples (names M t.toArray))
    (fun t => degrees (names M t.toArray))
    (fun t => side M (names M t.toArray) .A)
    (fun t => sideParts M (names M t.toArray) .A)
    (fun t => side_parts (names M t.toArray) .A)
    (fun t => side M (names M t.toArray) .B)
    (fun t T => ordering M (names M t.toArray) T)
    (fun t => sixes M (names M t.toArray))
    (fun t g => (names M t.toArray, g))

end Prefix

section Whole

attribute [local irreducible] emit emitParts foremost

private theorem bind_state_eq {α β : Type} (m : Emit α) (f : α → Emit β) (s : Draft) :
    ((m >>= f) s).2 = (f (m s).1 (m s).2).2 := by
  change (match m s with | (a, s') => f a s').2 = _
  cases m s
  rfl

private theorem pure_state_eq {α : Type} (a : α) (s : Draft) :
    ((pure a : Emit α) s).2 = s := rfl

private theorem emitKept_eq : emitKept M = (emitParts M >>= fun r => foremost M r.1 r.2) := rfl

theorem emit_state (s : Draft) : (emit M s).2 = (emitParts M s).2 := by
  rw [emit_parts, bind_state_eq, pure_state_eq]

theorem kept_state (s : Draft) :
    (emitKept M s).2 = (foremost M (emitParts M s).1.1 (emitParts M s).1.2 (emitParts M s).2).2 := by
  rw [emitKept_eq, bind_state_eq]

private theorem subset_from (M : Matrix55) (s : Draft) (c : List Int)
    (hc : c ∈ (emit M s).2.clauses.reverse) : c ∈ (emitKept M s).2.clauses.reverse := by
  rw [List.mem_reverse, emit_state] at hc
  rw [List.mem_reverse, kept_state]
  generalize emitParts M s = p at hc ⊢
  obtain ⟨l, hl⟩ := grows_foremost M p.1.1 p.1.2 p.2
  rw [hl]
  exact List.mem_append_right _ hc

private theorem formula_def : formula = fun M => (draft M).clauses.reverse := rfl

private theorem draft_def : draft = fun M => (emit M ⟨1, [[1]]⟩).2 := rfl

private theorem formulaKept_def : formulaKept = fun M => (draftKept M).clauses.reverse := rfl

private theorem draftKept_def : draftKept = fun M => (emitKept M ⟨1, [[1]]⟩).2 := rfl

theorem subset_statement : SubsetStatement := by
  intro M c hc
  rw [congrFun formula_def M, congrFun draft_def M] at hc
  rw [congrFun formulaKept_def M, congrFun draftKept_def M]
  exact subset_from M ⟨1, [[1]]⟩ c hc

end Whole

end Subset

#print axioms subset_statement

end Ramsey112
