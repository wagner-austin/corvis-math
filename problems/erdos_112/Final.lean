import problems.erdos_112.FinalStatement
import problems.erdos_112.Symmetry

namespace Ramsey112

open scoped Classical in
noncomputable def oriented {N : Nat} (G : Digraph (Fin N)) (h : 30 ≤ N) : Oriented 30 where
  arc x y := decide (x ≠ y ∧ G.Adj (Fin.castLE h x) (Fin.castLE h y) ∧
    (G.Adj (Fin.castLE h y) (Fin.castLE h x) → x < y))
  asymmetric x y hxy := by
    obtain ⟨_, h₁, h₂⟩ := of_decide_eq_true hxy
    refine decide_eq_false fun ⟨_, h₃, h₄⟩ => ?_
    exact lt_asymm (h₂ h₃) (h₄ h₁)

open scoped Classical in
theorem oriented_arc {N : Nat} {G : Digraph (Fin N)} {h : 30 ≤ N} {x y : Fin 30}
    (a : (oriented G h).arc x y = true) :
    x ≠ y ∧ G.Adj (Fin.castLE h x) (Fin.castLE h y) :=
  ⟨(of_decide_eq_true a).1, (of_decide_eq_true a).2.1⟩

open scoped Classical in
theorem oriented_apart {N : Nat} {G : Digraph (Fin N)} {h : 30 ≤ N} {x y : Fin 30} (ne : x ≠ y)
    (a : (oriented G h).arc x y = false) (b : (oriented G h).arc y x = false) :
    ¬ G.Adj (Fin.castLE h x) (Fin.castLE h y) := by
  intro adj
  have a := of_decide_eq_false a
  have b := of_decide_eq_false b
  have back : G.Adj (Fin.castLE h y) (Fin.castLE h x) := by
    by_contra no
    exact a ⟨ne, adj, fun k => (no k).elim⟩
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact a ⟨ne, adj, fun _ => lt⟩
  · exact b ⟨ne.symm, back, fun _ => gt⟩

theorem final_statement : FinalStatement := by
  intro small good refuted
  have main : ∀ N, 30 ≤ N → ErdosRadoProperty 6 3 N := by
    intro N h G
    by_contra none
    rw [not_or] at none
    obtain ⟨six, three⟩ := none
    refine symmetry_statement small good refuted (oriented G h) ⟨fun x y z h₁ h₂ => ?_, ?_⟩
    · by_contra h₃
      obtain ⟨n₁, a₁⟩ := oriented_arc h₁
      obtain ⟨n₂, a₂⟩ := oriented_arc h₂
      obtain ⟨n₃, a₃⟩ := oriented_arc (by simpa using h₃)
      have inj := Fin.castLE_injective h
      refine three ⟨[Fin.castLE h x, Fin.castLE h y, Fin.castLE h z], rfl, ?_, ?_⟩
      · simp [inj.eq_iff, n₁, n₂, n₃]
      · simp [a₁, a₂, a₃]
    · intro s hn hs
      by_contra long
      have len : (s.take 6).length = 6 := by
        rw [List.length_take]
        omega
      have hn' : (s.take 6).Nodup := hn.sublist (List.take_sublist 6 s)
      refine six ⟨(s.take 6).toFinset.map (Fin.castLEEmb h), ?_, ?_⟩
      · rw [Finset.card_map, List.toFinset_card_of_nodup hn', len]
      · intro a ha b hb ne
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
        have hx := List.mem_of_mem_take (List.mem_toFinset.mp hx)
        have hy := List.mem_of_mem_take (List.mem_toFinset.mp hy)
        have ne : x ≠ y := fun e => ne (e ▸ rfl)
        rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        rintro ⟨_, adj | adj⟩
        · exact oriented_apart ne (hs x hx y hy ne) (hs y hy x hx ne.symm) adj
        · exact oriented_apart ne.symm (hs y hy x hx ne.symm) (hs x hx y hy ne) adj
  exact ⟨main, Nat.sInf_le (main 30 le_rfl)⟩

#print axioms final_statement

end Ramsey112
