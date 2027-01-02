import problems.nine_quarters.Support
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatSixPairs (include_str "CaseSixPairs.cnf") (include_str "CaseSixPairs.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeSixPairs (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 : Fin n)
    (d0 : G.degree x0 = 6)
    (n0_1 : x0 ≠ x1)
    (a0_1 : G.Adj x0 x1)
    (n0_2 : x0 ≠ x2)
    (n0_3 : x0 ≠ x3)
    (a0_3 : G.Adj x0 x3)
    (n0_4 : x0 ≠ x4)
    (n0_5 : x0 ≠ x5)
    (d1 : G.degree x1 = 3)
    (n1_2 : x1 ≠ x2)
    (a1_2 : G.Adj x1 x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (a1_5 : G.Adj x1 x5)
    (d2 : G.degree x2 = 4)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (d3 : G.degree x3 = 3)
    (n3_4 : x3 ≠ x4)
    (a3_4 : G.Adj x3 x4)
    (n3_5 : x3 ≠ x5)
    (a3_5 : G.Adj x3 x5)
    (d4 : G.degree x4 = 4)
    (n4_5 : x4 ≠ x5)
    : False := by
  have a0_2 := degree_three_triangle (by omega) h.one d1 a0_1.symm a1_2 n0_2
  have a0_5 := degree_three_triangle (by omega) h.one d1 a0_1.symm a1_5 n0_5
  have a2_5 := degree_three_triangle (by omega) h.one d1 a1_2 a1_5 n2_5
  have a0_4 := degree_three_triangle (by omega) h.one d3 a0_3.symm a3_4 n0_4
  have a4_5 := degree_three_triangle (by omega) h.one d3 a3_4 a3_5 n4_5
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x3,x2,x5,x4] [] 1 d0 (by simp [n1_3,n1_2,n1_5,n1_4,n1_3.symm,n2_3.symm,n3_5,n3_4,n1_2.symm,n2_3,n2_5,n2_4,n1_5.symm,n3_5.symm,n2_5.symm,n4_5.symm,n1_4.symm,n3_4.symm,n2_4.symm,n4_5]) (by simp []) (by simp [a0_1,a0_3,a0_2,a0_5,a0_4])
  obtain ⟨x6,l0t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x0 [x1,x3,x2,x5,x4,x6] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x2,x5] [x3,x4] 0 d1 (by simp [n0_2,n0_5,n0_2.symm,n2_5,n0_5.symm,n2_5.symm]) (by simp [n3_4]) (by simp [a0_1.symm,a1_2,a1_5])
  obtain rfl := len0 len0x
  change Row G x1 [x0,x2,x5] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x1,x0,x5] [x3,x4] 1 d2 (by simp [n0_1.symm,n1_5,n0_1,n0_5,n1_5.symm,n0_5.symm]) (by simp [n3_4]) (by simp [a1_2.symm,a0_2.symm,a2_5])
  obtain ⟨x7,l2t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x2 [x1,x0,x5,x7] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x4,x5] [x1,x2] 0 d3 (by simp [n0_4,n0_5,n0_4.symm,n4_5,n0_5.symm,n4_5.symm]) (by simp [n1_2]) (by simp [a0_3.symm,a3_4,a3_5])
  obtain rfl := len0 len0x
  change Row G x3 [x0,x4,x5] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x3,x0,x5] [x1,x2] 1 d4 (by simp [n0_3.symm,n3_5,n0_3,n0_5,n3_5.symm,n0_5.symm]) (by simp [n1_2]) (by simp [a3_4.symm,a0_4.symm,a4_5])
  obtain ⟨x8,l4t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x4 [x3,x0,x5,x8] at r4
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ringSeven hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ringSeven hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ringSeven hn h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ringSeven hn h (by omega)
  obtain ⟨Pr3_4,gr3_4⟩ := r3.ringPair r4 hn c h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ringSeven hn h (by omega)
  have bad := unsatSixPairs (x0 = x2) (x0 = x4) (x1 = x4) (x2 = x3) (x2 = x5) (x2 = x4) (x4 = x5) (G.Adj x0 x7) (x1 = x7) (x3 = x7) (x2 = x7) (x5 = x7) (x4 = x7) (x6 = x7) (G.Adj x0 x8) (x1 = x8) (x3 = x8) (x2 = x8) (x5 = x8) (x4 = x8) (x6 = x8) (G.Adj x1 x4) (G.Adj x2 x7) (G.Adj x2 x4) (G.Adj x2 x3) (G.Adj x4 x8) (x0 = x0) (G.Adj x0 x0) (x1 = x1) (x2 = x2) (x3 = x3) (x4 = x4) (x5 = x5) (G.Adj x5 x5) (x6 = x6) (x7 = x7) (G.Adj x7 x7) (x8 = x8) (G.Adj x8 x8) (Pr1_2 x0) (Pr1_2 x2) (Pr1_2 x5) (Pr1_2 x1) (Pr1_2 x7) ((Pr1_2 x0 ∧ G.Adj x0 x0)) ((Pr1_2 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x2,x5])) ((Pr1_2 x2 ∧ G.Adj x0 x2)) ((Pr1_2 x1 ∧ G.Adj x0 x1)) ((Pr1_2 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x2,x5])) ((Pr1_2 x7 ∧ G.Adj x0 x7)) ((Pr1_2 x7 ∧ G.Adj x0 x7 ∧ x7 ∉ [x0,x2,x5])) ((Pr1_2 x2 ∧ G.Adj x5 x2)) ((Pr1_2 x5 ∧ G.Adj x5 x5)) ((Pr1_2 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x0,x2,x5])) ((Pr1_2 x1 ∧ G.Adj x5 x1)) ((Pr1_2 x1 ∧ G.Adj x5 x1 ∧ x1 ∉ [x0,x2,x5])) ((Pr1_2 x7 ∧ G.Adj x5 x7)) ((Pr1_2 x7 ∧ G.Adj x5 x7 ∧ x7 ∉ [x0,x2,x5])) ((Pr1_2 x0 ∧ G.Adj x7 x0)) ((Pr1_2 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x0,x2,x5])) ((Pr1_2 x2 ∧ G.Adj x7 x2)) ((Pr1_2 x1 ∧ G.Adj x7 x1)) ((Pr1_2 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x0,x2,x5])) ((Pr1_2 x7 ∧ G.Adj x7 x7)) ((Pr1_2 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x0,x2,x5])) (Pr3_4 x0) (Pr3_4 x4) (Pr3_4 x5) (Pr3_4 x3) (Pr3_4 x8) ((Pr3_4 x0 ∧ G.Adj x0 x0)) ((Pr3_4 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x4,x5])) ((Pr3_4 x4 ∧ G.Adj x0 x4)) ((Pr3_4 x3 ∧ G.Adj x0 x3)) ((Pr3_4 x3 ∧ G.Adj x0 x3 ∧ x3 ∉ [x0,x4,x5])) ((Pr3_4 x8 ∧ G.Adj x0 x8)) ((Pr3_4 x8 ∧ G.Adj x0 x8 ∧ x8 ∉ [x0,x4,x5])) ((Pr3_4 x4 ∧ G.Adj x5 x4)) ((Pr3_4 x5 ∧ G.Adj x5 x5)) ((Pr3_4 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x0,x4,x5])) ((Pr3_4 x3 ∧ G.Adj x5 x3)) ((Pr3_4 x3 ∧ G.Adj x5 x3 ∧ x3 ∉ [x0,x4,x5])) ((Pr3_4 x8 ∧ G.Adj x5 x8)) ((Pr3_4 x8 ∧ G.Adj x5 x8 ∧ x8 ∉ [x0,x4,x5])) ((Pr3_4 x0 ∧ G.Adj x8 x0)) ((Pr3_4 x0 ∧ G.Adj x8 x0 ∧ x0 ∉ [x0,x4,x5])) ((Pr3_4 x4 ∧ G.Adj x8 x4)) ((Pr3_4 x3 ∧ G.Adj x8 x3)) ((Pr3_4 x3 ∧ G.Adj x8 x3 ∧ x3 ∉ [x0,x4,x5])) ((Pr3_4 x8 ∧ G.Adj x8 x8)) ((Pr3_4 x8 ∧ G.Adj x8 x8 ∧ x8 ∉ [x0,x4,x5])) ((x1 ∉ [x0,x1,x2,x3,x4] ∧ x1 ≠ x5 ∧ x1 ≠ x6)) ((x3 ∉ [x0,x1,x2,x3,x4] ∧ x3 ≠ x5 ∧ x3 ≠ x6)) ((x2 ∉ [x0,x1,x2,x3,x4] ∧ x2 ≠ x5 ∧ x2 ≠ x6)) ((x5 ∉ [x0,x1,x2,x3,x4] ∧ x5 ≠ x5 ∧ x5 ≠ x6)) ((x4 ∉ [x0,x1,x2,x3,x4] ∧ x4 ≠ x5 ∧ x4 ≠ x6)) ((x6 ∉ [x0,x1,x2,x3,x4] ∧ x6 ≠ x5 ∧ x6 ≠ x6)) ((x0 ∉ [x0,x1,x2,x3,x4] ∧ x0 ≠ x5 ∧ x0 ≠ x6)) ((x7 ∉ [x0,x1,x2,x3,x4] ∧ x7 ≠ x5 ∧ x7 ≠ x6)) ((x8 ∉ [x0,x1,x2,x3,x4] ∧ x8 ≠ x5 ∧ x8 ≠ x6))
  refine (?_ : ¬ _) bad
  exact (combine
(combine
(combine
(combine
(combine
(combine
(fun z => n0_2 z)
(combine
(fun z => n0_4 z)
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm)
(combine
(fun z => r0.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm)
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))))
(combine
(combine
(fun z => noMem ((r1.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2) allZ))))
(fun z => r2.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r2.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r2.edge 3 (of_decide_eq_true rfl)))))))
(combine
(combine
(combine
(fun z => noMem ((r2.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r3.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => r4.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r4.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r4.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r4.adj x2).mp (z.1).symm) (allC (z.2.1) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => deny gr1_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.1) (allC (z.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr1_2.block x0 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(fun z => gr1_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => gr1_2.block x5 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(combine
(fun z => gr1_2.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_2.block x7 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => deny gr3_4.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr3_4.block x0 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr3_4.outside x4 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr3_4.block x5 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(fun z => gr3_4.outside x3 z.1 (List.mem_cons.mpr (.inl z.2))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => gr3_4.block x8 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(combine
(fun z => deny ((r0.add (r1.add (r2.add (r3.add r4.span)))).exit c (by simp) (by change 5 + 2 < n; omega) x5 x6) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.1.2.1 z.2))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (z.2).symm))))))))
end NineQuarters
