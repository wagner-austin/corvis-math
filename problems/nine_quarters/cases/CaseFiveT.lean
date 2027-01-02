import problems.nine_quarters.Support
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatFiveT (include_str "CaseFiveT.cnf") (include_str "CaseFiveT.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeFiveT (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 : Fin n)
    (d0 : G.degree x0 = 5)
    (n0_1 : x0 ≠ x1)
    (a0_1 : G.Adj x0 x1)
    (n0_2 : x0 ≠ x2)
    (a0_2 : G.Adj x0 x2)
    (n0_3 : x0 ≠ x3)
    (d1 : G.degree x1 = 3)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (a1_3 : G.Adj x1 x3)
    (d2 : G.degree x2 = 3)
    (n2_3 : x2 ≠ x3)
    (d3 : G.degree x3 = 4)
    : False := by
  have a0_3 := degree_three_triangle (by omega) h.one d1 a0_1.symm a1_3 n0_3
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3] [] 2 d0 (by simp [n1_2,n1_3,n1_2.symm,n2_3,n1_3.symm,n2_3.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3])
  obtain ⟨x4,l0t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x5,l0t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x0 [x1,x2,x3,x4,x5] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x3] [x2] 1 d1 (by simp [n0_3,n0_3.symm]) (by simp []) (by simp [a0_1.symm,a1_3])
  obtain ⟨x6,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x3,x6] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0] [x1,x3] 2 d2 (by simp []) (by simp [n1_3]) (by simp [a0_2.symm])
  obtain ⟨x7,l2t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x8,l2t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x2 [x0,x7,x8] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x1,x0] [x2] 2 d3 (by simp [n0_1.symm,n0_1]) (by simp []) (by simp [a1_3.symm,a0_3.symm])
  obtain ⟨x9,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x10,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x1,x0,x9,x10] at r3
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ringSeven hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ringSeven hn h (by omega)
  obtain ⟨Pr1_3,gr1_3⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ringSeven hn h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ringSeven hn h (by omega)
  have bad := unsatFiveT (x0 = x2) (x2 = x3) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (x5 = x6) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (x5 = x8) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (x5 = x9) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (x5 = x10) (x0 = x6) (G.Adj x1 x6) (G.Adj x1 x2) (G.Adj x2 x7) (G.Adj x2 x8) (G.Adj x3 x9) (G.Adj x3 x10) (G.Adj x3 x6) (x6 = x9) (x6 = x10) (x0 = x0) (G.Adj x0 x0) (x1 = x1) (x2 = x2) (x3 = x3) (G.Adj x3 x3) (x4 = x4) (x5 = x5) (x6 = x6) (G.Adj x6 x6) (G.Adj x6 x9) (G.Adj x6 x10) (x7 = x7) (G.Adj x7 x7) (x8 = x8) (G.Adj x8 x8) (x9 = x9) (G.Adj x9 x9) (x10 = x10) (G.Adj x10 x10) (Pr1_1 x0) (Pr1_1 x3) (Pr1_1 x6) ((Pr1_1 x0 ∧ G.Adj x0 x0)) ((Pr1_1 x3 ∧ G.Adj x0 x3)) ((Pr1_1 x6 ∧ G.Adj x0 x6)) ((Pr1_1 x3 ∧ G.Adj x3 x3)) ((Pr1_1 x6 ∧ G.Adj x3 x6)) ((Pr1_1 x0 ∧ G.Adj x6 x0)) ((Pr1_1 x3 ∧ G.Adj x6 x3)) ((Pr1_1 x6 ∧ G.Adj x6 x6)) (Pr1_3 x0) (Pr1_3 x3) (Pr1_3 x6) (Pr1_3 x1) (Pr1_3 x9) (Pr1_3 x10) ((Pr1_3 x0 ∧ G.Adj x0 x0)) ((Pr1_3 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x3,x6])) ((Pr1_3 x3 ∧ G.Adj x0 x3)) ((Pr1_3 x1 ∧ G.Adj x0 x1)) ((Pr1_3 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x3,x6])) ((Pr1_3 x9 ∧ G.Adj x0 x9)) ((Pr1_3 x9 ∧ G.Adj x0 x9 ∧ x9 ∉ [x0,x3,x6])) ((Pr1_3 x10 ∧ G.Adj x0 x10)) ((Pr1_3 x10 ∧ G.Adj x0 x10 ∧ x10 ∉ [x0,x3,x6])) ((Pr1_3 x0 ∧ G.Adj x6 x0)) ((Pr1_3 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x0,x3,x6])) ((Pr1_3 x3 ∧ G.Adj x6 x3)) ((Pr1_3 x6 ∧ G.Adj x6 x6)) ((Pr1_3 x1 ∧ G.Adj x6 x1)) ((Pr1_3 x1 ∧ G.Adj x6 x1 ∧ x1 ∉ [x0,x3,x6])) ((Pr1_3 x9 ∧ G.Adj x6 x9)) ((Pr1_3 x9 ∧ G.Adj x6 x9 ∧ x9 ∉ [x0,x3,x6])) ((Pr1_3 x10 ∧ G.Adj x6 x10)) ((Pr1_3 x10 ∧ G.Adj x6 x10 ∧ x10 ∉ [x0,x3,x6])) ((Pr1_3 x0 ∧ G.Adj x9 x0)) ((Pr1_3 x0 ∧ G.Adj x9 x0 ∧ x0 ∉ [x0,x3,x6])) ((Pr1_3 x3 ∧ G.Adj x9 x3)) ((Pr1_3 x6 ∧ G.Adj x9 x6)) ((Pr1_3 x1 ∧ G.Adj x9 x1)) ((Pr1_3 x1 ∧ G.Adj x9 x1 ∧ x1 ∉ [x0,x3,x6])) ((Pr1_3 x9 ∧ G.Adj x9 x9)) ((Pr1_3 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x0,x3,x6])) ((Pr1_3 x10 ∧ G.Adj x9 x10)) ((Pr1_3 x10 ∧ G.Adj x9 x10 ∧ x10 ∉ [x0,x3,x6])) ((Pr1_3 x0 ∧ G.Adj x10 x0)) ((Pr1_3 x0 ∧ G.Adj x10 x0 ∧ x0 ∉ [x0,x3,x6])) ((Pr1_3 x3 ∧ G.Adj x10 x3)) ((Pr1_3 x6 ∧ G.Adj x10 x6)) ((Pr1_3 x1 ∧ G.Adj x10 x1)) ((Pr1_3 x1 ∧ G.Adj x10 x1 ∧ x1 ∉ [x0,x3,x6])) ((Pr1_3 x9 ∧ G.Adj x10 x9 ∧ x9 ∉ [x0,x3,x6])) ((Pr1_3 x10 ∧ G.Adj x10 x10)) ((Pr1_3 x10 ∧ G.Adj x10 x10 ∧ x10 ∉ [x0,x3,x6])) (Pr2_2 x0) (Pr2_2 x7) (Pr2_2 x8) ((Pr2_2 x0 ∧ G.Adj x0 x0)) ((Pr2_2 x7 ∧ G.Adj x0 x7)) ((Pr2_2 x8 ∧ G.Adj x0 x8)) ((Pr2_2 x0 ∧ G.Adj x7 x0)) ((Pr2_2 x7 ∧ G.Adj x7 x7)) ((Pr2_2 x0 ∧ G.Adj x8 x0)) ((Pr2_2 x8 ∧ G.Adj x8 x8)) ((x1 ∉ [x0,x1,x2,x3] ∧ x1 ≠ x4 ∧ x1 ≠ x5)) ((x2 ∉ [x0,x1,x2,x3] ∧ x2 ≠ x4 ∧ x2 ≠ x5)) ((x3 ∉ [x0,x1,x2,x3] ∧ x3 ≠ x4 ∧ x3 ≠ x5)) ((x4 ∉ [x0,x1,x2,x3] ∧ x4 ≠ x4 ∧ x4 ≠ x5)) ((x5 ∉ [x0,x1,x2,x3] ∧ x5 ≠ x4 ∧ x5 ≠ x5)) ((x0 ∉ [x0,x1,x2,x3] ∧ x0 ≠ x4 ∧ x0 ≠ x5)) ((x6 ∉ [x0,x1,x2,x3] ∧ x6 ≠ x4 ∧ x6 ≠ x5)) ((x7 ∉ [x0,x1,x2,x3] ∧ x7 ≠ x4 ∧ x7 ≠ x5)) ((x8 ∉ [x0,x1,x2,x3] ∧ x8 ≠ x4 ∧ x8 ≠ x5)) ((x9 ∉ [x0,x1,x2,x3] ∧ x9 ≠ x4 ∧ x9 ≠ x5)) ((x10 ∉ [x0,x1,x2,x3] ∧ x10 ≠ x4 ∧ x10 ≠ x5))
  refine (?_ : ¬ _) bad
  exact (combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => n0_2 z)
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))
(combine
(combine
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => r1.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => z (r1.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r1.adj x2).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => z (r2.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => z (r2.edge 2 (of_decide_eq_true rfl)))
(fun z => r3.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r3.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r3.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => z (r3.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r3.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => z rfl))))))
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))
(combine
(combine
(fun z => z rfl)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => noMem (o2 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o2 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))))
(combine
(combine
(combine
(fun z => noMem (o3 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => deny gr1_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ)))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr1_1.blockOne x0 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr1_1.blockOne x0 z.1 x3 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr1_1.blockOne x3 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => gr1_1.blockOne x6 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr1_1.blockOne x6 z.1 x3 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => deny gr1_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr1_3.block x0 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_3.outside x3 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => gr1_3.block x6 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(fun z => gr1_3.block x6 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => gr1_3.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_3.block x9 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr1_3.block x9 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr1_3.block x9 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr1_3.block x10 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr1_3.block x10 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => deny gr2_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ)))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr2_2.blockOne x0 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => gr2_2.blockOne x0 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr2_2.blockOne x7 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr2_2.blockOne x8 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => deny ((r0.add (r1.add (r2.add r3.span))).exit c (by simp) (by change 4 + 2 < n; omega) x4 x5) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2) allZ))))))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(fun z => z.1.2.1 z.2)
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.1 (z.2).symm))
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(combine
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.2.2 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.2.2 (z.2).symm))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.1 (z.2).symm))
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.2.2 (z.2).symm)))))))))
end NineQuarters
