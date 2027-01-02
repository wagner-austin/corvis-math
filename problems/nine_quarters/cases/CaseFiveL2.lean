import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatFiveL2 (include_str "CaseFiveL2.cnf") (include_str "CaseFiveL2.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeFiveL2 (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 : Fin n)
    (d0 : G.degree x0 = 5)
    (n0_1 : x0 ≠ x1)
    (a0_1 : G.Adj x0 x1)
    (n0_2 : x0 ≠ x2)
    (a0_2 : G.Adj x0 x2)
    (n0_3 : x0 ≠ x3)
    (a0_3 : G.Adj x0 x3)
    (n0_4 : x0 ≠ x4)
    (a0_4 : G.Adj x0 x4)
    (n0_5 : x0 ≠ x5)
    (a0_5 : G.Adj x0 x5)
    (d1 : G.degree x1 = 4)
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
    (a2_5 : G.Adj x2 x5)
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (a3_5 : G.Adj x3 x5)
    (d4 : G.degree x4 = 4)
    (n4_5 : x4 ≠ x5)
    (d5 : G.degree x5 = 5)
    (off0 : ¬ G.Adj x1 x3)
    (off1 : ¬ G.Adj x1 x4)
    (off2 : ¬ G.Adj x2 x3)
    (off3 : ¬ G.Adj x2 x4)
    (off4 : ¬ G.Adj x3 x4)
    (off5 : ¬ G.Adj x4 x5)
    (nt0 : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3)
    (nt2 : ∀ t, G.Adj x2 t → G.degree t ≠ 3)
    (nt3 : ∀ t, G.Adj x3 t → G.degree t ≠ 3)
    (nt4 : ∀ t, G.Adj x4 t → G.degree t ≠ 3)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5] [] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_2.symm,n2_3,n2_4,n2_5,n1_3.symm,n2_3.symm,n3_4,n3_5,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4,x5] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x2,x5] [x3,x4] 1 d1 (by simp [n0_2,n0_5,n0_2.symm,n2_5,n0_5.symm,n2_5.symm]) (by simp [n3_4]) (by simp [a0_1.symm,a1_2,a1_5])
  obtain ⟨x6,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x2,x5,x6] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x1,x5] [x3,x4] 1 d2 (by simp [n0_1,n0_5,n0_1.symm,n1_5,n0_5.symm,n1_5.symm]) (by simp [n3_4]) (by simp [a0_2.symm,a1_2.symm,a2_5])
  obtain ⟨x7,l2t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x2 [x0,x1,x5,x7] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x5] [x1,x2,x4] 2 d3 (by simp [n0_5,n0_5.symm]) (by simp [n1_2,n1_4,n2_4]) (by simp [a0_3.symm,a3_5])
  obtain ⟨x8,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x9,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x0,x5,x8,x9] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3,x5] 3 d4 (by simp []) (by simp [n1_2,n1_3,n1_5,n2_3,n2_5,n3_5]) (by simp [a0_4.symm])
  obtain ⟨x10,l4t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x11,l4t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x12,l4t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x4 [x0,x10,x11,x12] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x0,x1,x2,x3] [x4] 1 d5 (by simp [n0_1,n0_2,n0_3,n0_1.symm,n1_2,n1_3,n0_2.symm,n1_2.symm,n2_3,n0_3.symm,n1_3.symm,n2_3.symm]) (by simp []) (by simp [a0_5.symm,a1_5.symm,a2_5.symm,a3_5.symm])
  obtain ⟨x13,l5t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x5 [x0,x1,x2,x3,x13] at r5
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr0_5,gr0_5⟩ := r0.ringPair r5 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_5,gr1_5⟩ := r1.ringPair r5 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_5,gr2_5⟩ := r2.ringPair r5 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_5,gr3_5⟩ := r3.ringPair r5 hn c h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  have bad := unsatFiveL2 (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (G.Adj x0 x0) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (x5 = x6) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (G.Adj x0 x13) (x1 = x13) (x2 = x13) (x3 = x13) (x4 = x13) (x5 = x13) (G.Adj x1 x6) (G.Adj x1 x7) (x0 = x7) (x6 = x7) (G.Adj x2 x7) (G.Adj x5 x13) (G.Adj x5 x7) (x7 = x13) (G.Adj x1 x3) (G.Adj x1 x4) (G.Adj x2 x3) (G.Adj x2 x4) (G.Adj x4 x5) (x0 = x0) (x1 = x1) (G.Adj x1 x1) (G.Adj x1 x13) (x2 = x2) (x3 = x3) (G.Adj x3 x3) (x5 = x5) (G.Adj x5 x5) (x6 = x6) (G.Adj x6 x6) (G.Adj x6 x7) (x7 = x7) (G.Adj x7 x7) (G.Adj x7 x13) (x13 = x13) (G.Adj x13 x13) (Pr1_2 x0) (Pr1_2 x2) (Pr1_2 x5) (Pr1_2 x6) (Pr1_2 x1) (Pr1_2 x7) ((Pr1_2 x0 ∧ G.Adj x0 x0)) ((Pr1_2 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x2,x5,x6])) ((Pr1_2 x2 ∧ G.Adj x0 x2)) ((Pr1_2 x6 ∧ G.Adj x0 x6)) ((Pr1_2 x1 ∧ G.Adj x0 x1)) ((Pr1_2 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x2,x5,x6])) ((Pr1_2 x7 ∧ G.Adj x0 x7)) ((Pr1_2 x7 ∧ G.Adj x0 x7 ∧ x7 ∉ [x0,x2,x5,x6])) ((Pr1_2 x0 ∧ G.Adj x5 x0)) ((Pr1_2 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x0,x2,x5,x6])) ((Pr1_2 x2 ∧ G.Adj x5 x2)) ((Pr1_2 x5 ∧ G.Adj x5 x5)) ((Pr1_2 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x0,x2,x5,x6])) ((Pr1_2 x1 ∧ G.Adj x5 x1)) ((Pr1_2 x1 ∧ G.Adj x5 x1 ∧ x1 ∉ [x0,x2,x5,x6])) ((Pr1_2 x7 ∧ G.Adj x5 x7)) ((Pr1_2 x7 ∧ G.Adj x5 x7 ∧ x7 ∉ [x0,x2,x5,x6])) ((Pr1_2 x0 ∧ G.Adj x6 x0)) ((Pr1_2 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x0,x2,x5,x6])) ((Pr1_2 x2 ∧ G.Adj x6 x2)) ((Pr1_2 x5 ∧ G.Adj x6 x5)) ((Pr1_2 x5 ∧ G.Adj x6 x5 ∧ x5 ∉ [x0,x2,x5,x6])) ((Pr1_2 x6 ∧ G.Adj x6 x6)) ((Pr1_2 x1 ∧ G.Adj x6 x1)) ((Pr1_2 x1 ∧ G.Adj x6 x1 ∧ x1 ∉ [x0,x2,x5,x6])) ((Pr1_2 x7 ∧ G.Adj x6 x7)) ((Pr1_2 x7 ∧ G.Adj x6 x7 ∧ x7 ∉ [x0,x2,x5,x6])) ((Pr1_2 x0 ∧ G.Adj x7 x0)) ((Pr1_2 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x0,x2,x5,x6])) ((Pr1_2 x2 ∧ G.Adj x7 x2)) ((Pr1_2 x5 ∧ G.Adj x7 x5)) ((Pr1_2 x5 ∧ G.Adj x7 x5 ∧ x5 ∉ [x0,x2,x5,x6])) ((Pr1_2 x6 ∧ G.Adj x7 x6)) ((Pr1_2 x1 ∧ G.Adj x7 x1)) ((Pr1_2 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x0,x2,x5,x6])) ((Pr1_2 x7 ∧ G.Adj x7 x7)) ((Pr1_2 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x0,x2,x5,x6])) (Pr2_5 x0) (Pr2_5 x1) (Pr2_5 x5) (Pr2_5 x7) (Pr2_5 x2) (Pr2_5 x3) (Pr2_5 x13) ((Pr2_5 x0 ∧ G.Adj x0 x0)) ((Pr2_5 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x1,x5,x7])) ((Pr2_5 x1 ∧ G.Adj x0 x1)) ((Pr2_5 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x1,x5,x7])) ((Pr2_5 x5 ∧ G.Adj x0 x5)) ((Pr2_5 x7 ∧ G.Adj x0 x7)) ((Pr2_5 x2 ∧ G.Adj x0 x2)) ((Pr2_5 x2 ∧ G.Adj x0 x2 ∧ x2 ∉ [x0,x1,x5,x7])) ((Pr2_5 x13 ∧ G.Adj x0 x13)) ((Pr2_5 x13 ∧ G.Adj x0 x13 ∧ x13 ∉ [x0,x1,x5,x7])) ((Pr2_5 x1 ∧ G.Adj x1 x1)) ((Pr2_5 x1 ∧ G.Adj x1 x1 ∧ x1 ∉ [x0,x1,x5,x7])) ((Pr2_5 x5 ∧ G.Adj x1 x5)) ((Pr2_5 x7 ∧ G.Adj x1 x7)) ((Pr2_5 x2 ∧ G.Adj x1 x2)) ((Pr2_5 x2 ∧ G.Adj x1 x2 ∧ x2 ∉ [x0,x1,x5,x7])) ((Pr2_5 x3 ∧ G.Adj x1 x3)) ((Pr2_5 x3 ∧ G.Adj x1 x3 ∧ x3 ∉ [x0,x1,x5,x7])) ((Pr2_5 x13 ∧ G.Adj x1 x13 ∧ x13 ∉ [x0,x1,x5,x7])) ((Pr2_5 x0 ∧ G.Adj x7 x0)) ((Pr2_5 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x0,x1,x5,x7])) ((Pr2_5 x1 ∧ G.Adj x7 x1)) ((Pr2_5 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x0,x1,x5,x7])) ((Pr2_5 x5 ∧ G.Adj x7 x5)) ((Pr2_5 x7 ∧ G.Adj x7 x7)) ((Pr2_5 x2 ∧ G.Adj x7 x2)) ((Pr2_5 x2 ∧ G.Adj x7 x2 ∧ x2 ∉ [x0,x1,x5,x7])) ((Pr2_5 x13 ∧ G.Adj x7 x13 ∧ x13 ∉ [x0,x1,x5,x7])) ((Pr2_5 x1 ∧ G.Adj x3 x1)) ((Pr2_5 x1 ∧ G.Adj x3 x1 ∧ x1 ∉ [x0,x1,x5,x7])) ((Pr2_5 x5 ∧ G.Adj x3 x5)) ((Pr2_5 x7 ∧ G.Adj x3 x7)) ((Pr2_5 x2 ∧ G.Adj x3 x2)) ((Pr2_5 x2 ∧ G.Adj x3 x2 ∧ x2 ∉ [x0,x1,x5,x7])) ((Pr2_5 x3 ∧ G.Adj x3 x3)) ((Pr2_5 x3 ∧ G.Adj x3 x3 ∧ x3 ∉ [x0,x1,x5,x7])) ((Pr2_5 x13 ∧ G.Adj x3 x13 ∧ x13 ∉ [x0,x1,x5,x7])) ((Pr2_5 x0 ∧ G.Adj x13 x0)) ((Pr2_5 x0 ∧ G.Adj x13 x0 ∧ x0 ∉ [x0,x1,x5,x7])) ((Pr2_5 x1 ∧ G.Adj x13 x1)) ((Pr2_5 x1 ∧ G.Adj x13 x1 ∧ x1 ∉ [x0,x1,x5,x7])) ((Pr2_5 x5 ∧ G.Adj x13 x5)) ((Pr2_5 x7 ∧ G.Adj x13 x7)) ((Pr2_5 x2 ∧ G.Adj x13 x2)) ((Pr2_5 x2 ∧ G.Adj x13 x2 ∧ x2 ∉ [x0,x1,x5,x7])) ((Pr2_5 x13 ∧ G.Adj x13 x13)) ((Pr2_5 x13 ∧ G.Adj x13 x13 ∧ x13 ∉ [x0,x1,x5,x7]))
  refine (?_ : ¬ _) bad
  exact (combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => n0_1 z)
(fun z => n0_2 z))
(combine
(fun z => n0_3 z)
(fun z => n0_4 z)))
(combine
(combine
(fun z => n0_5 z)
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r1.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r1.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => r2.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r2.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r2.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r2.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => r5.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r5.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => r5.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r5.edge 4 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r5.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2) allZ))))))
(fun z => off0 z)))
(combine
(combine
(fun z => off1 z)
(fun z => off2 z))
(combine
(fun z => off3 z)
(combine
(fun z => off5 z)
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => deny gr1_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_2.block x0 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr1_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr1_2.block x5 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr1_2.block x6 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr1_2.block x6 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr1_2.outside x1 z.1 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr1_2.block x7 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr1_2.block x7 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => deny gr2_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => gr2_5.block x0 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr2_5.block x1 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr2_5.outside x5 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => gr2_5.block x7 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr2_5.outside x2 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => gr2_5.block x3 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr2_5.block x13 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))))))))
end NineQuarters
