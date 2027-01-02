import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatSevSixSev (include_str "CaseSevSixSev.cnf") (include_str "CaseSevSixSev.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeSevSixSev (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n)
    (d0 : G.degree x0 = 7)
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
    (n0_6 : x0 ≠ x6)
    (a0_6 : G.Adj x0 x6)
    (n0_7 : x0 ≠ x7)
    (a0_7 : G.Adj x0 x7)
    (d1 : G.degree x1 = 4)
    (n1_2 : x1 ≠ x2)
    (a1_2 : G.Adj x1 x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (a1_5 : G.Adj x1 x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (d2 : G.degree x2 = 6)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (a2_5 : G.Adj x2 x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (a3_4 : G.Adj x3 x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (a3_6 : G.Adj x3 x6)
    (n3_7 : x3 ≠ x7)
    (d4 : G.degree x4 = 7)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (a4_6 : G.Adj x4 x6)
    (n4_7 : x4 ≠ x7)
    (d5 : G.degree x5 = 3)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (d6 : G.degree x6 = 3)
    (n6_7 : x6 ≠ x7)
    (d7 : G.degree x7 = 4)
    (off0 : ¬ G.Adj x7 x4)
    (nt7 : ∀ t, G.Adj x7 t → G.degree t ≠ 3)
    (bad0 : ¬ (¬ G.Adj x7 x2 ∧ ¬ G.Adj x7 x3))
    (bad1 : ¬ (¬ G.Adj x7 x1 ∧ ¬ G.Adj x7 x3))
    (bad2 : ¬ (¬ G.Adj x7 x1 ∧ ¬ G.Adj x7 x2))
    (bad3 : ¬ (¬ G.Adj x7 x1 ∧ ¬ G.Adj x7 x2 ∧ ¬ G.Adj x7 x3))
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5,x6,x7] [] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_2.symm,n2_3,n2_4,n2_5,n2_6,n2_7,n1_3.symm,n2_3.symm,n3_4,n3_5,n3_6,n3_7,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n4_6,n4_7,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm,n5_6,n5_7,n1_6.symm,n2_6.symm,n3_6.symm,n4_6.symm,n5_6.symm,n6_7,n1_7.symm,n2_7.symm,n3_7.symm,n4_7.symm,n5_7.symm,n6_7.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4,x5,x6,x7] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x5,x2] [x3,x4,x6,x7] 1 d1 (by simp [n0_5,n0_2,n0_5.symm,n2_5.symm,n0_2.symm,n2_5]) (by simp [n3_4,n3_6,n3_7,n4_6,n4_7,n6_7]) (by simp [a0_1.symm,a1_5,a1_2])
  obtain ⟨x8,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x5,x2,x8] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x5,x1] [x3,x4,x6,x7] 3 d2 (by simp [n0_5,n0_1,n0_5.symm,n1_5.symm,n0_1.symm,n1_5]) (by simp [n3_4,n3_6,n3_7,n4_6,n4_7,n6_7]) (by simp [a0_2.symm,a2_5,a1_2.symm])
  obtain ⟨x9,l2t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x10,l2t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x11,l2t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x2 [x0,x5,x1,x9,x10,x11] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x6,x4] [x1,x2,x5,x7] 1 d3 (by simp [n0_6,n0_4,n0_6.symm,n4_6.symm,n0_4.symm,n4_6]) (by simp [n1_2,n1_5,n1_7,n2_5,n2_7,n5_7]) (by simp [a0_3.symm,a3_6,a3_4])
  obtain ⟨x12,l3t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x3 [x0,x6,x4,x12] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0,x6,x3] [x1,x2,x5,x7] 4 d4 (by simp [n0_6,n0_3,n0_6.symm,n3_6.symm,n0_3.symm,n3_6]) (by simp [n1_2,n1_5,n1_7,n2_5,n2_7,n5_7]) (by simp [a0_4.symm,a4_6,a3_4.symm])
  obtain ⟨x13,l4t0,rfl,len1x⟩ := lenS (k := 3) len0x
  obtain ⟨x14,l4t1,rfl,len2x⟩ := lenS (k := 2) len1x
  obtain ⟨x15,l4t2,rfl,len3x⟩ := lenS (k := 1) len2x
  obtain ⟨x16,l4t3,rfl,len4x⟩ := lenS (k := 0) len3x
  obtain rfl := len0 len4x
  change Row G x4 [x0,x6,x3,x13,x14,x15,x16] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x0,x1,x2] [x3,x4,x6,x7] 0 d5 (by simp [n0_1,n0_2,n0_1.symm,n1_2,n0_2.symm,n1_2.symm]) (by simp [n3_4,n3_6,n3_7,n4_6,n4_7,n6_7]) (by simp [a0_5.symm,a1_5.symm,a2_5.symm])
  obtain rfl := len0 len0x
  change Row G x5 [x0,x1,x2] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x0,x3,x4] [x1,x2,x5,x7] 0 d6 (by simp [n0_3,n0_4,n0_3.symm,n3_4,n0_4.symm,n3_4.symm]) (by simp [n1_2,n1_5,n1_7,n2_5,n2_7,n5_7]) (by simp [a0_6.symm,a3_6.symm,a4_6.symm])
  obtain rfl := len0 len0x
  change Row G x6 [x0,x3,x4] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x0] [x1,x2,x3,x4,x5,x6] 3 d7 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_7.symm])
  obtain ⟨x17,l7t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x18,l7t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x19,l7t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x7 [x0,x17,x18,x19] at r7
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_5,gr0_5⟩ := r0.ringPair r5 hn c h (by omega)
  obtain ⟨Pr0_6,gr0_6⟩ := r0.ringPair r6 hn c h (by omega)
  obtain ⟨Pr0_7,gr0_7⟩ := r0.ringPair r7 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_5,gr1_5⟩ := r1.ringPair r5 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_5,gr2_5⟩ := r2.ringPair r5 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_4,gr3_4⟩ := r3.ringPair r4 hn c h (by omega)
  obtain ⟨Pr3_6,gr3_6⟩ := r3.ringPair r6 hn c h (by omega)
  obtain ⟨Pr4_6,gr4_6⟩ := r4.ringPair r6 hn c h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr1_7,gr1_7⟩ := r1.ringPair r7 hn c h (by omega)
  obtain ⟨Pr2_3,gr2_3⟩ := r2.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_7,gr2_7⟩ := r2.ringPair r7 hn c h (by omega)
  have bad := unsatSevSixSev (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x7) (x1 = x2) (x1 = x3) (x1 = x4) (x1 = x6) (x1 = x7) (x2 = x3) (x2 = x7) (x3 = x4) (x3 = x5) (x3 = x7) (x4 = x5) (x4 = x7) (x5 = x7) (x6 = x7) (G.Adj x0 x0) (G.Adj x0 x12) (x1 = x12) (x2 = x12) (x3 = x12) (x4 = x12) (x5 = x12) (x6 = x12) (x7 = x12) (G.Adj x1 x8) (G.Adj x1 x3) (x3 = x8) (G.Adj x1 x7) (x7 = x8) (G.Adj x2 x3) (x3 = x9) (x3 = x10) (x3 = x11) (G.Adj x2 x4) (x4 = x9) (x4 = x10) (x4 = x11) (G.Adj x2 x7) (x7 = x9) (x7 = x10) (x7 = x11) (G.Adj x3 x12) (G.Adj x3 x7) (G.Adj x3 x5) (x1 = x17) (x1 = x18) (x1 = x19) (x2 = x17) (x2 = x18) (x2 = x19) (G.Adj x4 x7) (x0 = x0) (x1 = x1) (x2 = x2) (x3 = x3) (x4 = x4) (G.Adj x4 x4) (G.Adj x4 x12) (x5 = x5) (x6 = x6) (x7 = x7) (x12 = x12) (G.Adj x12 x12) (x19 = x19) (Pr3_6 x0) (Pr3_6 x6) (Pr3_6 x4) (Pr3_6 x12) (Pr3_6 x3) ((Pr3_6 x0 ∧ G.Adj x0 x0)) ((Pr3_6 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x6,x4,x12])) ((Pr3_6 x6 ∧ G.Adj x0 x6)) ((Pr3_6 x4 ∧ G.Adj x0 x4)) ((Pr3_6 x4 ∧ G.Adj x0 x4 ∧ x4 ∉ [x0,x6,x4,x12])) ((Pr3_6 x12 ∧ G.Adj x0 x12)) ((Pr3_6 x3 ∧ G.Adj x0 x3)) ((Pr3_6 x3 ∧ G.Adj x0 x3 ∧ x3 ∉ [x0,x6,x4,x12])) ((Pr3_6 x6 ∧ G.Adj x4 x6)) ((Pr3_6 x4 ∧ G.Adj x4 x4)) ((Pr3_6 x4 ∧ G.Adj x4 x4 ∧ x4 ∉ [x0,x6,x4,x12])) ((Pr3_6 x12 ∧ G.Adj x4 x12)) ((Pr3_6 x3 ∧ G.Adj x4 x3)) ((Pr3_6 x3 ∧ G.Adj x4 x3 ∧ x3 ∉ [x0,x6,x4,x12])) ((Pr3_6 x0 ∧ G.Adj x12 x0)) ((Pr3_6 x0 ∧ G.Adj x12 x0 ∧ x0 ∉ [x0,x6,x4,x12])) ((Pr3_6 x6 ∧ G.Adj x12 x6)) ((Pr3_6 x4 ∧ G.Adj x12 x4)) ((Pr3_6 x4 ∧ G.Adj x12 x4 ∧ x4 ∉ [x0,x6,x4,x12])) ((Pr3_6 x12 ∧ G.Adj x12 x12)) ((Pr3_6 x3 ∧ G.Adj x12 x3)) ((Pr3_6 x3 ∧ G.Adj x12 x3 ∧ x3 ∉ [x0,x6,x4,x12])) ((x1 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x1 ≠ x4 ∧ x1 ≠ x19)) ((x2 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x2 ≠ x4 ∧ x2 ≠ x19)) ((x3 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x3 ≠ x4 ∧ x3 ≠ x19)) ((x4 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x4 ≠ x4 ∧ x4 ≠ x19)) ((x5 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x5 ≠ x4 ∧ x5 ≠ x19)) ((x6 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x6 ≠ x4 ∧ x6 ≠ x19)) ((x7 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x7 ≠ x4 ∧ x7 ≠ x19)) ((x0 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x0 ≠ x4 ∧ x0 ≠ x19)) ((x8 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x8 ≠ x4 ∧ x8 ≠ x19)) ((x9 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x9 ≠ x4 ∧ x9 ≠ x19)) ((x10 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x10 ≠ x4 ∧ x10 ≠ x19)) ((x11 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x11 ≠ x4 ∧ x11 ≠ x19)) ((x12 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x12 ≠ x4 ∧ x12 ≠ x19)) ((x17 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x17 ≠ x4 ∧ x17 ≠ x19)) ((x18 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x18 ≠ x4 ∧ x18 ≠ x19)) ((x19 ∉ [x0,x1,x2,x3,x5,x6,x7] ∧ x19 ≠ x4 ∧ x19 ≠ x19))
  refine (?_ : ¬ _) bad
  exact (combine
(combine
(combine
(combine
(combine
(combine
(fun z => n0_1 z)
(combine
(fun z => n0_2 z)
(fun z => n0_3 z)))
(combine
(combine
(fun z => n0_4 z)
(fun z => n0_5 z))
(combine
(fun z => n0_6 z)
(fun z => n0_7 z))))
(combine
(combine
(combine
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r0.ne 0 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 1 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 2 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r0.ne 3 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 4 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 5 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(fun z => noMem ((r0.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))
(fun z => z (r1.edge 3 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r1.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r1.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r2.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r2.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r2.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => r3.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => r3.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r3.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r3.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r3.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r5.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r7.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => off0 (z).symm)
(fun z => bad0 ⟨(fun f => z.1 f.symm),(fun f => z.2 f.symm)⟩))
(combine
(fun z => bad1 ⟨(fun f => z.1 f.symm),(fun f => z.2 f.symm)⟩)
(fun z => z rfl)))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z rfl)
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => noMem (o2 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o2 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))
(combine
(combine
(combine
(fun z => noMem (o2 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o7 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o7 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o7 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))
(combine
(combine
(fun z => deny gr3_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2) (allC (z.2.2.1) allZ))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr3_6.block x0 z.1 x6 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(combine
(fun z => gr3_6.block x0 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => gr3_6.outside x6 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr3_6.block x4 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr3_6.block x12 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ))))))
(combine
(combine
(fun z => gr3_6.block x12 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => gr3_6.outside x3 z.1 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => deny ((r0.add (r1.add (r2.add (r3.add (r5.add (r6.add r7.span)))))).exit c (by simp) (by change 7 + 2 < n; omega) x4 x19) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))))))))))))))))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.1.2.1 z.2)))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2))))))
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 z.2))))))))
end NineQuarters
