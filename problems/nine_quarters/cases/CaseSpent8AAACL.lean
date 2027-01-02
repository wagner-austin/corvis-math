import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatSpent8AAACL (include_str "CaseSpent8AAACL.cnf") (include_str "CaseSpent8AAACL.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeSpent8AAACL (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Fin n)
    (d0 : G.degree x0 = 8)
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
    (n0_8 : x0 ≠ x8)
    (n0_9 : x0 ≠ x9)
    (n0_10 : x0 ≠ x10)
    (n0_11 : x0 ≠ x11)
    (d1 : G.degree x1 = 4)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (n1_10 : x1 ≠ x10)
    (n1_11 : x1 ≠ x11)
    (d2 : G.degree x2 = 3)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_9 : x2 ≠ x9)
    (n2_11 : x2 ≠ x11)
    (d3 : G.degree x3 = 3)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (n3_9 : x3 ≠ x9)
    (n3_11 : x3 ≠ x11)
    (d4 : G.degree x4 = 3)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_9 : x4 ≠ x9)
    (n4_11 : x4 ≠ x11)
    (d5 : G.degree x5 = 3)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (a5_7 : G.Adj x5 x7)
    (n5_8 : x5 ≠ x8)
    (n5_9 : x5 ≠ x9)
    (a5_9 : G.Adj x5 x9)
    (n5_10 : x5 ≠ x10)
    (n5_11 : x5 ≠ x11)
    (d6 : G.degree x6 = 3)
    (n6_7 : x6 ≠ x7)
    (n6_9 : x6 ≠ x9)
    (n6_11 : x6 ≠ x11)
    (a6_11 : G.Adj x6 x11)
    (d7 : G.degree x7 = 5)
    (n7_8 : x7 ≠ x8)
    (a7_8 : G.Adj x7 x8)
    (n7_9 : x7 ≠ x9)
    (n7_10 : x7 ≠ x10)
    (n7_11 : x7 ≠ x11)
    (d8 : G.degree x8 = 3)
    (n8_9 : x8 ≠ x9)
    (n8_11 : x8 ≠ x11)
    (d9 : G.degree x9 = 5)
    (n9_10 : x9 ≠ x10)
    (a9_10 : G.Adj x9 x10)
    (n9_11 : x9 ≠ x11)
    (d10 : G.degree x10 = 3)
    (n10_11 : x10 ≠ x11)
    (d11 : G.degree x11 = 4)
    (nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5,x6] [] 2 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n1_2.symm,n2_3,n2_4,n2_5,n2_6,n1_3.symm,n2_3.symm,n3_4,n3_5,n3_6,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n4_6,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm,n5_6,n1_6.symm,n2_6.symm,n3_6.symm,n4_6.symm,n5_6.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5,a0_6])
  obtain ⟨x12,l0t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x13,l0t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x0 [x1,x2,x3,x4,x5,x6,x12,x13] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0] [x2,x3,x4,x5,x6] 3 d1 (by simp []) (by simp [n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_1.symm])
  obtain ⟨x14,l1t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x15,l1t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x16,l1t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x1 [x0,x14,x15,x16] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0] [x1,x3,x4,x5,x6] 2 d2 (by simp []) (by simp [n1_3,n1_4,n1_5,n1_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_2.symm])
  obtain ⟨x17,l2t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x18,l2t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x2 [x0,x17,x18] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0] [x1,x2,x4,x5,x6] 2 d3 (by simp []) (by simp [n1_2,n1_4,n1_5,n1_6,n2_4,n2_5,n2_6,n4_5,n4_6,n5_6]) (by simp [a0_3.symm])
  obtain ⟨x19,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x20,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x0,x19,x20] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3,x5,x6] 2 d4 (by simp []) (by simp [n1_2,n1_3,n1_5,n1_6,n2_3,n2_5,n2_6,n3_5,n3_6,n5_6]) (by simp [a0_4.symm])
  obtain ⟨x21,l4t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x22,l4t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x4 [x0,x21,x22] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x0,x7,x9] [x1,x2,x3,x4,x6] 0 d5 (by simp [n0_7,n0_9,n0_7.symm,n7_9,n0_9.symm,n7_9.symm]) (by simp [n1_2,n1_3,n1_4,n1_6,n2_3,n2_4,n2_6,n3_4,n3_6,n4_6]) (by simp [a0_5.symm,a5_7,a5_9])
  obtain rfl := len0 len0x
  change Row G x5 [x0,x7,x9] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x0,x11] [x1,x2,x3,x4,x5] 1 d6 (by simp [n0_11,n0_11.symm]) (by simp [n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a0_6.symm,a6_11])
  obtain ⟨x23,l6t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x6 [x0,x11,x23] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x5,x8] [x0,x1,x2,x3,x4,x6] 3 d7 (by simp [n5_8,n5_8.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_6,n1_2,n1_3,n1_4,n1_6,n2_3,n2_4,n2_6,n3_4,n3_6,n4_6]) (by simp [a5_7.symm,a7_8])
  obtain ⟨x24,l7t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x25,l7t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x26,l7t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x7 [x5,x8,x24,x25,x26] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x7] [x0,x1,x2,x3,x4,x5,x6] 2 d8 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a7_8.symm])
  obtain ⟨x27,l8t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x28,l8t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x8 [x7,x27,x28] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x5,x10] [x0,x1,x2,x3,x4,x6] 3 d9 (by simp [n5_10,n5_10.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_6,n1_2,n1_3,n1_4,n1_6,n2_3,n2_4,n2_6,n3_4,n3_6,n4_6]) (by simp [a5_9.symm,a9_10])
  obtain ⟨x29,l9t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x30,l9t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x31,l9t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x9 [x5,x10,x29,x30,x31] at r9
  obtain ⟨l10,len0x,r10,o10⟩ := sortedRow x10 [x9] [x0,x1,x2,x3,x4,x5,x6] 2 d10 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a9_10.symm])
  obtain ⟨x32,l10t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x33,l10t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x10 [x9,x32,x33] at r10
  obtain ⟨l11,len0x,r11,o11⟩ := sortedRow x11 [x6] [x0,x1,x2,x3,x4,x5] 3 d11 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a6_11.symm])
  obtain ⟨x34,l11t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x35,l11t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x36,l11t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x11 [x6,x34,x35,x36] at r11
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr0_5,gr0_5⟩ := r0.ringPair r5 hn c h (by omega)
  obtain ⟨Pr0_6,gr0_6⟩ := r0.ringPair r6 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr5_7,gr5_7⟩ := r5.ringPair r7 hn c h (by omega)
  obtain ⟨Pr5_9,gr5_9⟩ := r5.ringPair r9 hn c h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr6_11,gr6_11⟩ := r6.ringPair r11 hn c h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr7_8,gr7_8⟩ := r7.ringPair r8 hn c h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ring hn h (by omega)
  obtain ⟨Pr9_10,gr9_10⟩ := r9.ringPair r10 hn c h (by omega)
  obtain ⟨Pr10_10,gr10_10⟩ := r10.ring hn h (by omega)
  obtain ⟨Pr11_11,gr11_11⟩ := r11.ring hn h (by omega)
  have bad := unsatSpent8AAACL (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (x6 = x7) (x7 = x12) (x7 = x13) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (x5 = x9) (x6 = x9) (x9 = x12) (x9 = x13) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (x5 = x11) (x6 = x11) (x11 = x12) (x11 = x13) (x7 = x9) (x7 = x11) (x9 = x11) (x0 = x0) (G.Adj x0 x0) (x7 = x7) (G.Adj x7 x7) (x9 = x9) (G.Adj x9 x9) (x11 = x11) (G.Adj x11 x11) (x23 = x23) (G.Adj x23 x23) (Pr5_5 x0) (Pr5_5 x7) (Pr5_5 x9) ((Pr5_5 x0 ∧ G.Adj x0 x0)) ((Pr5_5 x7 ∧ G.Adj x0 x7)) ((Pr5_5 x9 ∧ G.Adj x0 x9)) ((Pr5_5 x0 ∧ G.Adj x7 x0)) ((Pr5_5 x7 ∧ G.Adj x7 x7)) ((Pr5_5 x0 ∧ G.Adj x9 x0)) ((Pr5_5 x9 ∧ G.Adj x9 x9)) (Pr6_6 x0) (Pr6_6 x11) (Pr6_6 x23) ((Pr6_6 x0 ∧ G.Adj x0 x0)) ((Pr6_6 x11 ∧ G.Adj x0 x11)) ((Pr6_6 x0 ∧ G.Adj x11 x0)) ((Pr6_6 x11 ∧ G.Adj x11 x11)) ((Pr6_6 x0 ∧ G.Adj x23 x0)) ((Pr6_6 x23 ∧ G.Adj x23 x23))
  refine (?_ : ¬ _) bad
  exact (combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))
(combine
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => n1_7 z)))
(combine
(combine
(fun z => n1_9 z)
(fun z => n1_11 z))
(combine
(fun z => n2_7 z)
(fun z => n2_9 z))))
(combine
(combine
(combine
(fun z => n2_11 z)
(fun z => n3_7 z))
(combine
(fun z => n3_9 z)
(fun z => n3_11 z)))
(combine
(combine
(fun z => n4_7 z)
(fun z => n4_9 z))
(combine
(fun z => n4_11 z)
(fun z => n5_7 z)))))
(combine
(combine
(combine
(combine
(fun z => n5_9 z)
(fun z => n5_11 z))
(combine
(fun z => r5.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => n6_7 z)))
(combine
(combine
(fun z => n6_9 z)
(fun z => n6_11 z))
(combine
(fun z => n7_11 z)
(fun z => n9_11 z))))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))
(combine
(combine
(combine
(fun z => deny gr5_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr5_5.blockOne x0 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => gr5_5.blockOne x0 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr5_5.blockOne x7 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr5_5.blockOne x9 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => deny gr6_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x0 z.1 x23 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr6_6.blockOne x11 z.1 x23 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x23 z.1 x11 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))))))
end NineQuarters
