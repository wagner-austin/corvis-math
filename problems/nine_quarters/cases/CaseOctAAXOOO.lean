import problems.nine_quarters.RingEight
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatOctAAXOOO (include_str "CaseOctAAXOOO.cnf") (include_str "CaseOctAAXOOO.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeOctAAXOOO (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n)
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
    (d1 : G.degree x1 = 3)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (d2 : G.degree x2 = 3)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (d3 : G.degree x3 = 3)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (a3_7 : G.Adj x3 x7)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (n6_7 : x6 ≠ x7)
    (d7 : G.degree x7 = 4)
    (nt4 : ∀ t, G.Adj x4 t → G.degree t ≠ 3)
    (nt5 : ∀ t, G.Adj x5 t → G.degree t ≠ 3)
    (nt6 : ∀ t, G.Adj x6 t → G.degree t ≠ 3)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5,x6] [] 2 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n1_2.symm,n2_3,n2_4,n2_5,n2_6,n1_3.symm,n2_3.symm,n3_4,n3_5,n3_6,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n4_6,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm,n5_6,n1_6.symm,n2_6.symm,n3_6.symm,n4_6.symm,n5_6.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5,a0_6])
  obtain ⟨x8,l0t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x9,l0t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x0 [x1,x2,x3,x4,x5,x6,x8,x9] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0] [x2,x3,x4,x5,x6] 2 d1 (by simp []) (by simp [n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_1.symm])
  obtain ⟨x10,l1t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x11,l1t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x1 [x0,x10,x11] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0] [x1,x3,x4,x5,x6] 2 d2 (by simp []) (by simp [n1_3,n1_4,n1_5,n1_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_2.symm])
  obtain ⟨x12,l2t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x13,l2t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x2 [x0,x12,x13] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x7] [x1,x2,x4,x5,x6] 1 d3 (by simp [n0_7,n0_7.symm]) (by simp [n1_2,n1_4,n1_5,n1_6,n2_4,n2_5,n2_6,n4_5,n4_6,n5_6]) (by simp [a0_3.symm,a3_7])
  obtain ⟨x14,l3t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x3 [x0,x7,x14] at r3
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x3] [x0,x1,x2,x4,x5,x6] 3 d7 (by simp []) (by simp [n0_1,n0_2,n0_4,n0_5,n0_6,n1_2,n1_4,n1_5,n1_6,n2_4,n2_5,n2_6,n4_5,n4_6,n5_6]) (by simp [a3_7.symm])
  obtain ⟨x15,l7t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x16,l7t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x17,l7t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x7 [x3,x15,x16,x17] at r7
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ringEight hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ringEight hn h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ringEight hn h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ringEight hn h (by omega)
  obtain ⟨Pr3_7,gr3_7⟩ := r3.ringPair r7 hn c h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ringEight hn h (by omega)
  obtain ⟨Pr0_7,gr0_7⟩ := r0.ringPair r7 hn c h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  have bad := unsatOctAAXOOO (x0 = x1) (x0 = x2) (x0 = x3) (x1 = x2) (x1 = x3) (x1 = x8) (x2 = x3) (x3 = x8) (G.Adj x0 x8) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (x6 = x7) (x7 = x8) (x7 = x9) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (x5 = x10) (x6 = x10) (x8 = x10) (x9 = x10) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (x5 = x11) (x6 = x11) (x8 = x11) (x9 = x11) (G.Adj x0 x12) (x1 = x12) (x2 = x12) (x3 = x12) (x4 = x12) (x5 = x12) (x6 = x12) (x8 = x12) (x9 = x12) (G.Adj x0 x13) (x1 = x13) (x2 = x13) (x3 = x13) (x4 = x13) (x5 = x13) (x6 = x13) (x8 = x13) (x9 = x13) (G.Adj x0 x14) (x1 = x14) (x2 = x14) (x3 = x14) (x4 = x14) (x5 = x14) (x6 = x14) (x8 = x14) (x9 = x14) (G.Adj x0 x17) (x1 = x17) (x2 = x17) (x3 = x17) (x4 = x17) (x5 = x17) (x6 = x17) (x8 = x17) (x9 = x17) (x0 = x10) (x0 = x11) (G.Adj x1 x10) (x10 = x11) (G.Adj x1 x11) (G.Adj x1 x2) (G.Adj x1 x13) (x0 = x13) (x10 = x13) (x11 = x13) (x0 = x12) (G.Adj x2 x12) (x12 = x13) (G.Adj x2 x13) (G.Adj x2 x3) (G.Adj x2 x11) (x11 = x12) (G.Adj x2 x14) (x0 = x14) (x12 = x14) (x13 = x14) (G.Adj x2 x17) (x0 = x17) (x12 = x17) (x13 = x17) (G.Adj x3 x7) (x7 = x14) (G.Adj x3 x14) (G.Adj x1 x3) (G.Adj x3 x11) (x7 = x11) (x11 = x14) (G.Adj x3 x13) (x7 = x13) (G.Adj x3 x16) (x0 = x16) (x7 = x16) (x14 = x16) (G.Adj x7 x16) (G.Adj x7 x17) (x0 = x15) (G.Adj x1 x7) (x1 = x15) (x1 = x16) (G.Adj x2 x7) (x2 = x15) (x2 = x16) (G.Adj x7 x8) (x8 = x15) (x8 = x16) (G.Adj x7 x10) (x10 = x15) (x10 = x16) (x10 = x17) (G.Adj x7 x11) (x11 = x15) (x11 = x16) (x11 = x17) (G.Adj x7 x12) (x12 = x15) (x12 = x16) (G.Adj x7 x13) (x13 = x15) (x13 = x16) (G.Adj x7 x14) (x14 = x15) (x14 = x17) (G.Adj x1 x4) (G.Adj x2 x4) (G.Adj x3 x4) (G.Adj x1 x5) (G.Adj x2 x5) (G.Adj x3 x5) (G.Adj x1 x6) (G.Adj x2 x6) (G.Adj x3 x6) (x0 = x0) (G.Adj x0 x0) (x0 = x8) (G.Adj x0 x15) (G.Adj x1 x8) (G.Adj x1 x9) (x7 = x10) (G.Adj x1 x16) (x7 = x12) (G.Adj x2 x16) (x3 = x3) (x7 = x7) (G.Adj x7 x7) (x7 = x17) (G.Adj x8 x9) (G.Adj x8 x10) (G.Adj x9 x11) (G.Adj x9 x14) (x10 = x10) (G.Adj x10 x10) (G.Adj x10 x11) (G.Adj x10 x13) (x11 = x11) (G.Adj x11 x13) (G.Adj x11 x11) (G.Adj x11 x12) (G.Adj x11 x14) (x12 = x12) (G.Adj x12 x16) (G.Adj x8 x12) (G.Adj x12 x17) (G.Adj x12 x12) (G.Adj x12 x13) (x13 = x13) (G.Adj x13 x14) (G.Adj x13 x13) (G.Adj x13 x16) (G.Adj x13 x17) (x14 = x14) (G.Adj x14 x14) (G.Adj x14 x16) (G.Adj x14 x17) (x15 = x15) (G.Adj x15 x15) (x16 = x16) (G.Adj x16 x16) (x17 = x17) (G.Adj x16 x17) (G.Adj x17 x17) (Pr1_1 x0) (Pr1_1 x10) (Pr1_1 x11) ((Pr1_1 x0 ∧ G.Adj x0 x0)) ((Pr1_1 x10 ∧ G.Adj x0 x10)) ((Pr1_1 x11 ∧ G.Adj x0 x11)) ((Pr1_1 x0 ∧ G.Adj x10 x0)) ((Pr1_1 x10 ∧ G.Adj x10 x10)) ((Pr1_1 x11 ∧ G.Adj x10 x11)) ((Pr1_1 x0 ∧ G.Adj x11 x0)) ((Pr1_1 x10 ∧ G.Adj x11 x10)) ((Pr1_1 x11 ∧ G.Adj x11 x11)) (Pr2_2 x0) (Pr2_2 x12) (Pr2_2 x13) ((Pr2_2 x0 ∧ G.Adj x0 x0)) ((Pr2_2 x12 ∧ G.Adj x0 x12)) ((Pr2_2 x13 ∧ G.Adj x0 x13)) ((Pr2_2 x0 ∧ G.Adj x12 x0)) ((Pr2_2 x12 ∧ G.Adj x12 x12)) ((Pr2_2 x13 ∧ G.Adj x12 x13)) ((Pr2_2 x0 ∧ G.Adj x13 x0)) ((Pr2_2 x12 ∧ G.Adj x13 x12)) ((Pr2_2 x13 ∧ G.Adj x13 x13)) (Pr3_3 x0) (Pr3_3 x7) (Pr3_3 x14) ((Pr3_3 x0 ∧ G.Adj x0 x0)) ((Pr3_3 x7 ∧ G.Adj x0 x7)) ((Pr3_3 x0 ∧ G.Adj x7 x0)) ((Pr3_3 x7 ∧ G.Adj x7 x7)) ((Pr3_3 x14 ∧ G.Adj x7 x14)) ((Pr3_3 x0 ∧ G.Adj x14 x0)) ((Pr3_3 x7 ∧ G.Adj x14 x7)) ((Pr3_3 x14 ∧ G.Adj x14 x14)) (Pr3_7 x0) (Pr3_7 x7) (Pr3_7 x14) (Pr3_7 x3) (Pr3_7 x15) (Pr3_7 x16) (Pr3_7 x17) ((Pr3_7 x0 ∧ G.Adj x0 x0)) ((Pr3_7 x7 ∧ G.Adj x0 x7)) ((Pr3_7 x14 ∧ G.Adj x0 x14)) ((Pr3_7 x3 ∧ G.Adj x0 x3)) ((Pr3_7 x3 ∧ G.Adj x0 x3 ∧ x3 ∉ [x0,x7,x14])) ((Pr3_7 x15 ∧ G.Adj x0 x15 ∧ x15 ∉ [x0,x7,x14])) ((Pr3_7 x16 ∧ G.Adj x0 x16)) ((Pr3_7 x16 ∧ G.Adj x0 x16 ∧ x16 ∉ [x0,x7,x14])) ((Pr3_7 x17 ∧ G.Adj x0 x17)) ((Pr3_7 x17 ∧ G.Adj x0 x17 ∧ x17 ∉ [x0,x7,x14])) ((Pr3_7 x0 ∧ G.Adj x14 x0)) ((Pr3_7 x7 ∧ G.Adj x14 x7)) ((Pr3_7 x14 ∧ G.Adj x14 x14)) ((Pr3_7 x3 ∧ G.Adj x14 x3)) ((Pr3_7 x3 ∧ G.Adj x14 x3 ∧ x3 ∉ [x0,x7,x14])) ((Pr3_7 x15 ∧ G.Adj x14 x15 ∧ x15 ∉ [x0,x7,x14])) ((Pr3_7 x16 ∧ G.Adj x14 x16)) ((Pr3_7 x16 ∧ G.Adj x14 x16 ∧ x16 ∉ [x0,x7,x14])) ((Pr3_7 x17 ∧ G.Adj x14 x17)) ((Pr3_7 x17 ∧ G.Adj x14 x17 ∧ x17 ∉ [x0,x7,x14])) ((Pr3_7 x0 ∧ G.Adj x15 x0)) ((Pr3_7 x7 ∧ G.Adj x15 x7)) ((Pr3_7 x14 ∧ G.Adj x15 x14)) ((Pr3_7 x3 ∧ G.Adj x15 x3)) ((Pr3_7 x3 ∧ G.Adj x15 x3 ∧ x3 ∉ [x0,x7,x14])) ((Pr3_7 x15 ∧ G.Adj x15 x15)) ((Pr3_7 x15 ∧ G.Adj x15 x15 ∧ x15 ∉ [x0,x7,x14])) ((Pr3_7 x16 ∧ G.Adj x15 x16)) ((Pr3_7 x16 ∧ G.Adj x15 x16 ∧ x16 ∉ [x0,x7,x14])) ((Pr3_7 x17 ∧ G.Adj x15 x17)) ((Pr3_7 x17 ∧ G.Adj x15 x17 ∧ x17 ∉ [x0,x7,x14])) ((Pr3_7 x7 ∧ G.Adj x16 x7)) ((Pr3_7 x14 ∧ G.Adj x16 x14)) ((Pr3_7 x3 ∧ G.Adj x16 x3)) ((Pr3_7 x3 ∧ G.Adj x16 x3 ∧ x3 ∉ [x0,x7,x14])) ((Pr3_7 x15 ∧ G.Adj x16 x15 ∧ x15 ∉ [x0,x7,x14])) ((Pr3_7 x16 ∧ G.Adj x16 x16)) ((Pr3_7 x16 ∧ G.Adj x16 x16 ∧ x16 ∉ [x0,x7,x14])) ((Pr3_7 x17 ∧ G.Adj x16 x17)) ((Pr3_7 x17 ∧ G.Adj x16 x17 ∧ x17 ∉ [x0,x7,x14])) ((Pr3_7 x0 ∧ G.Adj x17 x0)) ((Pr3_7 x7 ∧ G.Adj x17 x7)) ((Pr3_7 x14 ∧ G.Adj x17 x14)) ((Pr3_7 x3 ∧ G.Adj x17 x3)) ((Pr3_7 x3 ∧ G.Adj x17 x3 ∧ x3 ∉ [x0,x7,x14])) ((Pr3_7 x15 ∧ G.Adj x17 x15 ∧ x15 ∉ [x0,x7,x14])) ((Pr3_7 x16 ∧ G.Adj x17 x16 ∧ x16 ∉ [x0,x7,x14])) ((Pr3_7 x17 ∧ G.Adj x17 x17)) ((Pr3_7 x17 ∧ G.Adj x17 x17 ∧ x17 ∉ [x0,x7,x14])) ((x0 ∉ [x1,x2] ∧ x0 ≠ x0 ∧ x0 ≠ x11)) ((x10 ∉ [x1,x2] ∧ x10 ≠ x0 ∧ x10 ≠ x11)) ((x11 ∉ [x1,x2] ∧ x11 ≠ x0 ∧ x11 ≠ x11)) ((x12 ∉ [x1,x2] ∧ x12 ≠ x0 ∧ x12 ≠ x11)) ((x13 ∉ [x1,x2] ∧ x13 ≠ x0 ∧ x13 ≠ x11))
  refine (?_ : ¬ _) bad
  exact (combine
(combine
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
(combine
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 0 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 2 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => z (r0.edge 6 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))))))
(combine
(combine
(combine
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => noMem ((r0.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ))))))))))
(combine
(fun z => noMem ((r0.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(combine
(fun z => noMem ((r0.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => noMem ((r0.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ))))))))))))
(combine
(combine
(fun z => n1_7 z)
(combine
(fun z => r1.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => z (r1.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => r1.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r1.edge 2 (of_decide_eq_true rfl))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r1.adj x2).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r1.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => n2_7 z)
(combine
(fun z => r2.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r2.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r2.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => r2.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r2.edge 2 (of_decide_eq_true rfl)))))
(combine
(fun z => noMem ((r2.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r2.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r2.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => noMem ((r2.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r2.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => n3_7 z)))
(combine
(fun z => r3.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r3.edge 1 (of_decide_eq_true rfl)))
(fun z => r3.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r3.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r3.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r3.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(fun z => noMem ((r3.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r3.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r3.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => n4_7 z)
(fun z => n5_7 z))
(combine
(fun z => n6_7 z)
(combine
(fun z => r7.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r7.edge 2 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => z (r7.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r7.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r7.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r7.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r7.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r7.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r7.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => nt4 x1 (z).symm d1)
(fun z => nt4 x2 (z).symm d2))))
(combine
(combine
(fun z => nt4 x3 (z).symm d3)
(combine
(fun z => nt5 x1 (z).symm d1)
(fun z => nt5 x2 (z).symm d2)))
(combine
(fun z => nt5 x3 (z).symm d3)
(combine
(fun z => nt6 x1 (z).symm d1)
(fun z => nt6 x2 (z).symm d2))))))
(combine
(combine
(combine
(combine
(fun z => nt6 x3 (z).symm d3)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => noMem (o1 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))
(combine
(combine
(fun z => noMem (o1 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(combine
(fun z => noMem (o2 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o2 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))
(combine
(fun z => noMem (o7 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o7 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o7 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))))
(combine
(combine
(combine
(fun z => noMem (o7 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(combine
(fun z => deny gr1_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => gr1_1.blockOne x0 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr1_1.blockOne x0 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => gr1_1.blockOne x10 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr1_1.blockOne x10 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr1_1.blockOne x11 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr1_1.blockOne x11 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))
(combine
(fun z => deny gr2_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => gr2_2.blockOne x0 z.1 x12 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))
(combine
(fun z => gr2_2.blockOne x0 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => gr2_2.blockOne x12 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))))
(combine
(fun z => gr2_2.blockOne x12 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr2_2.blockOne x13 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr2_2.blockOne x13 z.1 x12 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny gr3_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ)))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => gr3_3.blockOne x0 z.1 x14 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr3_3.blockOne x7 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr3_3.blockOne x7 z.1 x14 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => gr3_3.blockOne x14 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr3_3.blockOne x14 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny gr3_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => gr3_7.block x0 z.1 x14 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr3_7.block x0 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => gr3_7.outside x7 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr3_7.block x14 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr3_7.block x14 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr3_7.outside x3 z.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr3_7.block x15 z.1 x14 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr3_7.block x15 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => gr3_7.block x16 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr3_7.block x17 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr3_7.block x17 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => deny ((r1.add r2.span).exit c (by simp) (by change 2 + 2 < n; omega) x0 x11) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.1.2.2 z.2)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.2.2 (z.2).symm))))))))))
end NineQuarters
