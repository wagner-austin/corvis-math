import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatTwL (include_str "CaseTwL.cnf") (include_str "CaseTwL.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeTwL (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 : Fin n)
    (d0 : G.degree x0 = 4)
    (n0_1 : x0 ≠ x1)
    (a0_1 : G.Adj x0 x1)
    (n0_2 : x0 ≠ x2)
    (a0_2 : G.Adj x0 x2)
    (n0_3 : x0 ≠ x3)
    (a0_3 : G.Adj x0 x3)
    (n0_4 : x0 ≠ x4)
    (a0_4 : G.Adj x0 x4)
    (n0_5 : x0 ≠ x5)
    (d1 : G.degree x1 = 5)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (a1_3 : G.Adj x1 x3)
    (n1_4 : x1 ≠ x4)
    (a1_4 : G.Adj x1 x4)
    (n1_5 : x1 ≠ x5)
    (d2 : G.degree x2 = 6)
    (n2_3 : x2 ≠ x3)
    (a2_3 : G.Adj x2 x3)
    (n2_4 : x2 ≠ x4)
    (a2_4 : G.Adj x2 x4)
    (n2_5 : x2 ≠ x5)
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (a3_5 : G.Adj x3 x5)
    (d4 : G.degree x4 = 4)
    (n4_5 : x4 ≠ x5)
    (d5 : G.degree x5 = 4)
    (off0 : ¬ G.Adj x1 x2)
    (nt0 : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3)
    (nt3 : ∀ t, G.Adj x3 t → G.degree t ≠ 3)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4] [x5] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_2.symm,n2_3,n2_4,n1_3.symm,n2_3.symm,n3_4,n1_4.symm,n2_4.symm,n3_4.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x3,x4] [x2,x5] 2 d1 (by simp [n0_3,n0_4,n0_3.symm,n3_4,n0_4.symm,n3_4.symm]) (by simp [n2_5]) (by simp [a0_1.symm,a1_3,a1_4])
  obtain ⟨x6,l1t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x7,l1t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x1 [x0,x3,x4,x6,x7] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x3,x4] [x1,x5] 3 d2 (by simp [n0_3,n0_4,n0_3.symm,n3_4,n0_4.symm,n3_4.symm]) (by simp [n1_5]) (by simp [a0_2.symm,a2_3,a2_4])
  obtain ⟨x8,l2t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x9,l2t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x10,l2t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x2 [x0,x3,x4,x8,x9,x10] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x1,x2,x5] [x4] 0 d3 (by simp [n0_1,n0_2,n0_5,n0_1.symm,n1_2,n1_5,n0_2.symm,n1_2.symm,n2_5,n0_5.symm,n1_5.symm,n2_5.symm]) (by simp []) (by simp [a0_3.symm,a1_3.symm,a2_3.symm,a3_5])
  obtain rfl := len0 len0x
  change Row G x3 [x0,x1,x2,x5] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0,x1,x2] [x3,x5] 1 d4 (by simp [n0_1,n0_2,n0_1.symm,n1_2,n0_2.symm,n1_2.symm]) (by simp [n3_5]) (by simp [a0_4.symm,a1_4.symm,a2_4.symm])
  obtain ⟨x11,l4t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x4 [x0,x1,x2,x11] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x3] [x0,x1,x2,x4] 3 d5 (by simp []) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a3_5.symm])
  obtain ⟨x12,l5t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x13,l5t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x14,l5t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x5 [x3,x12,x13,x14] at r5
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_3,gr1_3⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨Pr1_4,gr1_4⟩ := r1.ringPair r4 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_3,gr2_3⟩ := r2.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_4,gr2_4⟩ := r2.ringPair r4 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_5,gr3_5⟩ := r3.ringPair r5 hn c h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr1_5,gr1_5⟩ := r1.ringPair r5 hn c h (by omega)
  obtain ⟨Pr2_5,gr2_5⟩ := r2.ringPair r5 hn c h (by omega)
  obtain ⟨Pr4_5,gr4_5⟩ := r4.ringPair r5 hn c h (by omega)
  have bad := unsatTwL (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x1 = x2) (x1 = x3) (x1 = x4) (x2 = x3) (x2 = x4) (x3 = x4) (G.Adj x0 x0) (G.Adj x0 x5) (x1 = x5) (x2 = x5) (x3 = x5) (x4 = x5) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (G.Adj x0 x14) (x1 = x14) (x2 = x14) (x3 = x14) (x4 = x14) (G.Adj x1 x6) (G.Adj x1 x5) (x5 = x6) (x5 = x7) (G.Adj x1 x11) (x0 = x11) (x6 = x11) (x7 = x11) (G.Adj x1 x14) (x0 = x14) (x6 = x14) (x7 = x14) (G.Adj x3 x4) (G.Adj x4 x11) (G.Adj x4 x5) (x5 = x11) (G.Adj x5 x12) (G.Adj x5 x13) (G.Adj x5 x14) (x1 = x12) (x1 = x13) (G.Adj x2 x5) (x2 = x12) (x2 = x13) (x4 = x12) (x4 = x13) (G.Adj x1 x2) (x0 = x0) (x1 = x1) (G.Adj x1 x1) (x2 = x6) (G.Adj x1 x12) (G.Adj x1 x13) (x2 = x2) (G.Adj x2 x2) (G.Adj x2 x12) (G.Adj x2 x13) (x3 = x3) (x4 = x4) (x5 = x5) (G.Adj x5 x5) (x5 = x14) (x0 = x12) (x0 = x13) (x7 = x7) (x11 = x11) (G.Adj x11 x11) (x12 = x12) (G.Adj x12 x12) (x13 = x13) (G.Adj x13 x13) (x14 = x14) (G.Adj x12 x14) (G.Adj x14 x14) (Pr3_3 x0) (Pr3_3 x1) (Pr3_3 x2) (Pr3_3 x5) ((Pr3_3 x1 ∧ G.Adj x0 x1)) ((Pr3_3 x2 ∧ G.Adj x0 x2)) ((Pr3_3 x5 ∧ G.Adj x0 x5)) ((Pr3_3 x1 ∧ G.Adj x1 x1)) ((Pr3_3 x2 ∧ G.Adj x1 x2)) ((Pr3_3 x5 ∧ G.Adj x1 x5)) ((Pr3_3 x1 ∧ G.Adj x2 x1)) ((Pr3_3 x2 ∧ G.Adj x2 x2)) ((Pr3_3 x5 ∧ G.Adj x2 x5)) ((Pr3_3 x0 ∧ G.Adj x5 x0)) ((Pr3_3 x1 ∧ G.Adj x5 x1)) ((Pr3_3 x2 ∧ G.Adj x5 x2)) ((Pr3_3 x5 ∧ G.Adj x5 x5)) (Pr3_5 x0) (Pr3_5 x1) (Pr3_5 x2) (Pr3_5 x5) (Pr3_5 x3) (Pr3_5 x12) (Pr3_5 x13) (Pr3_5 x14) ((Pr3_5 x0 ∧ G.Adj x0 x0)) ((Pr3_5 x1 ∧ G.Adj x0 x1)) ((Pr3_5 x5 ∧ G.Adj x0 x5)) ((Pr3_5 x3 ∧ G.Adj x0 x3)) ((Pr3_5 x3 ∧ G.Adj x0 x3 ∧ x3 ∉ [x0,x1,x2,x5])) ((Pr3_5 x12 ∧ G.Adj x0 x12 ∧ x12 ∉ [x0,x1,x2,x5])) ((Pr3_5 x13 ∧ G.Adj x0 x13 ∧ x13 ∉ [x0,x1,x2,x5])) ((Pr3_5 x14 ∧ G.Adj x0 x14)) ((Pr3_5 x14 ∧ G.Adj x0 x14 ∧ x14 ∉ [x0,x1,x2,x5])) ((Pr3_5 x1 ∧ G.Adj x1 x1)) ((Pr3_5 x2 ∧ G.Adj x1 x2)) ((Pr3_5 x5 ∧ G.Adj x1 x5)) ((Pr3_5 x3 ∧ G.Adj x1 x3)) ((Pr3_5 x3 ∧ G.Adj x1 x3 ∧ x3 ∉ [x0,x1,x2,x5])) ((Pr3_5 x12 ∧ G.Adj x1 x12 ∧ x12 ∉ [x0,x1,x2,x5])) ((Pr3_5 x13 ∧ G.Adj x1 x13 ∧ x13 ∉ [x0,x1,x2,x5])) ((Pr3_5 x14 ∧ G.Adj x1 x14)) ((Pr3_5 x14 ∧ G.Adj x1 x14 ∧ x14 ∉ [x0,x1,x2,x5])) ((Pr3_5 x1 ∧ G.Adj x2 x1)) ((Pr3_5 x2 ∧ G.Adj x2 x2)) ((Pr3_5 x5 ∧ G.Adj x2 x5)) ((Pr3_5 x3 ∧ G.Adj x2 x3)) ((Pr3_5 x3 ∧ G.Adj x2 x3 ∧ x3 ∉ [x0,x1,x2,x5])) ((Pr3_5 x12 ∧ G.Adj x2 x12 ∧ x12 ∉ [x0,x1,x2,x5])) ((Pr3_5 x13 ∧ G.Adj x2 x13 ∧ x13 ∉ [x0,x1,x2,x5])) ((Pr3_5 x14 ∧ G.Adj x2 x14)) ((Pr3_5 x14 ∧ G.Adj x2 x14 ∧ x14 ∉ [x0,x1,x2,x5])) ((Pr3_5 x1 ∧ G.Adj x12 x1)) ((Pr3_5 x2 ∧ G.Adj x12 x2)) ((Pr3_5 x5 ∧ G.Adj x12 x5)) ((Pr3_5 x3 ∧ G.Adj x12 x3)) ((Pr3_5 x3 ∧ G.Adj x12 x3 ∧ x3 ∉ [x0,x1,x2,x5])) ((Pr3_5 x12 ∧ G.Adj x12 x12)) ((Pr3_5 x12 ∧ G.Adj x12 x12 ∧ x12 ∉ [x0,x1,x2,x5])) ((Pr3_5 x13 ∧ G.Adj x12 x13 ∧ x13 ∉ [x0,x1,x2,x5])) ((Pr3_5 x14 ∧ G.Adj x12 x14)) ((Pr3_5 x14 ∧ G.Adj x12 x14 ∧ x14 ∉ [x0,x1,x2,x5])) ((Pr3_5 x1 ∧ G.Adj x13 x1)) ((Pr3_5 x2 ∧ G.Adj x13 x2)) ((Pr3_5 x5 ∧ G.Adj x13 x5)) ((Pr3_5 x3 ∧ G.Adj x13 x3)) ((Pr3_5 x3 ∧ G.Adj x13 x3 ∧ x3 ∉ [x0,x1,x2,x5])) ((Pr3_5 x12 ∧ G.Adj x13 x12 ∧ x12 ∉ [x0,x1,x2,x5])) ((Pr3_5 x13 ∧ G.Adj x13 x13)) ((Pr3_5 x13 ∧ G.Adj x13 x13 ∧ x13 ∉ [x0,x1,x2,x5])) ((Pr3_5 x14 ∧ G.Adj x13 x14)) ((Pr3_5 x14 ∧ G.Adj x13 x14 ∧ x14 ∉ [x0,x1,x2,x5])) ((Pr3_5 x0 ∧ G.Adj x14 x0)) ((Pr3_5 x1 ∧ G.Adj x14 x1)) ((Pr3_5 x5 ∧ G.Adj x14 x5)) ((Pr3_5 x3 ∧ G.Adj x14 x3)) ((Pr3_5 x3 ∧ G.Adj x14 x3 ∧ x3 ∉ [x0,x1,x2,x5])) ((Pr3_5 x12 ∧ G.Adj x14 x12 ∧ x12 ∉ [x0,x1,x2,x5])) ((Pr3_5 x13 ∧ G.Adj x14 x13 ∧ x13 ∉ [x0,x1,x2,x5])) ((Pr3_5 x14 ∧ G.Adj x14 x14)) ((Pr3_5 x14 ∧ G.Adj x14 x14 ∧ x14 ∉ [x0,x1,x2,x5])) (Pr4_4 x0) (Pr4_4 x1) (Pr4_4 x2) (Pr4_4 x11) ((Pr4_4 x0 ∧ G.Adj x0 x0)) ((Pr4_4 x1 ∧ G.Adj x0 x1)) ((Pr4_4 x11 ∧ G.Adj x0 x11)) ((Pr4_4 x1 ∧ G.Adj x1 x1)) ((Pr4_4 x2 ∧ G.Adj x1 x2)) ((Pr4_4 x11 ∧ G.Adj x1 x11)) ((Pr4_4 x1 ∧ G.Adj x2 x1)) ((Pr4_4 x2 ∧ G.Adj x2 x2)) ((Pr4_4 x11 ∧ G.Adj x2 x11)) ((Pr4_4 x0 ∧ G.Adj x11 x0)) ((Pr4_4 x1 ∧ G.Adj x11 x1)) ((Pr4_4 x11 ∧ G.Adj x11 x11)) ((x1 ∉ [x0,x1,x3,x4,x5] ∧ x1 ≠ x2 ∧ x1 ≠ x7)) ((x2 ∉ [x0,x1,x3,x4,x5] ∧ x2 ≠ x2 ∧ x2 ≠ x7)) ((x3 ∉ [x0,x1,x3,x4,x5] ∧ x3 ≠ x2 ∧ x3 ≠ x7)) ((x4 ∉ [x0,x1,x3,x4,x5] ∧ x4 ≠ x2 ∧ x4 ≠ x7)) ((x0 ∉ [x0,x1,x3,x4,x5] ∧ x0 ≠ x2 ∧ x0 ≠ x7)) ((x6 ∉ [x0,x1,x3,x4,x5] ∧ x6 ≠ x2 ∧ x6 ≠ x7)) ((x7 ∉ [x0,x1,x3,x4,x5] ∧ x7 ≠ x2 ∧ x7 ≠ x7)) ((x5 ∉ [x0,x1,x3,x4,x5] ∧ x5 ≠ x2 ∧ x5 ≠ x7)) ((x11 ∉ [x0,x1,x3,x4,x5] ∧ x11 ≠ x2 ∧ x11 ≠ x7)) ((x12 ∉ [x0,x1,x3,x4,x5] ∧ x12 ≠ x2 ∧ x12 ≠ x7)) ((x13 ∉ [x0,x1,x3,x4,x5] ∧ x13 ≠ x2 ∧ x13 ≠ x7)) ((x14 ∉ [x0,x1,x3,x4,x5] ∧ x14 ≠ x2 ∧ x14 ≠ x7))
  refine (?_ : ¬ _) bad
  exact (combine
(combine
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
(fun z => n0_4 z)
(combine
(fun z => n0_5 z)
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r0.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(fun z => n1_5 z)
(combine
(fun z => z (r1.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r1.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r1.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r1.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => n2_5 z)))
(combine
(fun z => n3_5 z)
(combine
(fun z => noMem ((r3.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => n4_5 z))))))
(combine
(combine
(combine
(combine
(fun z => r4.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r4.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r4.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => z (r4.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r4.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => r5.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r5.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => z (r5.edge 2 (of_decide_eq_true rfl)))
(fun z => z (r5.edge 3 (of_decide_eq_true rfl)))))
(combine
(fun z => noMem ((r5.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r5.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r5.adj x4).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => off0 z)
(combine
(fun z => z rfl)
(fun z => z rfl)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z rfl))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => noMem (o1 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))
(combine
(fun z => noMem (o5 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(combine
(fun z => noMem (o5 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o5 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))))
(combine
(combine
(fun z => deny gr3_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr3_3.blockOne x0 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => gr3_3.blockOne x1 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => gr3_3.blockOne x2 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => gr3_3.blockOne x5 z.1 x1 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr3_3.blockOne x5 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => deny gr3_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr3_5.block x0 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => gr3_5.block x1 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr3_5.block x2 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr3_5.outside x5 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))))
(combine
(fun z => gr3_5.outside x3 z.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))))
(combine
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr3_5.block x12 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => gr3_5.block x13 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr3_5.block x14 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => deny gr4_4.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => gr4_4.blockOne x0 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr4_4.blockOne x1 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => gr4_4.blockOne x2 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(fun z => gr4_4.blockOne x11 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => deny ((r0.add (r1.add (r3.add (r4.add r5.span)))).exit c (by simp) (by change 5 + 2 < n; omega) x2 x7) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))))))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(combine
(combine
(fun z => z.1.2.1 z.2)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 z.2))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (z.2).symm)))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.1 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 (z.2).symm)))))))))
end NineQuarters
