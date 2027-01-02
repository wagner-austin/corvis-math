import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatSevSixSix (include_str "CaseSevSixSix.cnf") (include_str "CaseSevSixSix.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeSevSixSix (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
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
    (a1_4 : G.Adj x1 x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (d2 : G.degree x2 = 6)
    (n2_3 : x2 ≠ x3)
    (a2_3 : G.Adj x2 x3)
    (n2_4 : x2 ≠ x4)
    (a2_4 : G.Adj x2 x4)
    (n2_5 : x2 ≠ x5)
    (a2_5 : G.Adj x2 x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (d3 : G.degree x3 = 6)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (a3_5 : G.Adj x3 x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (d4 : G.degree x4 = 3)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (d5 : G.degree x5 = 3)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (d6 : G.degree x6 = 4)
    (n6_7 : x6 ≠ x7)
    (d7 : G.degree x7 = 4)
    (nt6 : ∀ t, G.Adj x6 t → G.degree t ≠ 3)
    (nt7 : ∀ t, G.Adj x7 t → G.degree t ≠ 3)
    (bad0 : ¬ (¬ G.Adj x6 x2 ∧ ¬ G.Adj x6 x3 ∧ ¬ G.Adj x6 x7))
    (bad1 : ¬ (¬ G.Adj x6 x1 ∧ ¬ G.Adj x6 x3 ∧ ¬ G.Adj x6 x7))
    (bad2 : ¬ (¬ G.Adj x6 x1 ∧ ¬ G.Adj x6 x2 ∧ ¬ G.Adj x6 x7))
    (bad3 : ¬ (¬ G.Adj x6 x1 ∧ ¬ G.Adj x6 x2 ∧ ¬ G.Adj x6 x3))
    (bad4 : ¬ (¬ G.Adj x7 x2 ∧ ¬ G.Adj x7 x3 ∧ ¬ G.Adj x7 x6))
    (bad5 : ¬ (¬ G.Adj x7 x1 ∧ ¬ G.Adj x7 x3 ∧ ¬ G.Adj x7 x6))
    (bad6 : ¬ (¬ G.Adj x7 x1 ∧ ¬ G.Adj x7 x2 ∧ ¬ G.Adj x7 x6))
    (bad7 : ¬ (¬ G.Adj x7 x1 ∧ ¬ G.Adj x7 x2 ∧ ¬ G.Adj x7 x3))
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5,x6,x7] [] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_2.symm,n2_3,n2_4,n2_5,n2_6,n2_7,n1_3.symm,n2_3.symm,n3_4,n3_5,n3_6,n3_7,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n4_6,n4_7,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm,n5_6,n5_7,n1_6.symm,n2_6.symm,n3_6.symm,n4_6.symm,n5_6.symm,n6_7,n1_7.symm,n2_7.symm,n3_7.symm,n4_7.symm,n5_7.symm,n6_7.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4,x5,x6,x7] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x4,x2] [x3,x5,x6,x7] 1 d1 (by simp [n0_4,n0_2,n0_4.symm,n2_4.symm,n0_2.symm,n2_4]) (by simp [n3_5,n3_6,n3_7,n5_6,n5_7,n6_7]) (by simp [a0_1.symm,a1_4,a1_2])
  obtain ⟨x8,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x4,x2,x8] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x4,x1,x5,x3] [x6,x7] 1 d2 (by simp [n0_4,n0_1,n0_5,n0_3,n0_4.symm,n1_4.symm,n4_5,n3_4.symm,n0_1.symm,n1_4,n1_5,n1_3,n0_5.symm,n4_5.symm,n1_5.symm,n3_5.symm,n0_3.symm,n3_4,n1_3.symm,n3_5]) (by simp [n6_7]) (by simp [a0_2.symm,a2_4,a1_2.symm,a2_5,a2_3])
  obtain ⟨x9,l2t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x2 [x0,x4,x1,x5,x3,x9] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x5,x2] [x1,x4,x6,x7] 3 d3 (by simp [n0_5,n0_2,n0_5.symm,n2_5.symm,n0_2.symm,n2_5]) (by simp [n1_4,n1_6,n1_7,n4_6,n4_7,n6_7]) (by simp [a0_3.symm,a3_5,a2_3.symm])
  obtain ⟨x10,l3t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x11,l3t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x12,l3t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x3 [x0,x5,x2,x10,x11,x12] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0,x1,x2] [x3,x5,x6,x7] 0 d4 (by simp [n0_1,n0_2,n0_1.symm,n1_2,n0_2.symm,n1_2.symm]) (by simp [n3_5,n3_6,n3_7,n5_6,n5_7,n6_7]) (by simp [a0_4.symm,a1_4.symm,a2_4.symm])
  obtain rfl := len0 len0x
  change Row G x4 [x0,x1,x2] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x0,x3,x2] [x1,x4,x6,x7] 0 d5 (by simp [n0_3,n0_2,n0_3.symm,n2_3.symm,n0_2.symm,n2_3]) (by simp [n1_4,n1_6,n1_7,n4_6,n4_7,n6_7]) (by simp [a0_5.symm,a3_5.symm,a2_5.symm])
  obtain rfl := len0 len0x
  change Row G x5 [x0,x3,x2] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x0] [x1,x2,x3,x4,x5,x7] 3 d6 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_5,n1_7,n2_3,n2_4,n2_5,n2_7,n3_4,n3_5,n3_7,n4_5,n4_7,n5_7]) (by simp [a0_6.symm])
  obtain ⟨x13,l6t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x14,l6t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x15,l6t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x6 [x0,x13,x14,x15] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x0] [x1,x2,x3,x4,x5,x6] 3 d7 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_7.symm])
  obtain ⟨x16,l7t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x17,l7t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x18,l7t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x7 [x0,x16,x17,x18] at r7
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr0_5,gr0_5⟩ := r0.ringPair r5 hn c h (by omega)
  obtain ⟨Pr0_6,gr0_6⟩ := r0.ringPair r6 hn c h (by omega)
  obtain ⟨Pr0_7,gr0_7⟩ := r0.ringPair r7 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_4,gr1_4⟩ := r1.ringPair r4 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_3,gr2_3⟩ := r2.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_4,gr2_4⟩ := r2.ringPair r4 hn c h (by omega)
  obtain ⟨Pr2_5,gr2_5⟩ := r2.ringPair r5 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_5,gr3_5⟩ := r3.ringPair r5 hn c h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr1_3,gr1_3⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_6,gr2_6⟩ := r2.ringPair r6 hn c h (by omega)
  obtain ⟨Pr3_6,gr3_6⟩ := r3.ringPair r6 hn c h (by omega)
  obtain ⟨Pr3_7,gr3_7⟩ := r3.ringPair r7 hn c h (by omega)
  obtain ⟨Pr6_7,gr6_7⟩ := r6.ringPair r7 hn c h (by omega)
  have bad := unsatSevSixSix (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x7) (x1 = x2) (x1 = x3) (x1 = x5) (x1 = x6) (x1 = x7) (x2 = x3) (x2 = x6) (x2 = x7) (x3 = x6) (x3 = x7) (x4 = x6) (x4 = x7) (x5 = x6) (x5 = x7) (x6 = x7) (G.Adj x0 x0) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (x5 = x8) (x6 = x8) (x7 = x8) (G.Adj x0 x15) (x1 = x15) (x2 = x15) (x3 = x15) (x4 = x15) (x5 = x15) (x6 = x15) (x7 = x15) (G.Adj x0 x18) (x1 = x18) (x2 = x18) (x3 = x18) (x4 = x18) (x5 = x18) (x6 = x18) (x7 = x18) (G.Adj x1 x8) (G.Adj x1 x6) (G.Adj x1 x7) (G.Adj x2 x6) (x6 = x9) (G.Adj x2 x7) (x7 = x9) (G.Adj x2 x14) (x0 = x14) (x4 = x14) (x1 = x14) (x5 = x14) (x3 = x14) (x9 = x14) (G.Adj x2 x15) (x0 = x15) (x9 = x15) (G.Adj x3 x11) (G.Adj x1 x3) (x1 = x10) (x1 = x11) (x1 = x12) (G.Adj x3 x6) (x6 = x10) (x6 = x11) (x6 = x12) (G.Adj x3 x7) (x7 = x10) (x7 = x11) (x7 = x12) (G.Adj x3 x15) (x10 = x15) (x11 = x15) (x12 = x15) (G.Adj x3 x18) (x0 = x18) (x10 = x18) (x11 = x18) (x12 = x18) (G.Adj x3 x4) (G.Adj x4 x6) (G.Adj x4 x7) (G.Adj x1 x5) (G.Adj x5 x6) (G.Adj x5 x7) (G.Adj x6 x13) (G.Adj x6 x14) (G.Adj x6 x15) (x1 = x13) (x2 = x13) (x2 = x14) (x3 = x13) (G.Adj x6 x7) (x7 = x13) (x7 = x14) (G.Adj x6 x16) (x0 = x16) (x13 = x16) (x14 = x16) (x15 = x16) (G.Adj x7 x16) (G.Adj x7 x17) (G.Adj x7 x18) (x1 = x16) (x1 = x17) (x2 = x16) (x2 = x17) (x3 = x16) (x3 = x17) (x6 = x16) (x6 = x17) (G.Adj x7 x15) (x15 = x17) (x15 = x18) (x0 = x0) (x1 = x1) (x2 = x2) (G.Adj x2 x2) (G.Adj x2 x8) (x3 = x3) (x4 = x11) (G.Adj x3 x16) (x4 = x4) (x5 = x5) (x6 = x6) (x6 = x14) (x7 = x7) (G.Adj x7 x13) (x4 = x17) (x5 = x17) (x8 = x8) (G.Adj x8 x8) (x13 = x13) (G.Adj x13 x13) (G.Adj x13 x14) (x14 = x14) (G.Adj x14 x14) (x15 = x15) (G.Adj x13 x15) (G.Adj x14 x15) (G.Adj x15 x15) (G.Adj x15 x16) (x16 = x16) (G.Adj x13 x16) (G.Adj x16 x16) (x18 = x18) (G.Adj x13 x18) (G.Adj x16 x18) (G.Adj x18 x18) (Pr1_4 x0) (Pr1_4 x4) (Pr1_4 x2) (Pr1_4 x8) (Pr1_4 x1) ((Pr1_4 x0 ∧ G.Adj x0 x0)) ((Pr1_4 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x4,x2,x8])) ((Pr1_4 x4 ∧ G.Adj x0 x4)) ((Pr1_4 x2 ∧ G.Adj x0 x2)) ((Pr1_4 x2 ∧ G.Adj x0 x2 ∧ x2 ∉ [x0,x4,x2,x8])) ((Pr1_4 x8 ∧ G.Adj x0 x8)) ((Pr1_4 x1 ∧ G.Adj x0 x1)) ((Pr1_4 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x4,x2,x8])) ((Pr1_4 x4 ∧ G.Adj x2 x4)) ((Pr1_4 x2 ∧ G.Adj x2 x2)) ((Pr1_4 x2 ∧ G.Adj x2 x2 ∧ x2 ∉ [x0,x4,x2,x8])) ((Pr1_4 x8 ∧ G.Adj x2 x8)) ((Pr1_4 x1 ∧ G.Adj x2 x1)) ((Pr1_4 x1 ∧ G.Adj x2 x1 ∧ x1 ∉ [x0,x4,x2,x8])) ((Pr1_4 x0 ∧ G.Adj x8 x0)) ((Pr1_4 x0 ∧ G.Adj x8 x0 ∧ x0 ∉ [x0,x4,x2,x8])) ((Pr1_4 x4 ∧ G.Adj x8 x4)) ((Pr1_4 x2 ∧ G.Adj x8 x2)) ((Pr1_4 x2 ∧ G.Adj x8 x2 ∧ x2 ∉ [x0,x4,x2,x8])) ((Pr1_4 x8 ∧ G.Adj x8 x8)) ((Pr1_4 x1 ∧ G.Adj x8 x1)) ((Pr1_4 x1 ∧ G.Adj x8 x1 ∧ x1 ∉ [x0,x4,x2,x8])) (Pr6_6 x0) (Pr6_6 x13) (Pr6_6 x14) (Pr6_6 x15) ((Pr6_6 x0 ∧ G.Adj x0 x0)) ((Pr6_6 x13 ∧ G.Adj x0 x13)) ((Pr6_6 x14 ∧ G.Adj x0 x14)) ((Pr6_6 x15 ∧ G.Adj x0 x15)) ((Pr6_6 x13 ∧ G.Adj x13 x13)) ((Pr6_6 x14 ∧ G.Adj x13 x14)) ((Pr6_6 x15 ∧ G.Adj x13 x15)) ((Pr6_6 x13 ∧ G.Adj x14 x13)) ((Pr6_6 x14 ∧ G.Adj x14 x14)) ((Pr6_6 x15 ∧ G.Adj x14 x15)) ((Pr6_6 x0 ∧ G.Adj x15 x0)) ((Pr6_6 x13 ∧ G.Adj x15 x13)) ((Pr6_6 x14 ∧ G.Adj x15 x14)) ((Pr6_6 x15 ∧ G.Adj x15 x15)) (Pr6_7 x0) (Pr6_7 x13) (Pr6_7 x14) (Pr6_7 x15) (Pr6_7 x16) (Pr6_7 x17) (Pr6_7 x18) ((Pr6_7 x0 ∧ G.Adj x0 x0)) ((Pr6_7 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x13,x14,x15])) ((Pr6_7 x14 ∧ G.Adj x0 x14)) ((Pr6_7 x15 ∧ G.Adj x0 x15)) ((Pr6_7 x16 ∧ G.Adj x0 x16 ∧ x16 ∉ [x0,x13,x14,x15])) ((Pr6_7 x17 ∧ G.Adj x0 x17)) ((Pr6_7 x17 ∧ G.Adj x0 x17 ∧ x17 ∉ [x0,x13,x14,x15])) ((Pr6_7 x18 ∧ G.Adj x0 x18)) ((Pr6_7 x18 ∧ G.Adj x0 x18 ∧ x18 ∉ [x0,x13,x14,x15])) ((Pr6_7 x0 ∧ G.Adj x13 x0)) ((Pr6_7 x0 ∧ G.Adj x13 x0 ∧ x0 ∉ [x0,x13,x14,x15])) ((Pr6_7 x14 ∧ G.Adj x13 x14)) ((Pr6_7 x15 ∧ G.Adj x13 x15)) ((Pr6_7 x16 ∧ G.Adj x13 x16 ∧ x16 ∉ [x0,x13,x14,x15])) ((Pr6_7 x17 ∧ G.Adj x13 x17)) ((Pr6_7 x17 ∧ G.Adj x13 x17 ∧ x17 ∉ [x0,x13,x14,x15])) ((Pr6_7 x18 ∧ G.Adj x13 x18)) ((Pr6_7 x18 ∧ G.Adj x13 x18 ∧ x18 ∉ [x0,x13,x14,x15])) ((Pr6_7 x0 ∧ G.Adj x15 x0)) ((Pr6_7 x0 ∧ G.Adj x15 x0 ∧ x0 ∉ [x0,x13,x14,x15])) ((Pr6_7 x13 ∧ G.Adj x15 x13)) ((Pr6_7 x14 ∧ G.Adj x15 x14)) ((Pr6_7 x15 ∧ G.Adj x15 x15)) ((Pr6_7 x16 ∧ G.Adj x15 x16 ∧ x16 ∉ [x0,x13,x14,x15])) ((Pr6_7 x17 ∧ G.Adj x15 x17)) ((Pr6_7 x17 ∧ G.Adj x15 x17 ∧ x17 ∉ [x0,x13,x14,x15])) ((Pr6_7 x13 ∧ G.Adj x16 x13)) ((Pr6_7 x14 ∧ G.Adj x16 x14)) ((Pr6_7 x15 ∧ G.Adj x16 x15)) ((Pr6_7 x16 ∧ G.Adj x16 x16)) ((Pr6_7 x16 ∧ G.Adj x16 x16 ∧ x16 ∉ [x0,x13,x14,x15])) ((Pr6_7 x17 ∧ G.Adj x16 x17)) ((Pr6_7 x17 ∧ G.Adj x16 x17 ∧ x17 ∉ [x0,x13,x14,x15])) ((Pr6_7 x18 ∧ G.Adj x16 x18)) ((Pr6_7 x18 ∧ G.Adj x16 x18 ∧ x18 ∉ [x0,x13,x14,x15])) ((Pr6_7 x0 ∧ G.Adj x18 x0)) ((Pr6_7 x0 ∧ G.Adj x18 x0 ∧ x0 ∉ [x0,x13,x14,x15])) ((Pr6_7 x13 ∧ G.Adj x18 x13)) ((Pr6_7 x14 ∧ G.Adj x18 x14)) ((Pr6_7 x16 ∧ G.Adj x18 x16 ∧ x16 ∉ [x0,x13,x14,x15])) ((Pr6_7 x17 ∧ G.Adj x18 x17)) ((Pr6_7 x17 ∧ G.Adj x18 x17 ∧ x17 ∉ [x0,x13,x14,x15])) ((Pr6_7 x18 ∧ G.Adj x18 x18)) ((Pr6_7 x18 ∧ G.Adj x18 x18 ∧ x18 ∉ [x0,x13,x14,x15])) ((x1 ∉ [x0,x1,x2,x4,x5,x6] ∧ x1 ≠ x3 ∧ x1 ≠ x7)) ((x2 ∉ [x0,x1,x2,x4,x5,x6] ∧ x2 ≠ x3 ∧ x2 ≠ x7)) ((x3 ∉ [x0,x1,x2,x4,x5,x6] ∧ x3 ≠ x3 ∧ x3 ≠ x7)) ((x4 ∉ [x0,x1,x2,x4,x5,x6] ∧ x4 ≠ x3 ∧ x4 ≠ x7)) ((x5 ∉ [x0,x1,x2,x4,x5,x6] ∧ x5 ≠ x3 ∧ x5 ≠ x7)) ((x6 ∉ [x0,x1,x2,x4,x5,x6] ∧ x6 ≠ x3 ∧ x6 ≠ x7)) ((x7 ∉ [x0,x1,x2,x4,x5,x6] ∧ x7 ≠ x3 ∧ x7 ≠ x7)) ((x0 ∉ [x0,x1,x2,x4,x5,x6] ∧ x0 ≠ x3 ∧ x0 ≠ x7)) ((x8 ∉ [x0,x1,x2,x4,x5,x6] ∧ x8 ≠ x3 ∧ x8 ≠ x7)) ((x9 ∉ [x0,x1,x2,x4,x5,x6] ∧ x9 ≠ x3 ∧ x9 ≠ x7)) ((x13 ∉ [x0,x1,x2,x4,x5,x6] ∧ x13 ≠ x3 ∧ x13 ≠ x7)) ((x14 ∉ [x0,x1,x2,x4,x5,x6] ∧ x14 ≠ x3 ∧ x14 ≠ x7)) ((x15 ∉ [x0,x1,x2,x4,x5,x6] ∧ x15 ≠ x3 ∧ x15 ≠ x7)) ((x1 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x1 ≠ x6 ∧ x1 ≠ x18)) ((x2 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x2 ≠ x6 ∧ x2 ≠ x18)) ((x3 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x3 ≠ x6 ∧ x3 ≠ x18)) ((x4 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x4 ≠ x6 ∧ x4 ≠ x18)) ((x5 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x5 ≠ x6 ∧ x5 ≠ x18)) ((x6 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x6 ≠ x6 ∧ x6 ≠ x18)) ((x7 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x7 ≠ x6 ∧ x7 ≠ x18)) ((x0 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x0 ≠ x6 ∧ x0 ≠ x18)) ((x8 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x8 ≠ x6 ∧ x8 ≠ x18)) ((x9 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x9 ≠ x6 ∧ x9 ≠ x18)) ((x10 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x10 ≠ x6 ∧ x10 ≠ x18)) ((x11 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x11 ≠ x6 ∧ x11 ≠ x18)) ((x12 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x12 ≠ x6 ∧ x12 ≠ x18)) ((x16 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x16 ≠ x6 ∧ x16 ≠ x18)) ((x17 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x17 ≠ x6 ∧ x17 ≠ x18)) ((x18 ∉ [x0,x1,x2,x3,x4,x5,x7] ∧ x18 ≠ x6 ∧ x18 ≠ x18)) ((x1 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x1 ≠ x3 ∧ x1 ≠ x18)) ((x2 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x2 ≠ x3 ∧ x2 ≠ x18)) ((x3 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x3 ≠ x3 ∧ x3 ≠ x18)) ((x4 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x4 ≠ x3 ∧ x4 ≠ x18)) ((x5 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x5 ≠ x3 ∧ x5 ≠ x18)) ((x6 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x6 ≠ x3 ∧ x6 ≠ x18)) ((x7 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x7 ≠ x3 ∧ x7 ≠ x18)) ((x0 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x0 ≠ x3 ∧ x0 ≠ x18)) ((x8 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x8 ≠ x3 ∧ x8 ≠ x18)) ((x9 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x9 ≠ x3 ∧ x9 ≠ x18)) ((x13 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x13 ≠ x3 ∧ x13 ≠ x18)) ((x14 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x14 ≠ x3 ∧ x14 ≠ x18)) ((x15 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x15 ≠ x3 ∧ x15 ≠ x18)) ((x16 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x16 ≠ x3 ∧ x16 ≠ x18)) ((x17 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x17 ≠ x3 ∧ x17 ≠ x18)) ((x18 ∉ [x0,x1,x2,x4,x5,x6,x7] ∧ x18 ≠ x3 ∧ x18 ≠ x18))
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
(fun z => n0_4 z)
(fun z => n0_5 z))))
(combine
(combine
(fun z => n0_6 z)
(fun z => n0_7 z))
(combine
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 2 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 2 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 3 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r0.ne 3 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 4 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 4 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => r0.ne 5 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem ((r0.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))
(fun z => noMem ((r0.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ)))))))))))
(combine
(combine
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r1.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r1.edge 3 (of_decide_eq_true rfl)))))
(combine
(fun z => noMem ((r1.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r1.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r2.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(fun z => noMem ((r2.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r2.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem ((r2.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(combine
(fun z => z (r3.edge 4 (of_decide_eq_true rfl)))
(fun z => noMem ((r3.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
(fun z => noMem ((r3.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r3.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r3.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))))
(combine
(fun z => noMem ((r3.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r4.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r4.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r4.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r5.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r5.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r5.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => r6.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r6.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r6.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => z (r6.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => z (r6.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r6.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r6.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r6.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r6.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r6.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => r7.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r7.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r7.edge 1 (of_decide_eq_true rfl)))
(fun z => z (r7.edge 2 (of_decide_eq_true rfl)))))
(combine
(fun z => z (r7.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r7.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r7.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r7.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => bad2 ⟨(fun f => z.1 f.symm),(fun f => z.2.1 f.symm),z.2.2⟩)
(fun z => bad3 ⟨(fun f => z.1 f.symm),(fun f => z.2.1 f.symm),(fun f => z.2.2 f.symm)⟩))))
(combine
(combine
(fun z => bad6 ⟨(fun f => z.1 f.symm),(fun f => z.2.1 f.symm),(fun f => z.2.2 f.symm)⟩)
(combine
(fun z => bad7 ⟨(fun f => z.1 f.symm),(fun f => z.2.1 f.symm),(fun f => z.2.2 f.symm)⟩)
(fun z => z rfl)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z rfl)))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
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
(fun z => z.1.ne z.2))))))
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))
(combine
(fun z => noMem (o3 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o3 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o3 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem (o6 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o6 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o6 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(combine
(fun z => noMem (o6 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o6 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))))
(combine
(combine
(fun z => noMem (o6 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o6 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem (o7 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o7 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o7 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))))
(combine
(combine
(combine
(fun z => noMem (o7 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o7 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o7 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(combine
(fun z => noMem (o7 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => deny gr1_4.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2) (allC (z.2.2.1) allZ)))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr1_4.block x0 z.1 x4 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))
(fun z => gr1_4.block x0 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(combine
(fun z => gr1_4.outside x4 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr1_4.block x2 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr1_4.block x8 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ))))
(fun z => gr1_4.block x8 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => gr1_4.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => deny gr6_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => gr6_6.blockOne x0 z.1 x13 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => gr6_6.blockOne x0 z.1 x14 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr6_6.blockOne x13 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x14 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x15 z.1 x13 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => gr6_6.blockOne x15 z.1 x14 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => deny gr6_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr6_7.block x0 z.1 x13 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr6_7.block x13 z.1 x13 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr6_7.outside x14 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr6_7.block x15 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => gr6_7.block x16 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr6_7.outside x17 z.1 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => gr6_7.block x18 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => deny ((r0.add (r1.add (r2.add (r4.add (r5.add r6.span))))).exit c (by simp) (by change 6 + 2 < n; omega) x3 x7) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))))))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.1.2.1 z.2))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))))
(combine
(fun z => z.1.2.2 z.2)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => z.1.2.2 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (z.2).symm))))
(combine
(combine
(fun z => deny ((r0.add (r1.add (r2.add (r3.add (r4.add (r5.add r7.span)))))).exit c (by simp) (by change 7 + 2 < n; omega) x6 x18) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))))))))))))))))))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))))))
(combine
(combine
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 z.2))))))
(combine
(combine
(combine
(combine
(fun z => deny ((r0.add (r1.add (r2.add (r4.add (r5.add (r6.add r7.span)))))).exit c (by simp) (by change 7 + 2 < n; omega) x3 x18) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))))))))))))))))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))))
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(fun z => z.1.2.1 (z.2).symm))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => z.1.2.2 z.2))))))))))
end NineQuarters
