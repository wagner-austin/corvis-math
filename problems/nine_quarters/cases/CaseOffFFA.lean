import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatOffFFA (include_str "CaseOffFFA.cnf") (include_str "CaseOffFFA.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeOffFFA (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Fin n)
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
    (n0_6 : x0 ≠ x6)
    (n0_7 : x0 ≠ x7)
    (n0_8 : x0 ≠ x8)
    (n0_9 : x0 ≠ x9)
    (d1 : G.degree x1 = 5)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (a1_5 : G.Adj x1 x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (d2 : G.degree x2 = 5)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (a2_6 : G.Adj x2 x6)
    (n2_7 : x2 ≠ x7)
    (n2_8 : x2 ≠ x8)
    (n2_9 : x2 ≠ x9)
    (d3 : G.degree x3 = 6)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (a3_7 : G.Adj x3 x7)
    (n3_8 : x3 ≠ x8)
    (a3_8 : G.Adj x3 x8)
    (n3_9 : x3 ≠ x9)
    (a3_9 : G.Adj x3 x9)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (n4_9 : x4 ≠ x9)
    (d5 : G.degree x5 = 3)
    (d6 : G.degree x6 = 3)
    (d7 : G.degree x7 = 3)
    (n7_8 : x7 ≠ x8)
    (n7_9 : x7 ≠ x9)
    (d8 : G.degree x8 = 3)
    (n8_9 : x8 ≠ x9)
    (d9 : G.degree x9 = 3)
    (off1 : ¬ G.Adj x1 x4)
    (off2 : ¬ G.Adj x2 x4)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4] [] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_2.symm,n2_3,n2_4,n1_3.symm,n2_3.symm,n3_4,n1_4.symm,n2_4.symm,n3_4.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x5] [x2,x3,x4] 3 d1 (by simp [n0_5,n0_5.symm]) (by simp [n2_3,n2_4,n3_4]) (by simp [a0_1.symm,a1_5])
  obtain ⟨x10,l1t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x11,l1t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x12,l1t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x1 [x0,x5,x10,x11,x12] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x6] [x1,x3,x4] 3 d2 (by simp [n0_6,n0_6.symm]) (by simp [n1_3,n1_4,n3_4]) (by simp [a0_2.symm,a2_6])
  obtain ⟨x13,l2t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x14,l2t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x15,l2t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x2 [x0,x6,x13,x14,x15] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x7,x8,x9] [x1,x2,x4] 2 d3 (by simp [n0_7,n0_8,n0_9,n0_7.symm,n7_8,n7_9,n0_8.symm,n7_8.symm,n8_9,n0_9.symm,n7_9.symm,n8_9.symm]) (by simp [n1_2,n1_4,n2_4]) (by simp [a0_3.symm,a3_7,a3_8,a3_9])
  obtain ⟨x16,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x17,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x0,x7,x8,x9,x16,x17] at r3
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x1] [x0,x2,x3,x4] 2 d5 (by simp []) (by simp [n0_2,n0_3,n0_4,n2_3,n2_4,n3_4]) (by simp [a1_5.symm])
  obtain ⟨x18,l5t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x19,l5t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x5 [x1,x18,x19] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x2] [x0,x1,x3,x4] 2 d6 (by simp []) (by simp [n0_1,n0_3,n0_4,n1_3,n1_4,n3_4]) (by simp [a2_6.symm])
  obtain ⟨x20,l6t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x21,l6t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x6 [x2,x20,x21] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x3] [x0,x1,x2,x4] 2 d7 (by simp []) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a3_7.symm])
  obtain ⟨x22,l7t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x23,l7t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x7 [x3,x22,x23] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x3] [x0,x1,x2,x4] 2 d8 (by simp []) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a3_8.symm])
  obtain ⟨x24,l8t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x25,l8t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x8 [x3,x24,x25] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x3] [x0,x1,x2,x4] 2 d9 (by simp []) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a3_9.symm])
  obtain ⟨x26,l9t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x27,l9t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x9 [x3,x26,x27] at r9
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_5,gr1_5⟩ := r1.ringPair r5 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_6,gr2_6⟩ := r2.ringPair r6 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_7,gr3_7⟩ := r3.ringPair r7 hn c h (by omega)
  obtain ⟨Pr3_8,gr3_8⟩ := r3.ringPair r8 hn c h (by omega)
  obtain ⟨Pr3_9,gr3_9⟩ := r3.ringPair r9 hn c h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_3,gr1_3⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨Pr1_6,gr1_6⟩ := r1.ringPair r6 hn c h (by omega)
  obtain ⟨Pr2_3,gr2_3⟩ := r2.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_5,gr2_5⟩ := r2.ringPair r5 hn c h (by omega)
  obtain ⟨Pr7_8,gr7_8⟩ := r7.ringPair r8 hn c h (by omega)
  obtain ⟨Pr7_9,gr7_9⟩ := r7.ringPair r9 hn c h (by omega)
  obtain ⟨Pr8_9,gr8_9⟩ := r8.ringPair r9 hn c h (by omega)
  have bad := unsatOffFFA (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x7) (x0 = x9) (x1 = x2) (x1 = x3) (G.Adj x0 x0) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (G.Adj x0 x15) (x1 = x15) (x2 = x15) (x3 = x15) (x4 = x15) (G.Adj x2 x15) (G.Adj x1 x2) (x1 = x13) (x1 = x14) (G.Adj x2 x3) (x3 = x13) (x3 = x14) (G.Adj x2 x7) (x6 = x7) (x7 = x13) (x7 = x14) (x7 = x15) (G.Adj x2 x9) (x6 = x9) (x9 = x13) (x9 = x14) (x9 = x15) (x7 = x9) (x8 = x9) (G.Adj x1 x3) (x1 = x16) (x1 = x17) (x2 = x16) (x2 = x17) (G.Adj x3 x22) (x0 = x22) (x7 = x22) (x8 = x22) (x9 = x22) (x16 = x22) (x17 = x22) (G.Adj x3 x23) (x0 = x23) (x7 = x23) (x8 = x23) (x9 = x23) (x16 = x23) (x17 = x23) (G.Adj x3 x25) (x0 = x25) (x7 = x25) (x8 = x25) (x9 = x25) (x16 = x25) (x17 = x25) (G.Adj x3 x27) (x0 = x27) (x7 = x27) (x8 = x27) (x9 = x27) (x16 = x27) (x17 = x27) (x2 = x21) (G.Adj x6 x20) (G.Adj x6 x21) (G.Adj x6 x15) (x15 = x20) (x15 = x21) (x3 = x22) (x3 = x23) (G.Adj x7 x22) (x22 = x23) (G.Adj x7 x23) (G.Adj x6 x7) (x6 = x22) (x6 = x23) (G.Adj x7 x8) (G.Adj x7 x9) (G.Adj x7 x15) (x15 = x22) (x15 = x23) (G.Adj x7 x21) (x3 = x21) (x21 = x22) (x21 = x23) (G.Adj x7 x25) (x3 = x25) (x22 = x25) (x23 = x25) (G.Adj x7 x26) (x3 = x26) (x22 = x26) (x23 = x26) (G.Adj x8 x24) (G.Adj x8 x25) (G.Adj x6 x8) (x6 = x24) (x6 = x25) (x7 = x24) (G.Adj x8 x9) (x9 = x24) (G.Adj x8 x15) (x15 = x24) (x15 = x25) (G.Adj x8 x22) (x22 = x24) (G.Adj x8 x26) (x24 = x26) (x25 = x26) (G.Adj x8 x27) (x3 = x27) (x24 = x27) (x25 = x27) (G.Adj x9 x26) (G.Adj x9 x27) (G.Adj x6 x9) (x6 = x26) (x6 = x27) (x7 = x26) (x8 = x26) (G.Adj x9 x15) (x15 = x26) (x15 = x27) (G.Adj x9 x21) (x21 = x26) (x21 = x27) (G.Adj x9 x23) (x23 = x27) (G.Adj x9 x25) (G.Adj x1 x4) (G.Adj x2 x4) (x0 = x0) (x1 = x1) (G.Adj x1 x1) (G.Adj x1 x13) (x1 = x23) (x1 = x25) (x1 = x27) (x1 = x20) (x1 = x22) (x1 = x24) (x1 = x26) (x1 = x21) (x2 = x2) (G.Adj x2 x2) (x6 = x17) (x15 = x17) (x17 = x21) (x2 = x22) (x2 = x23) (x2 = x25) (x2 = x27) (x3 = x3) (G.Adj x3 x3) (x4 = x4) (G.Adj x4 x4) (x6 = x6) (G.Adj x6 x6) (x0 = x20) (x7 = x7) (G.Adj x7 x7) (G.Adj x7 x27) (x8 = x8) (G.Adj x8 x8) (x0 = x24) (x9 = x9) (G.Adj x9 x9) (x9 = x26) (x0 = x26) (x13 = x13) (x13 = x16) (G.Adj x13 x13) (G.Adj x13 x16) (x15 = x15) (G.Adj x15 x15) (x16 = x16) (x16 = x26) (G.Adj x16 x16) (x22 = x22) (G.Adj x22 x22) (G.Adj x22 x23) (G.Adj x22 x24) (x23 = x23) (G.Adj x23 x23) (x24 = x24) (G.Adj x24 x24) (G.Adj x24 x26) (x25 = x25) (G.Adj x24 x25) (G.Adj x25 x25) (x26 = x26) (G.Adj x26 x26) (G.Adj x26 x27) (x27 = x27) (G.Adj x24 x27) (G.Adj x27 x27) (Pr0_0 x1) (Pr0_0 x2) (Pr0_0 x3) (Pr0_0 x4) ((Pr0_0 x1 ∧ G.Adj x1 x1)) ((Pr0_0 x2 ∧ G.Adj x1 x2)) ((Pr0_0 x3 ∧ G.Adj x1 x3)) ((Pr0_0 x4 ∧ G.Adj x1 x4)) ((Pr0_0 x1 ∧ G.Adj x2 x1)) ((Pr0_0 x2 ∧ G.Adj x2 x2)) ((Pr0_0 x3 ∧ G.Adj x2 x3)) ((Pr0_0 x4 ∧ G.Adj x2 x4)) ((Pr0_0 x1 ∧ G.Adj x3 x1)) ((Pr0_0 x2 ∧ G.Adj x3 x2)) ((Pr0_0 x3 ∧ G.Adj x3 x3)) ((Pr0_0 x4 ∧ G.Adj x3 x4)) ((Pr0_0 x1 ∧ G.Adj x4 x1)) ((Pr0_0 x2 ∧ G.Adj x4 x2)) ((Pr0_0 x4 ∧ G.Adj x4 x4)) (Pr7_7 x3) (Pr7_7 x22) (Pr7_7 x23) ((Pr7_7 x3 ∧ G.Adj x3 x3)) ((Pr7_7 x22 ∧ G.Adj x3 x22)) ((Pr7_7 x23 ∧ G.Adj x3 x23)) ((Pr7_7 x22 ∧ G.Adj x22 x22)) ((Pr7_7 x23 ∧ G.Adj x22 x23)) ((Pr7_7 x3 ∧ G.Adj x23 x3)) ((Pr7_7 x22 ∧ G.Adj x23 x22)) ((Pr7_7 x23 ∧ G.Adj x23 x23)) (Pr8_8 x3) (Pr8_8 x24) (Pr8_8 x25) ((Pr8_8 x3 ∧ G.Adj x3 x3)) ((Pr8_8 x25 ∧ G.Adj x3 x25)) ((Pr8_8 x24 ∧ G.Adj x24 x24)) ((Pr8_8 x25 ∧ G.Adj x24 x25)) ((Pr8_8 x3 ∧ G.Adj x25 x3)) ((Pr8_8 x24 ∧ G.Adj x25 x24)) ((Pr8_8 x25 ∧ G.Adj x25 x25)) (Pr9_9 x3) (Pr9_9 x26) (Pr9_9 x27) ((Pr9_9 x3 ∧ G.Adj x3 x3)) ((Pr9_9 x27 ∧ G.Adj x3 x27)) ((Pr9_9 x26 ∧ G.Adj x26 x26)) ((Pr9_9 x27 ∧ G.Adj x26 x27)) ((Pr9_9 x3 ∧ G.Adj x27 x3)) ((Pr9_9 x26 ∧ G.Adj x27 x26)) ((Pr9_9 x27 ∧ G.Adj x27 x27)) (Pr2_3 x0) (Pr2_3 x6) (Pr2_3 x13) (Pr2_3 x14) (Pr2_3 x15) (Pr2_3 x7) (Pr2_3 x8) (Pr2_3 x9) (Pr2_3 x16) (Pr2_3 x17) ((Pr2_3 x0 ∧ G.Adj x0 x0)) ((Pr2_3 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x6 ∧ G.Adj x0 x6)) ((Pr2_3 x14 ∧ G.Adj x0 x14)) ((Pr2_3 x15 ∧ G.Adj x0 x15)) ((Pr2_3 x7 ∧ G.Adj x0 x7)) ((Pr2_3 x7 ∧ G.Adj x0 x7 ∧ x7 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x8 ∧ G.Adj x0 x8)) ((Pr2_3 x8 ∧ G.Adj x0 x8 ∧ x8 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x9 ∧ G.Adj x0 x9)) ((Pr2_3 x9 ∧ G.Adj x0 x9 ∧ x9 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x16 ∧ G.Adj x0 x16 ∧ x16 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x17 ∧ G.Adj x0 x17)) ((Pr2_3 x17 ∧ G.Adj x0 x17 ∧ x17 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x0 ∧ G.Adj x6 x0)) ((Pr2_3 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x6 ∧ G.Adj x6 x6)) ((Pr2_3 x14 ∧ G.Adj x6 x14)) ((Pr2_3 x15 ∧ G.Adj x6 x15)) ((Pr2_3 x7 ∧ G.Adj x6 x7)) ((Pr2_3 x7 ∧ G.Adj x6 x7 ∧ x7 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x8 ∧ G.Adj x6 x8)) ((Pr2_3 x8 ∧ G.Adj x6 x8 ∧ x8 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x9 ∧ G.Adj x6 x9)) ((Pr2_3 x9 ∧ G.Adj x6 x9 ∧ x9 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x16 ∧ G.Adj x6 x16 ∧ x16 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x17 ∧ G.Adj x6 x17)) ((Pr2_3 x17 ∧ G.Adj x6 x17 ∧ x17 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x0 ∧ G.Adj x13 x0)) ((Pr2_3 x0 ∧ G.Adj x13 x0 ∧ x0 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x6 ∧ G.Adj x13 x6)) ((Pr2_3 x13 ∧ G.Adj x13 x13)) ((Pr2_3 x14 ∧ G.Adj x13 x14)) ((Pr2_3 x7 ∧ G.Adj x13 x7)) ((Pr2_3 x7 ∧ G.Adj x13 x7 ∧ x7 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x8 ∧ G.Adj x13 x8)) ((Pr2_3 x8 ∧ G.Adj x13 x8 ∧ x8 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x9 ∧ G.Adj x13 x9)) ((Pr2_3 x9 ∧ G.Adj x13 x9 ∧ x9 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x16 ∧ G.Adj x13 x16 ∧ x16 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x17 ∧ G.Adj x13 x17)) ((Pr2_3 x17 ∧ G.Adj x13 x17 ∧ x17 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x0 ∧ G.Adj x15 x0)) ((Pr2_3 x0 ∧ G.Adj x15 x0 ∧ x0 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x6 ∧ G.Adj x15 x6)) ((Pr2_3 x14 ∧ G.Adj x15 x14)) ((Pr2_3 x15 ∧ G.Adj x15 x15)) ((Pr2_3 x7 ∧ G.Adj x15 x7)) ((Pr2_3 x7 ∧ G.Adj x15 x7 ∧ x7 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x8 ∧ G.Adj x15 x8)) ((Pr2_3 x8 ∧ G.Adj x15 x8 ∧ x8 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x9 ∧ G.Adj x15 x9)) ((Pr2_3 x9 ∧ G.Adj x15 x9 ∧ x9 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x16 ∧ G.Adj x15 x16 ∧ x16 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x17 ∧ G.Adj x15 x17)) ((Pr2_3 x17 ∧ G.Adj x15 x17 ∧ x17 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x0 ∧ G.Adj x7 x0)) ((Pr2_3 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x6 ∧ G.Adj x7 x6)) ((Pr2_3 x14 ∧ G.Adj x7 x14)) ((Pr2_3 x15 ∧ G.Adj x7 x15)) ((Pr2_3 x7 ∧ G.Adj x7 x7)) ((Pr2_3 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x8 ∧ G.Adj x7 x8)) ((Pr2_3 x8 ∧ G.Adj x7 x8 ∧ x8 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x9 ∧ G.Adj x7 x9)) ((Pr2_3 x9 ∧ G.Adj x7 x9 ∧ x9 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x16 ∧ G.Adj x7 x16 ∧ x16 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x17 ∧ G.Adj x7 x17)) ((Pr2_3 x17 ∧ G.Adj x7 x17 ∧ x17 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x0 ∧ G.Adj x8 x0)) ((Pr2_3 x0 ∧ G.Adj x8 x0 ∧ x0 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x6 ∧ G.Adj x8 x6)) ((Pr2_3 x14 ∧ G.Adj x8 x14)) ((Pr2_3 x15 ∧ G.Adj x8 x15)) ((Pr2_3 x7 ∧ G.Adj x8 x7)) ((Pr2_3 x7 ∧ G.Adj x8 x7 ∧ x7 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x8 ∧ G.Adj x8 x8)) ((Pr2_3 x8 ∧ G.Adj x8 x8 ∧ x8 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x9 ∧ G.Adj x8 x9)) ((Pr2_3 x9 ∧ G.Adj x8 x9 ∧ x9 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x16 ∧ G.Adj x8 x16 ∧ x16 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x17 ∧ G.Adj x8 x17)) ((Pr2_3 x17 ∧ G.Adj x8 x17 ∧ x17 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x0 ∧ G.Adj x9 x0)) ((Pr2_3 x0 ∧ G.Adj x9 x0 ∧ x0 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x6 ∧ G.Adj x9 x6)) ((Pr2_3 x14 ∧ G.Adj x9 x14)) ((Pr2_3 x15 ∧ G.Adj x9 x15)) ((Pr2_3 x7 ∧ G.Adj x9 x7)) ((Pr2_3 x7 ∧ G.Adj x9 x7 ∧ x7 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x8 ∧ G.Adj x9 x8)) ((Pr2_3 x8 ∧ G.Adj x9 x8 ∧ x8 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x9 ∧ G.Adj x9 x9)) ((Pr2_3 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x16 ∧ G.Adj x9 x16 ∧ x16 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x17 ∧ G.Adj x9 x17)) ((Pr2_3 x17 ∧ G.Adj x9 x17 ∧ x17 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x0 ∧ G.Adj x16 x0)) ((Pr2_3 x0 ∧ G.Adj x16 x0 ∧ x0 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x6 ∧ G.Adj x16 x6)) ((Pr2_3 x13 ∧ G.Adj x16 x13)) ((Pr2_3 x14 ∧ G.Adj x16 x14)) ((Pr2_3 x7 ∧ G.Adj x16 x7)) ((Pr2_3 x7 ∧ G.Adj x16 x7 ∧ x7 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x8 ∧ G.Adj x16 x8)) ((Pr2_3 x8 ∧ G.Adj x16 x8 ∧ x8 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x9 ∧ G.Adj x16 x9)) ((Pr2_3 x9 ∧ G.Adj x16 x9 ∧ x9 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x16 ∧ G.Adj x16 x16)) ((Pr2_3 x16 ∧ G.Adj x16 x16 ∧ x16 ∉ [x0,x6,x13,x14,x15])) ((Pr2_3 x17 ∧ G.Adj x16 x17)) ((Pr2_3 x17 ∧ G.Adj x16 x17 ∧ x17 ∉ [x0,x6,x13,x14,x15])) (Pr7_8 x3) (Pr7_8 x22) (Pr7_8 x23) (Pr7_8 x24) (Pr7_8 x25) ((Pr7_8 x3 ∧ G.Adj x3 x3)) ((Pr7_8 x3 ∧ G.Adj x3 x3 ∧ x3 ∉ [x3,x22,x23])) ((Pr7_8 x23 ∧ G.Adj x3 x23)) ((Pr7_8 x24 ∧ G.Adj x3 x24 ∧ x24 ∉ [x3,x22,x23])) ((Pr7_8 x25 ∧ G.Adj x3 x25)) ((Pr7_8 x25 ∧ G.Adj x3 x25 ∧ x25 ∉ [x3,x22,x23])) ((Pr7_8 x22 ∧ G.Adj x22 x22)) ((Pr7_8 x23 ∧ G.Adj x22 x23)) ((Pr7_8 x24 ∧ G.Adj x22 x24 ∧ x24 ∉ [x3,x22,x23])) ((Pr7_8 x25 ∧ G.Adj x22 x25)) ((Pr7_8 x25 ∧ G.Adj x22 x25 ∧ x25 ∉ [x3,x22,x23])) ((Pr7_8 x22 ∧ G.Adj x24 x22)) ((Pr7_8 x23 ∧ G.Adj x24 x23)) ((Pr7_8 x24 ∧ G.Adj x24 x24)) ((Pr7_8 x24 ∧ G.Adj x24 x24 ∧ x24 ∉ [x3,x22,x23])) ((Pr7_8 x25 ∧ G.Adj x24 x25)) ((Pr7_8 x25 ∧ G.Adj x24 x25 ∧ x25 ∉ [x3,x22,x23])) (Pr8_9 x3) (Pr8_9 x24) (Pr8_9 x25) (Pr8_9 x26) (Pr8_9 x27) ((Pr8_9 x3 ∧ G.Adj x3 x3)) ((Pr8_9 x3 ∧ G.Adj x3 x3 ∧ x3 ∉ [x3,x24,x25])) ((Pr8_9 x25 ∧ G.Adj x3 x25)) ((Pr8_9 x26 ∧ G.Adj x3 x26)) ((Pr8_9 x26 ∧ G.Adj x3 x26 ∧ x26 ∉ [x3,x24,x25])) ((Pr8_9 x27 ∧ G.Adj x3 x27)) ((Pr8_9 x27 ∧ G.Adj x3 x27 ∧ x27 ∉ [x3,x24,x25])) ((Pr8_9 x24 ∧ G.Adj x24 x24)) ((Pr8_9 x25 ∧ G.Adj x24 x25)) ((Pr8_9 x26 ∧ G.Adj x24 x26)) ((Pr8_9 x26 ∧ G.Adj x24 x26 ∧ x26 ∉ [x3,x24,x25])) ((Pr8_9 x27 ∧ G.Adj x24 x27)) ((Pr8_9 x27 ∧ G.Adj x24 x27 ∧ x27 ∉ [x3,x24,x25])) ((Pr8_9 x24 ∧ G.Adj x26 x24)) ((Pr8_9 x25 ∧ G.Adj x26 x25)) ((Pr8_9 x26 ∧ G.Adj x26 x26)) ((Pr8_9 x26 ∧ G.Adj x26 x26 ∧ x26 ∉ [x3,x24,x25])) ((Pr8_9 x27 ∧ G.Adj x26 x27)) ((Pr8_9 x27 ∧ G.Adj x26 x27 ∧ x27 ∉ [x3,x24,x25])) ((Pr8_9 x24 ∧ G.Adj x27 x24)) ((Pr8_9 x25 ∧ G.Adj x27 x25)) ((Pr8_9 x26 ∧ G.Adj x27 x26)) ((Pr8_9 x26 ∧ G.Adj x27 x26 ∧ x26 ∉ [x3,x24,x25])) ((Pr8_9 x27 ∧ G.Adj x27 x27)) ((Pr8_9 x27 ∧ G.Adj x27 x27 ∧ x27 ∉ [x3,x24,x25])) ((x3 ∉ [x7,x9] ∧ x3 ≠ x3 ∧ x3 ≠ x22)) ((x22 ∉ [x7,x9] ∧ x22 ≠ x3 ∧ x22 ≠ x22)) ((x23 ∉ [x7,x9] ∧ x23 ≠ x3 ∧ x23 ≠ x22)) ((x26 ∉ [x7,x9] ∧ x26 ≠ x3 ∧ x26 ≠ x22)) ((x27 ∉ [x7,x9] ∧ x27 ≠ x3 ∧ x27 ≠ x22)) ((x3 ∉ [x8,x9] ∧ x3 ≠ x3 ∧ x3 ≠ x25)) ((x24 ∉ [x8,x9] ∧ x24 ≠ x3 ∧ x24 ≠ x25)) ((x25 ∉ [x8,x9] ∧ x25 ≠ x3 ∧ x25 ≠ x25)) ((x26 ∉ [x8,x9] ∧ x26 ≠ x3 ∧ x26 ≠ x25)) ((x27 ∉ [x8,x9] ∧ x27 ≠ x3 ∧ x27 ≠ x25))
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
(combine
(fun z => n0_2 z)
(fun z => n0_3 z)))
(combine
(combine
(fun z => n0_4 z)
(fun z => n0_7 z))
(combine
(fun z => n0_9 z)
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(combine
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r0.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => n1_6 z)))))
(combine
(combine
(combine
(combine
(fun z => n1_7 z)
(fun z => n1_8 z))
(combine
(fun z => n1_9 z)
(fun z => n2_6 z)))
(combine
(combine
(fun z => n2_7 z)
(fun z => n2_8 z))
(combine
(fun z => n2_9 z)
(fun z => z (r2.edge 4 (of_decide_eq_true rfl))))))
(combine
(combine
(combine
(fun z => noMem ((r2.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r2.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r2.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r2.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => n3_6 z)
(fun z => n3_7 z))
(combine
(fun z => n3_8 z)
(fun z => n3_9 z))))))
(combine
(combine
(combine
(combine
(combine
(fun z => r3.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => noMem ((r3.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r3.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r3.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => noMem ((r3.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem ((r3.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => noMem ((r3.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(fun z => n4_6 z)
(fun z => n4_7 z))
(combine
(fun z => n4_8 z)
(fun z => n4_9 z)))
(combine
(combine
(fun z => r6.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r6.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => z (r6.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r6.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))))
(combine
(combine
(combine
(combine
(fun z => r7.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r7.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r7.edge 1 (of_decide_eq_true rfl)))
(fun z => r7.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => z (r7.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r7.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r7.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r7.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))))
(combine
(combine
(combine
(fun z => noMem ((r7.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r7.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r7.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r7.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(combine
(fun z => r8.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r8.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => z (r8.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r8.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r8.adj x7).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r8.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r8.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(combine
(fun z => noMem ((r8.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r8.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r8.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => r9.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(combine
(fun z => r9.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r9.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => z (r9.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r9.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(combine
(fun z => noMem ((r9.adj x7).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r9.adj x8).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r9.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r9.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r9.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r9.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => off1 z)
(fun z => off2 z)))
(combine
(combine
(fun z => z rfl)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => noMem (o2 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o2 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o2 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))))
(combine
(combine
(combine
(fun z => noMem (o3 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o6 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o6 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o7 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))
(combine
(combine
(fun z => noMem (o7 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o8 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o8 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o9 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))))
(combine
(combine
(combine
(combine
(fun z => noMem (o9 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => deny gr0_0.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => gr0_0.blockOne x1 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => gr0_0.blockOne x1 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => gr0_0.blockOne x2 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x2 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => gr0_0.blockOne x3 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x3 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => gr0_0.blockOne x4 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(combine
(fun z => deny gr7_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr7_7.blockOne x3 z.1 x22 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr7_7.blockOne x3 z.1 x23 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => gr7_7.blockOne x22 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr7_7.blockOne x23 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr7_7.blockOne x23 z.1 x22 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))
(combine
(combine
(fun z => deny gr8_8.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr8_8.blockOne x3 z.1 x24 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => gr8_8.blockOne x24 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => gr8_8.blockOne x25 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr8_8.blockOne x25 z.1 x24 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => deny gr9_9.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => gr9_9.blockOne x3 z.1 x26 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => gr9_9.blockOne x26 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr9_9.blockOne x27 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr9_9.blockOne x27 z.1 x26 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))))
(combine
(combine
(combine
(fun z => deny gr2_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2) allZ))))))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(combine
(fun z => gr2_3.block x0 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr2_3.block x6 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr2_3.block x13 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => gr2_3.outside x14 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm)))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr2_3.block x15 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr2_3.block x7 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr2_3.block x8 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => gr2_3.block x9 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => gr2_3.block x16 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => gr2_3.outside x17 z.1 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => deny gr7_8.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_8.block x3 z.1 x22 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_8.block x22 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(combine
(combine
(fun z => gr7_8.outside x23 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_8.block x24 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(combine
(combine
(fun z => gr7_8.outside x25 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => deny gr8_9.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => gr8_9.block x3 z.1 x24 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr8_9.block x24 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))
(fun z => gr8_9.outside x25 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm)))))
(combine
(fun z => gr8_9.outside x26 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr8_9.block x26 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ)))))
(combine
(fun z => gr8_9.outside x27 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr8_9.block x27 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ)))))
(combine
(fun z => deny ((r7.add r9.span).exit c (by simp) (by change 2 + 2 < n; omega) x3 x22) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(fun z => z.1.2.1 z.2)))
(combine
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(combine
(combine
(fun z => deny ((r8.add r9.span).exit c (by simp) (by change 2 + 2 < n; omega) x3 x25) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(fun z => z.1.2.1 z.2))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 z.2)))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.2.2 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.2.2 (z.2).symm))))))))))
end NineQuarters
