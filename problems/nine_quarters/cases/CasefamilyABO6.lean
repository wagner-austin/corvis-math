import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatfamilyABO6 (include_str "CasefamilyABO6.cnf") (include_str "CasefamilyABO6.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludefamilyABO6 (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Fin n)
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
    (n0_10 : x0 ≠ x10)
    (d1 : G.degree x1 = 6)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (a1_5 : G.Adj x1 x5)
    (n1_6 : x1 ≠ x6)
    (a1_6 : G.Adj x1 x6)
    (n1_7 : x1 ≠ x7)
    (a1_7 : G.Adj x1 x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (n1_10 : x1 ≠ x10)
    (d2 : G.degree x2 = 6)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_8 : x2 ≠ x8)
    (a2_8 : G.Adj x2 x8)
    (n2_9 : x2 ≠ x9)
    (n2_10 : x2 ≠ x10)
    (d3 : G.degree x3 = 5)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (n3_8 : x3 ≠ x8)
    (n3_9 : x3 ≠ x9)
    (n3_10 : x3 ≠ x10)
    (d4 : G.degree x4 = 6)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (n4_9 : x4 ≠ x9)
    (n4_10 : x4 ≠ x10)
    (d5 : G.degree x5 = 3)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (n5_9 : x5 ≠ x9)
    (n5_10 : x5 ≠ x10)
    (d6 : G.degree x6 = 3)
    (n6_7 : x6 ≠ x7)
    (n6_9 : x6 ≠ x9)
    (n6_10 : x6 ≠ x10)
    (d7 : G.degree x7 = 3)
    (n7_9 : x7 ≠ x9)
    (n7_10 : x7 ≠ x10)
    (d8 : G.degree x8 = 3)
    (n8_9 : x8 ≠ x9)
    (a8_9 : G.Adj x8 x9)
    (n8_10 : x8 ≠ x10)
    (a8_10 : G.Adj x8 x10)
    (d9 : G.degree x9 = 4)
    (n9_10 : x9 ≠ x10)
    (d10 : G.degree x10 = 5)
    (iso1 : ¬ G.Adj x1 x3)
    (iso2 : ¬ G.Adj x2 x3)
    (iso4 : ¬ G.Adj x3 x4)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4] [] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_2.symm,n2_3,n2_4,n1_3.symm,n2_3.symm,n3_4,n1_4.symm,n2_4.symm,n3_4.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x5,x6,x7] [x2,x3,x4] 2 d1 (by simp [n0_5,n0_6,n0_7,n0_5.symm,n5_6,n5_7,n0_6.symm,n5_6.symm,n6_7,n0_7.symm,n5_7.symm,n6_7.symm]) (by simp [n2_3,n2_4,n3_4]) (by simp [a0_1.symm,a1_5,a1_6,a1_7])
  obtain ⟨x11,l1t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x12,l1t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x1 [x0,x5,x6,x7,x11,x12] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x8] [x1,x3,x4] 4 d2 (by simp [n0_8,n0_8.symm]) (by simp [n1_3,n1_4,n3_4]) (by simp [a0_2.symm,a2_8])
  obtain ⟨x13,l2t0,rfl,len1x⟩ := lenS (k := 3) len0x
  obtain ⟨x14,l2t1,rfl,len2x⟩ := lenS (k := 2) len1x
  obtain ⟨x15,l2t2,rfl,len3x⟩ := lenS (k := 1) len2x
  obtain ⟨x16,l2t3,rfl,len4x⟩ := lenS (k := 0) len3x
  obtain rfl := len0 len4x
  change Row G x2 [x0,x8,x13,x14,x15,x16] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0] [x1,x2,x4] 4 d3 (by simp []) (by simp [n1_2,n1_4,n2_4]) (by simp [a0_3.symm])
  obtain ⟨x17,l3t0,rfl,len1x⟩ := lenS (k := 3) len0x
  obtain ⟨x18,l3t1,rfl,len2x⟩ := lenS (k := 2) len1x
  obtain ⟨x19,l3t2,rfl,len3x⟩ := lenS (k := 1) len2x
  obtain ⟨x20,l3t3,rfl,len4x⟩ := lenS (k := 0) len3x
  obtain rfl := len0 len4x
  change Row G x3 [x0,x17,x18,x19,x20] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3] 5 d4 (by simp []) (by simp [n1_2,n1_3,n2_3]) (by simp [a0_4.symm])
  obtain ⟨x21,l4t0,rfl,len1x⟩ := lenS (k := 4) len0x
  obtain ⟨x22,l4t1,rfl,len2x⟩ := lenS (k := 3) len1x
  obtain ⟨x23,l4t2,rfl,len3x⟩ := lenS (k := 2) len2x
  obtain ⟨x24,l4t3,rfl,len4x⟩ := lenS (k := 1) len3x
  obtain ⟨x25,l4t4,rfl,len5x⟩ := lenS (k := 0) len4x
  obtain rfl := len0 len5x
  change Row G x4 [x0,x21,x22,x23,x24,x25] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x1] [x0,x2,x3,x4] 2 d5 (by simp []) (by simp [n0_2,n0_3,n0_4,n2_3,n2_4,n3_4]) (by simp [a1_5.symm])
  obtain ⟨x26,l5t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x27,l5t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x5 [x1,x26,x27] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x1] [x0,x2,x3,x4] 2 d6 (by simp []) (by simp [n0_2,n0_3,n0_4,n2_3,n2_4,n3_4]) (by simp [a1_6.symm])
  obtain ⟨x28,l6t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x29,l6t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x6 [x1,x28,x29] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x1] [x0,x2,x3,x4] 2 d7 (by simp []) (by simp [n0_2,n0_3,n0_4,n2_3,n2_4,n3_4]) (by simp [a1_7.symm])
  obtain ⟨x30,l7t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x31,l7t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x7 [x1,x30,x31] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x2,x9,x10] [x0,x1,x3,x4] 0 d8 (by simp [n2_9,n2_10,n2_9.symm,n9_10,n2_10.symm,n9_10.symm]) (by simp [n0_1,n0_3,n0_4,n1_3,n1_4,n3_4]) (by simp [a2_8.symm,a8_9,a8_10])
  obtain rfl := len0 len0x
  change Row G x8 [x2,x9,x10] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x8] [x0,x1,x2,x3,x4] 3 d9 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n1_2,n1_3,n1_4,n2_3,n2_4,n3_4]) (by simp [a8_9.symm])
  obtain ⟨x32,l9t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x33,l9t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x34,l9t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x9 [x8,x32,x33,x34] at r9
  obtain ⟨l10,len0x,r10,o10⟩ := sortedRow x10 [x8] [x0,x1,x2,x3,x4] 4 d10 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n1_2,n1_3,n1_4,n2_3,n2_4,n3_4]) (by simp [a8_10.symm])
  obtain ⟨x35,l10t0,rfl,len1x⟩ := lenS (k := 3) len0x
  obtain ⟨x36,l10t1,rfl,len2x⟩ := lenS (k := 2) len1x
  obtain ⟨x37,l10t2,rfl,len3x⟩ := lenS (k := 1) len2x
  obtain ⟨x38,l10t3,rfl,len4x⟩ := lenS (k := 0) len3x
  obtain rfl := len0 len4x
  change Row G x10 [x8,x35,x36,x37,x38] at r10
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_5,gr1_5⟩ := r1.ringPair r5 hn c h (by omega)
  obtain ⟨Pr1_6,gr1_6⟩ := r1.ringPair r6 hn c h (by omega)
  obtain ⟨Pr1_7,gr1_7⟩ := r1.ringPair r7 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_8,gr2_8⟩ := r2.ringPair r8 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr8_9,gr8_9⟩ := r8.ringPair r9 hn c h (by omega)
  obtain ⟨Pr8_10,gr8_10⟩ := r8.ringPair r10 hn c h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ring hn h (by omega)
  obtain ⟨Pr10_10,gr10_10⟩ := r10.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_4,gr1_4⟩ := r1.ringPair r4 hn c h (by omega)
  obtain ⟨Pr2_4,gr2_4⟩ := r2.ringPair r4 hn c h (by omega)
  obtain ⟨Pr2_9,gr2_9⟩ := r2.ringPair r9 hn c h (by omega)
  obtain ⟨Pr2_10,gr2_10⟩ := r2.ringPair r10 hn c h (by omega)
  obtain ⟨Pr3_10,gr3_10⟩ := r3.ringPair r10 hn c h (by omega)
  obtain ⟨Pr4_9,gr4_9⟩ := r4.ringPair r9 hn c h (by omega)
  obtain ⟨Pr4_10,gr4_10⟩ := r4.ringPair r10 hn c h (by omega)
  obtain ⟨Pr5_6,gr5_6⟩ := r5.ringPair r6 hn c h (by omega)
  obtain ⟨Pr5_7,gr5_7⟩ := r5.ringPair r7 hn c h (by omega)
  obtain ⟨Pr6_7,gr6_7⟩ := r6.ringPair r7 hn c h (by omega)
  obtain ⟨Pr9_10,gr9_10⟩ := r9.ringPair r10 hn c h (by omega)
  have bad := unsatfamilyABO6 (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x7) (x1 = x2) (x1 = x4) (G.Adj x0 x2) (x2 = x4) (G.Adj x0 x4) (G.Adj x0 x0) (G.Adj x0 x5) (x1 = x5) (x2 = x5) (x3 = x5) (x4 = x5) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (G.Adj x0 x23) (x1 = x23) (x2 = x23) (x3 = x23) (x4 = x23) (G.Adj x0 x24) (x1 = x24) (x2 = x24) (x3 = x24) (x4 = x24) (G.Adj x0 x25) (x1 = x25) (x2 = x25) (x3 = x25) (x4 = x25) (x5 = x6) (x5 = x7) (x5 = x11) (x6 = x7) (x7 = x11) (G.Adj x1 x11) (G.Adj x1 x2) (x2 = x11) (x2 = x12) (G.Adj x1 x4) (x4 = x11) (x4 = x12) (G.Adj x1 x26) (x0 = x26) (x5 = x26) (x6 = x26) (x7 = x26) (x11 = x26) (x12 = x26) (G.Adj x1 x27) (x0 = x27) (x5 = x27) (x6 = x27) (x7 = x27) (x11 = x27) (x12 = x27) (G.Adj x1 x29) (x0 = x29) (x5 = x29) (x6 = x29) (x7 = x29) (x11 = x29) (x12 = x29) (G.Adj x1 x30) (x0 = x30) (x5 = x30) (x6 = x30) (x7 = x30) (x11 = x30) (x12 = x30) (G.Adj x1 x31) (x0 = x31) (x5 = x31) (x6 = x31) (x7 = x31) (x11 = x31) (x12 = x31) (G.Adj x4 x23) (G.Adj x4 x24) (G.Adj x4 x25) (x1 = x21) (x1 = x22) (G.Adj x2 x4) (x2 = x21) (x2 = x22) (G.Adj x4 x5) (x5 = x21) (x5 = x22) (x5 = x23) (x5 = x24) (x5 = x25) (G.Adj x4 x6) (x6 = x21) (x6 = x22) (x6 = x23) (x6 = x24) (x6 = x25) (G.Adj x4 x7) (x7 = x21) (x7 = x22) (x7 = x23) (x7 = x24) (x7 = x25) (x1 = x26) (G.Adj x5 x26) (x26 = x27) (G.Adj x5 x27) (x4 = x26) (x4 = x27) (G.Adj x5 x6) (G.Adj x5 x7) (G.Adj x5 x11) (x1 = x11) (G.Adj x5 x23) (x23 = x26) (x23 = x27) (G.Adj x5 x24) (x24 = x26) (x24 = x27) (G.Adj x5 x25) (x25 = x26) (x25 = x27) (G.Adj x5 x28) (x1 = x28) (x26 = x28) (x27 = x28) (G.Adj x6 x28) (G.Adj x6 x29) (x5 = x28) (G.Adj x6 x7) (x7 = x28) (G.Adj x6 x23) (x23 = x28) (x23 = x29) (G.Adj x6 x24) (x24 = x28) (x24 = x29) (G.Adj x6 x25) (x25 = x28) (x25 = x29) (G.Adj x6 x31) (x1 = x31) (x28 = x31) (x29 = x31) (G.Adj x7 x30) (x30 = x31) (G.Adj x7 x31) (G.Adj x7 x11) (G.Adj x7 x23) (x23 = x30) (x23 = x31) (G.Adj x7 x24) (x24 = x30) (x24 = x31) (G.Adj x7 x25) (x25 = x30) (x25 = x31) (G.Adj x7 x26) (x26 = x30) (x26 = x31) (G.Adj x7 x28) (x28 = x30) (G.Adj x1 x3) (G.Adj x2 x3) (G.Adj x3 x4) (x0 = x0) (G.Adj x0 x11) (x11 = x23) (x11 = x24) (x11 = x25) (x1 = x1) (G.Adj x1 x1) (x3 = x11) (x3 = x26) (G.Adj x1 x28) (x3 = x28) (x3 = x30) (x2 = x2) (G.Adj x2 x2) (G.Adj x2 x11) (x2 = x27) (x2 = x29) (x2 = x31) (x2 = x26) (x2 = x28) (x2 = x30) (x3 = x3) (G.Adj x3 x3) (G.Adj x3 x31) (x4 = x31) (x4 = x4) (G.Adj x4 x4) (x12 = x23) (x12 = x24) (x12 = x25) (x4 = x29) (x4 = x30) (x5 = x5) (G.Adj x5 x5) (G.Adj x5 x30) (x6 = x6) (G.Adj x6 x6) (x6 = x28) (x0 = x28) (x7 = x7) (G.Adj x7 x7) (x11 = x11) (x11 = x22) (G.Adj x11 x11) (G.Adj x11 x22) (x22 = x22) (G.Adj x22 x22) (x23 = x23) (G.Adj x23 x23) (G.Adj x23 x24) (G.Adj x23 x25) (x24 = x24) (G.Adj x24 x24) (G.Adj x24 x25) (x25 = x25) (G.Adj x25 x25) (x26 = x26) (G.Adj x26 x26) (G.Adj x26 x27) (G.Adj x26 x28) (x27 = x27) (G.Adj x27 x27) (x28 = x28) (G.Adj x28 x28) (G.Adj x28 x29) (x29 = x29) (G.Adj x29 x29) (x30 = x30) (G.Adj x30 x30) (G.Adj x30 x31) (x31 = x31) (G.Adj x31 x31) (Pr0_0 x1) (Pr0_0 x2) (Pr0_0 x3) (Pr0_0 x4) ((Pr0_0 x1 ∧ G.Adj x1 x1)) ((Pr0_0 x2 ∧ G.Adj x1 x2)) ((Pr0_0 x3 ∧ G.Adj x1 x3)) ((Pr0_0 x4 ∧ G.Adj x1 x4)) ((Pr0_0 x1 ∧ G.Adj x2 x1)) ((Pr0_0 x2 ∧ G.Adj x2 x2)) ((Pr0_0 x3 ∧ G.Adj x2 x3)) ((Pr0_0 x4 ∧ G.Adj x2 x4)) ((Pr0_0 x2 ∧ G.Adj x3 x2)) ((Pr0_0 x3 ∧ G.Adj x3 x3)) ((Pr0_0 x4 ∧ G.Adj x3 x4)) ((Pr0_0 x1 ∧ G.Adj x4 x1)) ((Pr0_0 x2 ∧ G.Adj x4 x2)) ((Pr0_0 x3 ∧ G.Adj x4 x3)) ((Pr0_0 x4 ∧ G.Adj x4 x4)) (Pr5_5 x1) (Pr5_5 x26) (Pr5_5 x27) ((Pr5_5 x1 ∧ G.Adj x1 x1)) ((Pr5_5 x27 ∧ G.Adj x1 x27)) ((Pr5_5 x1 ∧ G.Adj x26 x1)) ((Pr5_5 x26 ∧ G.Adj x26 x26)) ((Pr5_5 x27 ∧ G.Adj x26 x27)) ((Pr5_5 x1 ∧ G.Adj x27 x1)) ((Pr5_5 x26 ∧ G.Adj x27 x26)) ((Pr5_5 x27 ∧ G.Adj x27 x27)) (Pr6_6 x1) (Pr6_6 x28) (Pr6_6 x29) ((Pr6_6 x1 ∧ G.Adj x1 x1)) ((Pr6_6 x29 ∧ G.Adj x1 x29)) ((Pr6_6 x1 ∧ G.Adj x28 x1)) ((Pr6_6 x28 ∧ G.Adj x28 x28)) ((Pr6_6 x29 ∧ G.Adj x28 x29)) ((Pr6_6 x1 ∧ G.Adj x29 x1)) ((Pr6_6 x28 ∧ G.Adj x29 x28)) ((Pr6_6 x29 ∧ G.Adj x29 x29)) (Pr7_7 x1) (Pr7_7 x30) (Pr7_7 x31) ((Pr7_7 x1 ∧ G.Adj x1 x1)) ((Pr7_7 x30 ∧ G.Adj x1 x30)) ((Pr7_7 x31 ∧ G.Adj x1 x31)) ((Pr7_7 x1 ∧ G.Adj x30 x1)) ((Pr7_7 x30 ∧ G.Adj x30 x30)) ((Pr7_7 x31 ∧ G.Adj x30 x31)) ((Pr7_7 x1 ∧ G.Adj x31 x1)) ((Pr7_7 x30 ∧ G.Adj x31 x30)) ((Pr7_7 x31 ∧ G.Adj x31 x31)) (Pr1_4 x0) (Pr1_4 x5) (Pr1_4 x6) (Pr1_4 x7) (Pr1_4 x11) (Pr1_4 x12) (Pr1_4 x21) (Pr1_4 x22) (Pr1_4 x23) (Pr1_4 x24) (Pr1_4 x25) ((Pr1_4 x0 ∧ G.Adj x0 x0)) ((Pr1_4 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x5 ∧ G.Adj x0 x5)) ((Pr1_4 x6 ∧ G.Adj x0 x6)) ((Pr1_4 x7 ∧ G.Adj x0 x7)) ((Pr1_4 x12 ∧ G.Adj x0 x12)) ((Pr1_4 x21 ∧ G.Adj x0 x21)) ((Pr1_4 x21 ∧ G.Adj x0 x21 ∧ x21 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x22 ∧ G.Adj x0 x22 ∧ x22 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x23 ∧ G.Adj x0 x23)) ((Pr1_4 x23 ∧ G.Adj x0 x23 ∧ x23 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x24 ∧ G.Adj x0 x24)) ((Pr1_4 x24 ∧ G.Adj x0 x24 ∧ x24 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x25 ∧ G.Adj x0 x25)) ((Pr1_4 x25 ∧ G.Adj x0 x25 ∧ x25 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x0 ∧ G.Adj x5 x0)) ((Pr1_4 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x5 ∧ G.Adj x5 x5)) ((Pr1_4 x6 ∧ G.Adj x5 x6)) ((Pr1_4 x7 ∧ G.Adj x5 x7)) ((Pr1_4 x11 ∧ G.Adj x5 x11)) ((Pr1_4 x12 ∧ G.Adj x5 x12)) ((Pr1_4 x21 ∧ G.Adj x5 x21)) ((Pr1_4 x21 ∧ G.Adj x5 x21 ∧ x21 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x22 ∧ G.Adj x5 x22 ∧ x22 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x23 ∧ G.Adj x5 x23)) ((Pr1_4 x23 ∧ G.Adj x5 x23 ∧ x23 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x24 ∧ G.Adj x5 x24)) ((Pr1_4 x24 ∧ G.Adj x5 x24 ∧ x24 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x25 ∧ G.Adj x5 x25)) ((Pr1_4 x25 ∧ G.Adj x5 x25 ∧ x25 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x0 ∧ G.Adj x6 x0)) ((Pr1_4 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x5 ∧ G.Adj x6 x5)) ((Pr1_4 x6 ∧ G.Adj x6 x6)) ((Pr1_4 x7 ∧ G.Adj x6 x7)) ((Pr1_4 x12 ∧ G.Adj x6 x12)) ((Pr1_4 x21 ∧ G.Adj x6 x21)) ((Pr1_4 x21 ∧ G.Adj x6 x21 ∧ x21 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x22 ∧ G.Adj x6 x22 ∧ x22 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x23 ∧ G.Adj x6 x23)) ((Pr1_4 x23 ∧ G.Adj x6 x23 ∧ x23 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x24 ∧ G.Adj x6 x24)) ((Pr1_4 x24 ∧ G.Adj x6 x24 ∧ x24 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x25 ∧ G.Adj x6 x25)) ((Pr1_4 x25 ∧ G.Adj x6 x25 ∧ x25 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x0 ∧ G.Adj x7 x0)) ((Pr1_4 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x5 ∧ G.Adj x7 x5)) ((Pr1_4 x6 ∧ G.Adj x7 x6)) ((Pr1_4 x7 ∧ G.Adj x7 x7)) ((Pr1_4 x11 ∧ G.Adj x7 x11)) ((Pr1_4 x12 ∧ G.Adj x7 x12)) ((Pr1_4 x21 ∧ G.Adj x7 x21)) ((Pr1_4 x21 ∧ G.Adj x7 x21 ∧ x21 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x22 ∧ G.Adj x7 x22 ∧ x22 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x23 ∧ G.Adj x7 x23)) ((Pr1_4 x23 ∧ G.Adj x7 x23 ∧ x23 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x24 ∧ G.Adj x7 x24)) ((Pr1_4 x24 ∧ G.Adj x7 x24 ∧ x24 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x25 ∧ G.Adj x7 x25)) ((Pr1_4 x25 ∧ G.Adj x7 x25 ∧ x25 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x0 ∧ G.Adj x11 x0)) ((Pr1_4 x0 ∧ G.Adj x11 x0 ∧ x0 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x5 ∧ G.Adj x11 x5)) ((Pr1_4 x6 ∧ G.Adj x11 x6)) ((Pr1_4 x7 ∧ G.Adj x11 x7)) ((Pr1_4 x11 ∧ G.Adj x11 x11)) ((Pr1_4 x12 ∧ G.Adj x11 x12)) ((Pr1_4 x21 ∧ G.Adj x11 x21)) ((Pr1_4 x21 ∧ G.Adj x11 x21 ∧ x21 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x22 ∧ G.Adj x11 x22 ∧ x22 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x23 ∧ G.Adj x11 x23 ∧ x23 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x24 ∧ G.Adj x11 x24)) ((Pr1_4 x24 ∧ G.Adj x11 x24 ∧ x24 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x25 ∧ G.Adj x11 x25 ∧ x25 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x0 ∧ G.Adj x22 x0)) ((Pr1_4 x0 ∧ G.Adj x22 x0 ∧ x0 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x5 ∧ G.Adj x22 x5)) ((Pr1_4 x6 ∧ G.Adj x22 x6)) ((Pr1_4 x7 ∧ G.Adj x22 x7)) ((Pr1_4 x11 ∧ G.Adj x22 x11)) ((Pr1_4 x12 ∧ G.Adj x22 x12)) ((Pr1_4 x21 ∧ G.Adj x22 x21)) ((Pr1_4 x21 ∧ G.Adj x22 x21 ∧ x21 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x22 ∧ G.Adj x22 x22)) ((Pr1_4 x22 ∧ G.Adj x22 x22 ∧ x22 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x23 ∧ G.Adj x22 x23 ∧ x23 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x24 ∧ G.Adj x22 x24)) ((Pr1_4 x24 ∧ G.Adj x22 x24 ∧ x24 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x25 ∧ G.Adj x22 x25 ∧ x25 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x0 ∧ G.Adj x23 x0)) ((Pr1_4 x0 ∧ G.Adj x23 x0 ∧ x0 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x5 ∧ G.Adj x23 x5)) ((Pr1_4 x6 ∧ G.Adj x23 x6)) ((Pr1_4 x7 ∧ G.Adj x23 x7)) ((Pr1_4 x12 ∧ G.Adj x23 x12)) ((Pr1_4 x21 ∧ G.Adj x23 x21)) ((Pr1_4 x21 ∧ G.Adj x23 x21 ∧ x21 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x22 ∧ G.Adj x23 x22 ∧ x22 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x23 ∧ G.Adj x23 x23)) ((Pr1_4 x23 ∧ G.Adj x23 x23 ∧ x23 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x24 ∧ G.Adj x23 x24)) ((Pr1_4 x24 ∧ G.Adj x23 x24 ∧ x24 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x25 ∧ G.Adj x23 x25 ∧ x25 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x0 ∧ G.Adj x24 x0)) ((Pr1_4 x0 ∧ G.Adj x24 x0 ∧ x0 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x5 ∧ G.Adj x24 x5)) ((Pr1_4 x6 ∧ G.Adj x24 x6)) ((Pr1_4 x7 ∧ G.Adj x24 x7)) ((Pr1_4 x12 ∧ G.Adj x24 x12)) ((Pr1_4 x21 ∧ G.Adj x24 x21)) ((Pr1_4 x21 ∧ G.Adj x24 x21 ∧ x21 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x22 ∧ G.Adj x24 x22 ∧ x22 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x23 ∧ G.Adj x24 x23)) ((Pr1_4 x23 ∧ G.Adj x24 x23 ∧ x23 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x24 ∧ G.Adj x24 x24)) ((Pr1_4 x24 ∧ G.Adj x24 x24 ∧ x24 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x25 ∧ G.Adj x24 x25)) ((Pr1_4 x25 ∧ G.Adj x24 x25 ∧ x25 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x0 ∧ G.Adj x25 x0)) ((Pr1_4 x0 ∧ G.Adj x25 x0 ∧ x0 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x5 ∧ G.Adj x25 x5)) ((Pr1_4 x6 ∧ G.Adj x25 x6)) ((Pr1_4 x7 ∧ G.Adj x25 x7)) ((Pr1_4 x12 ∧ G.Adj x25 x12)) ((Pr1_4 x21 ∧ G.Adj x25 x21)) ((Pr1_4 x21 ∧ G.Adj x25 x21 ∧ x21 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x22 ∧ G.Adj x25 x22 ∧ x22 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x23 ∧ G.Adj x25 x23)) ((Pr1_4 x23 ∧ G.Adj x25 x23 ∧ x23 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x24 ∧ G.Adj x25 x24)) ((Pr1_4 x24 ∧ G.Adj x25 x24 ∧ x24 ∉ [x0,x5,x6,x7,x11,x12])) ((Pr1_4 x25 ∧ G.Adj x25 x25)) ((Pr1_4 x25 ∧ G.Adj x25 x25 ∧ x25 ∉ [x0,x5,x6,x7,x11,x12])) (Pr5_6 x1) (Pr5_6 x26) (Pr5_6 x27) (Pr5_6 x28) (Pr5_6 x29) ((Pr5_6 x1 ∧ G.Adj x1 x1)) ((Pr5_6 x1 ∧ G.Adj x1 x1 ∧ x1 ∉ [x1,x26,x27])) ((Pr5_6 x27 ∧ G.Adj x1 x27)) ((Pr5_6 x28 ∧ G.Adj x1 x28 ∧ x28 ∉ [x1,x26,x27])) ((Pr5_6 x29 ∧ G.Adj x1 x29)) ((Pr5_6 x29 ∧ G.Adj x1 x29 ∧ x29 ∉ [x1,x26,x27])) ((Pr5_6 x26 ∧ G.Adj x26 x26)) ((Pr5_6 x27 ∧ G.Adj x26 x27)) ((Pr5_6 x28 ∧ G.Adj x26 x28 ∧ x28 ∉ [x1,x26,x27])) ((Pr5_6 x29 ∧ G.Adj x26 x29)) ((Pr5_6 x29 ∧ G.Adj x26 x29 ∧ x29 ∉ [x1,x26,x27])) ((Pr5_6 x26 ∧ G.Adj x28 x26)) ((Pr5_6 x27 ∧ G.Adj x28 x27)) ((Pr5_6 x28 ∧ G.Adj x28 x28)) ((Pr5_6 x28 ∧ G.Adj x28 x28 ∧ x28 ∉ [x1,x26,x27])) ((Pr5_6 x29 ∧ G.Adj x28 x29)) ((Pr5_6 x29 ∧ G.Adj x28 x29 ∧ x29 ∉ [x1,x26,x27])) ((x1 ∉ [x5,x6] ∧ x1 ≠ x1 ∧ x1 ≠ x27)) ((x26 ∉ [x5,x6] ∧ x26 ≠ x1 ∧ x26 ≠ x27)) ((x27 ∉ [x5,x6] ∧ x27 ≠ x1 ∧ x27 ≠ x27)) ((x28 ∉ [x5,x6] ∧ x28 ≠ x1 ∧ x28 ≠ x27)) ((x29 ∉ [x5,x6] ∧ x29 ≠ x1 ∧ x29 ≠ x27)) ((x1 ∉ [x5,x7] ∧ x1 ≠ x1 ∧ x1 ≠ x26)) ((x26 ∉ [x5,x7] ∧ x26 ≠ x1 ∧ x26 ≠ x26)) ((x27 ∉ [x5,x7] ∧ x27 ≠ x1 ∧ x27 ≠ x26)) ((x30 ∉ [x5,x7] ∧ x30 ≠ x1 ∧ x30 ≠ x26)) ((x31 ∉ [x5,x7] ∧ x31 ≠ x1 ∧ x31 ≠ x26)) ((x1 ∉ [x6,x7] ∧ x1 ≠ x1 ∧ x1 ≠ x28)) ((x28 ∉ [x6,x7] ∧ x28 ≠ x1 ∧ x28 ≠ x28)) ((x29 ∉ [x6,x7] ∧ x29 ≠ x1 ∧ x29 ≠ x28)) ((x30 ∉ [x6,x7] ∧ x30 ≠ x1 ∧ x30 ≠ x28)) ((x31 ∉ [x6,x7] ∧ x31 ≠ x1 ∧ x31 ≠ x28))
  refine (?_ : ¬ _) bad
  exact (combine
(combine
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
(fun z => n0_4 z)))
(combine
(combine
(fun z => n0_5 z)
(fun z => n0_6 z))
(combine
(fun z => n0_7 z)
(combine
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => z (r0.edge 1 (of_decide_eq_true rfl)))
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r0.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r0.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r0.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => n1_5 z))
(combine
(fun z => n1_6 z)
(fun z => n1_7 z)))
(combine
(combine
(fun z => r1.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r1.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r1.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => z (r1.edge 4 (of_decide_eq_true rfl)))
(fun z => noMem ((r1.adj x2).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r1.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r1.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))))
(combine
(combine
(fun z => noMem ((r1.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => noMem ((r1.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem ((r1.adj x30).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r1.adj x31).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => n2_5 z)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => n2_6 z)
(fun z => n2_7 z))
(combine
(fun z => n3_5 z)
(fun z => n3_6 z)))
(combine
(combine
(fun z => n3_7 z)
(fun z => n4_5 z))
(combine
(fun z => n4_6 z)
(combine
(fun z => n4_7 z)
(fun z => z (r4.edge 3 (of_decide_eq_true rfl)))))))
(combine
(combine
(combine
(fun z => z (r4.edge 4 (of_decide_eq_true rfl)))
(fun z => z (r4.edge 5 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r4.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r4.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r4.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r4.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r4.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => r5.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r5.edge 1 (of_decide_eq_true rfl))))))))
(combine
(combine
(combine
(combine
(fun z => r5.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r5.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r5.adj x4).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r5.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(combine
(fun z => noMem ((r5.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r5.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r5.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r5.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r5.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => noMem ((r5.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => r6.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r6.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => z (r6.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r6.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r6.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r6.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r6.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r6.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r6.adj x31).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => r7.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r7.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => r7.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r7.edge 2 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => noMem ((r7.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r7.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r7.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r7.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r7.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => noMem ((r7.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r7.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r7.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => iso1 z)))
(combine
(combine
(fun z => iso2 z)
(fun z => iso4 z))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))))
(combine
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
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
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => noMem (o1 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o1 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o4 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(combine
(fun z => noMem (o4 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o4 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o4 2 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o4 2 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o4 3 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))))
(combine
(combine
(combine
(combine
(fun z => noMem (o4 3 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o5 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o5 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o6 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))
(combine
(combine
(fun z => noMem (o6 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o7 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o7 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => deny gr0_0.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => gr0_0.blockOne x1 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr0_0.blockOne x1 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x1 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => gr0_0.blockOne x2 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x2 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr0_0.blockOne x3 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr0_0.blockOne x4 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x4 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => deny gr5_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr5_5.blockOne x1 z.1 x26 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => gr5_5.blockOne x26 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr5_5.blockOne x26 z.1 x27 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr5_5.blockOne x27 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr5_5.blockOne x27 z.1 x26 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))))
(combine
(combine
(fun z => deny gr6_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x1 z.1 x28 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => gr6_6.blockOne x28 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr6_6.blockOne x28 z.1 x29 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x29 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr6_6.blockOne x29 z.1 x28 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny gr7_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => gr7_7.blockOne x1 z.1 x30 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))))))
(combine
(combine
(combine
(combine
(fun z => gr7_7.blockOne x1 z.1 x31 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => gr7_7.blockOne x30 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr7_7.blockOne x30 z.1 x31 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr7_7.blockOne x31 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr7_7.blockOne x31 z.1 x30 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => deny gr1_4.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => gr1_4.block x0 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr1_4.block x5 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
(fun z => gr1_4.block x5 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))))))
(combine
(combine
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr1_4.block x6 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr1_4.block x7 z.1 x5 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => gr1_4.block x7 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => gr1_4.block x11 z.1 x23 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => gr1_4.block x11 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(fun z => gr1_4.block x11 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(fun z => gr1_4.outside x12 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm)))))
(combine
(fun z => gr1_4.outside x21 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr1_4.block x22 z.1 x23 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => gr1_4.block x22 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => gr1_4.block x22 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => gr1_4.block x23 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr1_4.block x24 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr1_4.block x25 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => deny gr5_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr5_6.block x1 z.1 x26 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr5_6.block x26 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))
(fun z => gr5_6.outside x27 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr5_6.block x28 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))
(combine
(fun z => gr5_6.outside x29 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => deny ((r5.add r6.span).exit c (by simp) (by change 2 + 2 < n; omega) x1 x27) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.2.2 (z.2).symm)))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => deny ((r5.add r7.span).exit c (by simp) (by change 2 + 2 < n; omega) x1 x26) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(fun z => z.1.2.1 z.2)
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => deny ((r6.add r7.span).exit c (by simp) (by change 2 + 2 < n; omega) x1 x28) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.2.2 z.2))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.2.2 (z.2).symm)))))))))))
end NineQuarters
