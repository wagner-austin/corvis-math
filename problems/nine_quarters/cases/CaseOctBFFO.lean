import problems.nine_quarters.RingEight
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatOctBFFO (include_str "CaseOctBFFO.cnf") (include_str "CaseOctBFFO.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeOctBFFO (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Fin n)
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
    (n0_6 : x0 ≠ x6)
    (n0_7 : x0 ≠ x7)
    (n0_8 : x0 ≠ x8)
    (n0_9 : x0 ≠ x9)
    (n0_10 : x0 ≠ x10)
    (d1 : G.degree x1 = 3)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (a1_5 : G.Adj x1 x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (n1_10 : x1 ≠ x10)
    (d2 : G.degree x2 = 3)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_7 : x2 ≠ x7)
    (a2_7 : G.Adj x2 x7)
    (n2_8 : x2 ≠ x8)
    (a2_8 : G.Adj x2 x8)
    (n2_9 : x2 ≠ x9)
    (n2_10 : x2 ≠ x10)
    (d3 : G.degree x3 = 3)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_7 : x3 ≠ x7)
    (n3_8 : x3 ≠ x8)
    (n3_9 : x3 ≠ x9)
    (a3_9 : G.Adj x3 x9)
    (n3_10 : x3 ≠ x10)
    (a3_10 : G.Adj x3 x10)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (n4_9 : x4 ≠ x9)
    (n4_10 : x4 ≠ x10)
    (d5 : G.degree x5 = 5)
    (n5_6 : x5 ≠ x6)
    (a5_6 : G.Adj x5 x6)
    (n5_7 : x5 ≠ x7)
    (n5_8 : x5 ≠ x8)
    (n5_9 : x5 ≠ x9)
    (n5_10 : x5 ≠ x10)
    (d6 : G.degree x6 = 3)
    (n6_7 : x6 ≠ x7)
    (n6_8 : x6 ≠ x8)
    (n6_9 : x6 ≠ x9)
    (n6_10 : x6 ≠ x10)
    (d7 : G.degree x7 = 4)
    (n7_8 : x7 ≠ x8)
    (n7_10 : x7 ≠ x10)
    (d8 : G.degree x8 = 7)
    (n8_9 : x8 ≠ x9)
    (d9 : G.degree x9 = 4)
    (n9_10 : x9 ≠ x10)
    (d10 : G.degree x10 = 7)
    (nt4 : ∀ t, G.Adj x4 t → G.degree t ≠ 3)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4] [] 4 d0 (by simp [n1_2,n1_3,n1_4,n1_2.symm,n2_3,n2_4,n1_3.symm,n2_3.symm,n3_4,n1_4.symm,n2_4.symm,n3_4.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4])
  obtain ⟨x11,l0t0,rfl,len1x⟩ := lenS (k := 3) len0x
  obtain ⟨x12,l0t1,rfl,len2x⟩ := lenS (k := 2) len1x
  obtain ⟨x13,l0t2,rfl,len3x⟩ := lenS (k := 1) len2x
  obtain ⟨x14,l0t3,rfl,len4x⟩ := lenS (k := 0) len3x
  obtain rfl := len0 len4x
  change Row G x0 [x1,x2,x3,x4,x11,x12,x13,x14] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x5] [x2,x3,x4] 1 d1 (by simp [n0_5,n0_5.symm]) (by simp [n2_3,n2_4,n3_4]) (by simp [a0_1.symm,a1_5])
  obtain ⟨x15,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x5,x15] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x7,x8] [x1,x3,x4] 0 d2 (by simp [n0_7,n0_8,n0_7.symm,n7_8,n0_8.symm,n7_8.symm]) (by simp [n1_3,n1_4,n3_4]) (by simp [a0_2.symm,a2_7,a2_8])
  obtain rfl := len0 len0x
  change Row G x2 [x0,x7,x8] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x9,x10] [x1,x2,x4] 0 d3 (by simp [n0_9,n0_10,n0_9.symm,n9_10,n0_10.symm,n9_10.symm]) (by simp [n1_2,n1_4,n2_4]) (by simp [a0_3.symm,a3_9,a3_10])
  obtain rfl := len0 len0x
  change Row G x3 [x0,x9,x10] at r3
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x1,x6] [x0,x2,x3,x4] 3 d5 (by simp [n1_6,n1_6.symm]) (by simp [n0_2,n0_3,n0_4,n2_3,n2_4,n3_4]) (by simp [a1_5.symm,a5_6])
  obtain ⟨x16,l5t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x17,l5t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x18,l5t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x5 [x1,x6,x16,x17,x18] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x5] [x0,x1,x2,x3,x4] 2 d6 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n1_2,n1_3,n1_4,n2_3,n2_4,n3_4]) (by simp [a5_6.symm])
  obtain ⟨x19,l6t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x20,l6t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x6 [x5,x19,x20] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x2] [x0,x1,x3,x4] 3 d7 (by simp []) (by simp [n0_1,n0_3,n0_4,n1_3,n1_4,n3_4]) (by simp [a2_7.symm])
  obtain ⟨x21,l7t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x22,l7t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x23,l7t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x7 [x2,x21,x22,x23] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x2] [x0,x1,x3,x4] 6 d8 (by simp []) (by simp [n0_1,n0_3,n0_4,n1_3,n1_4,n3_4]) (by simp [a2_8.symm])
  obtain ⟨x24,l8t0,rfl,len1x⟩ := lenS (k := 5) len0x
  obtain ⟨x25,l8t1,rfl,len2x⟩ := lenS (k := 4) len1x
  obtain ⟨x26,l8t2,rfl,len3x⟩ := lenS (k := 3) len2x
  obtain ⟨x27,l8t3,rfl,len4x⟩ := lenS (k := 2) len3x
  obtain ⟨x28,l8t4,rfl,len5x⟩ := lenS (k := 1) len4x
  obtain ⟨x29,l8t5,rfl,len6x⟩ := lenS (k := 0) len5x
  obtain rfl := len0 len6x
  change Row G x8 [x2,x24,x25,x26,x27,x28,x29] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x3] [x0,x1,x2,x4] 3 d9 (by simp []) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a3_9.symm])
  obtain ⟨x30,l9t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x31,l9t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x32,l9t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x9 [x3,x30,x31,x32] at r9
  obtain ⟨l10,len0x,r10,o10⟩ := sortedRow x10 [x3] [x0,x1,x2,x4] 6 d10 (by simp []) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a3_10.symm])
  obtain ⟨x33,l10t0,rfl,len1x⟩ := lenS (k := 5) len0x
  obtain ⟨x34,l10t1,rfl,len2x⟩ := lenS (k := 4) len1x
  obtain ⟨x35,l10t2,rfl,len3x⟩ := lenS (k := 3) len2x
  obtain ⟨x36,l10t3,rfl,len4x⟩ := lenS (k := 2) len3x
  obtain ⟨x37,l10t4,rfl,len5x⟩ := lenS (k := 1) len4x
  obtain ⟨x38,l10t5,rfl,len6x⟩ := lenS (k := 0) len5x
  obtain rfl := len0 len6x
  change Row G x10 [x3,x33,x34,x35,x36,x37,x38] at r10
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ringEight hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ringEight hn h (by omega)
  obtain ⟨Pr1_5,gr1_5⟩ := r1.ringPair r5 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ringEight hn h (by omega)
  obtain ⟨Pr2_7,gr2_7⟩ := r2.ringPair r7 hn c h (by omega)
  obtain ⟨Pr2_8,gr2_8⟩ := r2.ringPair r8 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ringEight hn h (by omega)
  obtain ⟨Pr3_9,gr3_9⟩ := r3.ringPair r9 hn c h (by omega)
  obtain ⟨Pr3_10,gr3_10⟩ := r3.ringPair r10 hn c h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ringEight hn h (by omega)
  obtain ⟨Pr5_6,gr5_6⟩ := r5.ringPair r6 hn c h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ringEight hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ringEight hn h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ringEight hn h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ringEight hn h (by omega)
  obtain ⟨Pr10_10,gr10_10⟩ := r10.ringEight hn h (by omega)
  obtain ⟨Pr0_6,gr0_6⟩ := r0.ringPair r6 hn c h (by omega)
  obtain ⟨Pr0_7,gr0_7⟩ := r0.ringPair r7 hn c h (by omega)
  obtain ⟨Pr0_9,gr0_9⟩ := r0.ringPair r9 hn c h (by omega)
  obtain ⟨Pr1_6,gr1_6⟩ := r1.ringPair r6 hn c h (by omega)
  obtain ⟨Pr2_9,gr2_9⟩ := r2.ringPair r9 hn c h (by omega)
  obtain ⟨Pr2_10,gr2_10⟩ := r2.ringPair r10 hn c h (by omega)
  obtain ⟨Pr3_7,gr3_7⟩ := r3.ringPair r7 hn c h (by omega)
  obtain ⟨Pr3_8,gr3_8⟩ := r3.ringPair r8 hn c h (by omega)
  obtain ⟨Pr5_8,gr5_8⟩ := r5.ringPair r8 hn c h (by omega)
  obtain ⟨Pr5_10,gr5_10⟩ := r5.ringPair r10 hn c h (by omega)
  obtain ⟨Pr7_8,gr7_8⟩ := r7.ringPair r8 hn c h (by omega)
  obtain ⟨Pr7_10,gr7_10⟩ := r7.ringPair r10 hn c h (by omega)
  obtain ⟨Pr8_9,gr8_9⟩ := r8.ringPair r9 hn c h (by omega)
  obtain ⟨Pr9_10,gr9_10⟩ := r9.ringPair r10 hn c h (by omega)
  have bad := unsatOctBFFO (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x5) (x0 = x6) (x0 = x7) (x0 = x8) (x0 = x9) (x0 = x10) (G.Adj x0 x1) (x1 = x2) (x1 = x3) (x2 = x3) (G.Adj x0 x3) (x11 = x12) (x11 = x14) (x12 = x14) (G.Adj x0 x5) (x1 = x5) (x2 = x5) (x3 = x5) (x4 = x5) (x5 = x11) (x5 = x12) (x5 = x13) (x5 = x14) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (x6 = x11) (x6 = x12) (x6 = x13) (x6 = x14) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x7 = x11) (x7 = x12) (x7 = x13) (x7 = x14) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (x8 = x11) (x8 = x12) (x8 = x13) (x8 = x14) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (x9 = x11) (x9 = x12) (x9 = x13) (x9 = x14) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (x10 = x11) (x10 = x12) (x10 = x13) (x10 = x14) (G.Adj x0 x15) (x1 = x15) (x2 = x15) (x3 = x15) (x4 = x15) (x11 = x15) (x12 = x15) (x13 = x15) (x14 = x15) (G.Adj x0 x20) (x1 = x20) (x2 = x20) (x3 = x20) (x4 = x20) (x11 = x20) (x12 = x20) (x13 = x20) (x14 = x20) (G.Adj x0 x31) (x1 = x31) (x2 = x31) (x3 = x31) (x4 = x31) (x11 = x31) (x12 = x31) (x13 = x31) (x14 = x31) (x0 = x15) (G.Adj x1 x5) (x5 = x15) (G.Adj x1 x15) (G.Adj x1 x6) (x5 = x6) (x6 = x15) (G.Adj x1 x9) (x5 = x9) (x9 = x15) (G.Adj x2 x7) (x7 = x8) (G.Adj x2 x8) (G.Adj x1 x2) (G.Adj x2 x5) (x5 = x7) (x5 = x8) (G.Adj x2 x6) (x6 = x7) (x6 = x8) (G.Adj x2 x9) (x7 = x9) (x8 = x9) (G.Adj x3 x9) (x9 = x10) (G.Adj x1 x3) (G.Adj x3 x5) (x5 = x10) (G.Adj x3 x6) (x6 = x9) (x6 = x10) (x1 = x16) (x1 = x17) (x1 = x18) (G.Adj x5 x6) (G.Adj x5 x16) (x0 = x16) (x0 = x17) (x0 = x18) (G.Adj x5 x7) (x7 = x16) (x7 = x17) (x7 = x18) (G.Adj x5 x9) (x9 = x16) (x9 = x17) (x9 = x18) (G.Adj x5 x10) (x10 = x16) (x10 = x17) (x10 = x18) (G.Adj x5 x15) (x15 = x16) (x15 = x17) (x15 = x18) (G.Adj x5 x19) (x1 = x19) (x6 = x19) (x16 = x19) (x17 = x19) (x18 = x19) (G.Adj x5 x20) (x6 = x20) (x16 = x20) (x17 = x20) (x18 = x20) (G.Adj x6 x19) (x19 = x20) (G.Adj x6 x20) (G.Adj x6 x16) (x5 = x16) (x7 = x10) (x0 = x21) (x0 = x22) (x0 = x23) (G.Adj x1 x7) (x1 = x21) (x1 = x22) (x1 = x23) (G.Adj x3 x7) (x3 = x21) (x3 = x22) (x3 = x23) (x5 = x21) (x5 = x22) (x5 = x23) (G.Adj x7 x8) (x8 = x21) (x8 = x22) (x8 = x23) (G.Adj x7 x9) (x9 = x21) (x9 = x22) (x9 = x23) (G.Adj x7 x10) (x10 = x21) (x10 = x22) (x10 = x23) (x0 = x24) (x0 = x25) (x0 = x26) (x0 = x27) (x0 = x28) (x0 = x29) (x3 = x32) (G.Adj x9 x31) (G.Adj x9 x32) (x0 = x30) (x0 = x31) (x0 = x32) (x1 = x30) (x1 = x32) (x2 = x30) (x2 = x32) (x5 = x30) (x5 = x31) (x5 = x32) (G.Adj x6 x9) (x6 = x30) (x6 = x31) (x6 = x32) (x7 = x30) (x7 = x31) (x7 = x32) (G.Adj x8 x9) (x8 = x30) (x8 = x31) (x8 = x32) (G.Adj x9 x10) (x10 = x30) (x10 = x31) (x10 = x32) (G.Adj x10 x34) (G.Adj x10 x35) (x37 = x38) (G.Adj x10 x38) (x0 = x33) (x0 = x34) (x0 = x35) (x0 = x36) (x0 = x37) (x0 = x38) (G.Adj x1 x10) (x1 = x33) (x1 = x34) (x1 = x35) (x1 = x36) (x1 = x37) (x1 = x38) (G.Adj x2 x10) (x2 = x33) (x2 = x34) (x2 = x35) (x2 = x36) (x2 = x37) (x2 = x38) (x5 = x33) (x5 = x34) (x5 = x35) (x5 = x36) (x5 = x37) (x5 = x38) (G.Adj x6 x10) (x6 = x33) (x6 = x34) (x6 = x35) (x6 = x36) (x6 = x37) (x6 = x38) (x7 = x33) (x7 = x34) (x7 = x35) (x7 = x36) (x7 = x37) (x7 = x38) (x9 = x33) (x9 = x34) (x9 = x35) (x9 = x36) (x9 = x37) (x9 = x38) (G.Adj x10 x31) (x31 = x33) (x31 = x34) (x31 = x35) (x31 = x36) (x31 = x37) (x31 = x38) (G.Adj x10 x32) (x32 = x33) (x32 = x34) (x32 = x35) (x32 = x36) (x32 = x37) (x32 = x38) (G.Adj x1 x4) (G.Adj x4 x6) (x0 = x0) (G.Adj x0 x0) (x0 = x19) (x0 = x20) (G.Adj x0 x24) (G.Adj x0 x30) (G.Adj x1 x24) (G.Adj x1 x31) (G.Adj x1 x13) (G.Adj x1 x14) (x7 = x15) (x10 = x15) (G.Adj x1 x17) (G.Adj x1 x18) (x2 = x2) (x8 = x10) (G.Adj x2 x34) (x3 = x3) (G.Adj x3 x24) (x5 = x5) (G.Adj x5 x24) (G.Adj x5 x5) (x7 = x20) (G.Adj x5 x32) (G.Adj x6 x17) (G.Adj x6 x18) (x9 = x19) (x9 = x20) (x10 = x20) (x7 = x7) (G.Adj x7 x7) (G.Adj x7 x11) (x8 = x8) (G.Adj x8 x8) (G.Adj x8 x10) (x8 = x15) (x8 = x34) (x8 = x35) (x8 = x38) (x9 = x9) (G.Adj x9 x24) (G.Adj x9 x9) (x9 = x31) (x9 = x32) (x10 = x10) (x10 = x34) (x10 = x35) (x10 = x38) (G.Adj x10 x10) (G.Adj x11 x12) (G.Adj x11 x31) (x15 = x15) (G.Adj x15 x16) (G.Adj x15 x15) (x19 = x19) (G.Adj x19 x19) (x20 = x20) (G.Adj x19 x20) (G.Adj x20 x20) (G.Adj x21 x24) (x30 = x30) (G.Adj x30 x30) (x31 = x31) (G.Adj x31 x34) (G.Adj x31 x31) (G.Adj x31 x32) (x32 = x32) (G.Adj x32 x32) (G.Adj x34 x35) (Pr1_1 x0) (Pr1_1 x5) (Pr1_1 x15) ((Pr1_1 x0 ∧ G.Adj x0 x0)) ((Pr1_1 x5 ∧ G.Adj x0 x5)) ((Pr1_1 x15 ∧ G.Adj x0 x15)) ((Pr1_1 x0 ∧ G.Adj x5 x0)) ((Pr1_1 x5 ∧ G.Adj x5 x5)) ((Pr1_1 x15 ∧ G.Adj x5 x15)) ((Pr1_1 x0 ∧ G.Adj x15 x0)) ((Pr1_1 x5 ∧ G.Adj x15 x5)) ((Pr1_1 x15 ∧ G.Adj x15 x15)) (Pr2_2 x0) (Pr2_2 x7) (Pr2_2 x8) ((Pr2_2 x0 ∧ G.Adj x0 x0)) ((Pr2_2 x8 ∧ G.Adj x0 x8)) ((Pr2_2 x0 ∧ G.Adj x7 x0)) ((Pr2_2 x7 ∧ G.Adj x7 x7)) ((Pr2_2 x8 ∧ G.Adj x7 x8)) ((Pr2_2 x0 ∧ G.Adj x8 x0)) ((Pr2_2 x7 ∧ G.Adj x8 x7)) ((Pr2_2 x8 ∧ G.Adj x8 x8)) (Pr3_3 x0) (Pr3_3 x9) (Pr3_3 x10) ((Pr3_3 x0 ∧ G.Adj x0 x0)) ((Pr3_3 x9 ∧ G.Adj x0 x9)) ((Pr3_3 x10 ∧ G.Adj x0 x10)) ((Pr3_3 x0 ∧ G.Adj x9 x0)) ((Pr3_3 x9 ∧ G.Adj x9 x9)) ((Pr3_3 x10 ∧ G.Adj x9 x10)) ((Pr3_3 x0 ∧ G.Adj x10 x0)) ((Pr3_3 x9 ∧ G.Adj x10 x9)) ((Pr3_3 x10 ∧ G.Adj x10 x10)) (Pr3_9 x0) (Pr3_9 x9) (Pr3_9 x10) (Pr3_9 x3) (Pr3_9 x30) (Pr3_9 x31) (Pr3_9 x32) ((Pr3_9 x0 ∧ G.Adj x0 x0)) ((Pr3_9 x9 ∧ G.Adj x0 x9)) ((Pr3_9 x10 ∧ G.Adj x0 x10)) ((Pr3_9 x3 ∧ G.Adj x0 x3)) ((Pr3_9 x3 ∧ G.Adj x0 x3 ∧ x3 ∉ [x0,x9,x10])) ((Pr3_9 x30 ∧ G.Adj x0 x30 ∧ x30 ∉ [x0,x9,x10])) ((Pr3_9 x31 ∧ G.Adj x0 x31 ∧ x31 ∉ [x0,x9,x10])) ((Pr3_9 x32 ∧ G.Adj x0 x32)) ((Pr3_9 x32 ∧ G.Adj x0 x32 ∧ x32 ∉ [x0,x9,x10])) ((Pr3_9 x9 ∧ G.Adj x10 x9)) ((Pr3_9 x10 ∧ G.Adj x10 x10)) ((Pr3_9 x3 ∧ G.Adj x10 x3)) ((Pr3_9 x3 ∧ G.Adj x10 x3 ∧ x3 ∉ [x0,x9,x10])) ((Pr3_9 x30 ∧ G.Adj x10 x30 ∧ x30 ∉ [x0,x9,x10])) ((Pr3_9 x31 ∧ G.Adj x10 x31)) ((Pr3_9 x31 ∧ G.Adj x10 x31 ∧ x31 ∉ [x0,x9,x10])) ((Pr3_9 x32 ∧ G.Adj x10 x32)) ((Pr3_9 x32 ∧ G.Adj x10 x32 ∧ x32 ∉ [x0,x9,x10])) ((Pr3_9 x0 ∧ G.Adj x30 x0)) ((Pr3_9 x9 ∧ G.Adj x30 x9)) ((Pr3_9 x10 ∧ G.Adj x30 x10)) ((Pr3_9 x3 ∧ G.Adj x30 x3)) ((Pr3_9 x3 ∧ G.Adj x30 x3 ∧ x3 ∉ [x0,x9,x10])) ((Pr3_9 x30 ∧ G.Adj x30 x30)) ((Pr3_9 x30 ∧ G.Adj x30 x30 ∧ x30 ∉ [x0,x9,x10])) ((Pr3_9 x31 ∧ G.Adj x30 x31 ∧ x31 ∉ [x0,x9,x10])) ((Pr3_9 x32 ∧ G.Adj x30 x32)) ((Pr3_9 x32 ∧ G.Adj x30 x32 ∧ x32 ∉ [x0,x9,x10])) ((Pr3_9 x9 ∧ G.Adj x31 x9)) ((Pr3_9 x10 ∧ G.Adj x31 x10)) ((Pr3_9 x3 ∧ G.Adj x31 x3)) ((Pr3_9 x3 ∧ G.Adj x31 x3 ∧ x3 ∉ [x0,x9,x10])) ((Pr3_9 x30 ∧ G.Adj x31 x30 ∧ x30 ∉ [x0,x9,x10])) ((Pr3_9 x31 ∧ G.Adj x31 x31)) ((Pr3_9 x31 ∧ G.Adj x31 x31 ∧ x31 ∉ [x0,x9,x10])) ((Pr3_9 x32 ∧ G.Adj x31 x32)) ((Pr3_9 x32 ∧ G.Adj x31 x32 ∧ x32 ∉ [x0,x9,x10])) ((Pr3_9 x9 ∧ G.Adj x32 x9)) ((Pr3_9 x10 ∧ G.Adj x32 x10)) ((Pr3_9 x3 ∧ G.Adj x32 x3)) ((Pr3_9 x3 ∧ G.Adj x32 x3 ∧ x3 ∉ [x0,x9,x10])) ((Pr3_9 x30 ∧ G.Adj x32 x30 ∧ x30 ∉ [x0,x9,x10])) ((Pr3_9 x31 ∧ G.Adj x32 x31)) ((Pr3_9 x31 ∧ G.Adj x32 x31 ∧ x31 ∉ [x0,x9,x10])) ((Pr3_9 x32 ∧ G.Adj x32 x32)) ((Pr3_9 x32 ∧ G.Adj x32 x32 ∧ x32 ∉ [x0,x9,x10])) (Pr6_6 x5) (Pr6_6 x19) (Pr6_6 x20) ((Pr6_6 x5 ∧ G.Adj x5 x5)) ((Pr6_6 x20 ∧ G.Adj x5 x20)) ((Pr6_6 x5 ∧ G.Adj x19 x5)) ((Pr6_6 x19 ∧ G.Adj x19 x19)) ((Pr6_6 x20 ∧ G.Adj x19 x20)) ((Pr6_6 x5 ∧ G.Adj x20 x5)) ((Pr6_6 x19 ∧ G.Adj x20 x19)) ((Pr6_6 x20 ∧ G.Adj x20 x20)) ((x0 ∉ [x1,x6] ∧ x0 ≠ x0 ∧ x0 ≠ x5)) ((x5 ∉ [x1,x6] ∧ x5 ≠ x0 ∧ x5 ≠ x5)) ((x15 ∉ [x1,x6] ∧ x15 ≠ x0 ∧ x15 ≠ x5)) ((x19 ∉ [x1,x6] ∧ x19 ≠ x0 ∧ x19 ≠ x5)) ((x20 ∉ [x1,x6] ∧ x20 ≠ x0 ∧ x20 ≠ x5)) ((x0 ∉ [x2,x3,x7] ∧ x0 ≠ x0 ∧ x0 ≠ x8)) ((x7 ∉ [x2,x3,x7] ∧ x7 ≠ x0 ∧ x7 ≠ x8)) ((x8 ∉ [x2,x3,x7] ∧ x8 ≠ x0 ∧ x8 ≠ x8)) ((x9 ∉ [x2,x3,x7] ∧ x9 ≠ x0 ∧ x9 ≠ x8)) ((x10 ∉ [x2,x3,x7] ∧ x10 ≠ x0 ∧ x10 ≠ x8)) ((x2 ∉ [x2,x3,x7] ∧ x2 ≠ x0 ∧ x2 ≠ x8)) ((x21 ∉ [x2,x3,x7] ∧ x21 ≠ x0 ∧ x21 ≠ x8)) ((x22 ∉ [x2,x3,x7] ∧ x22 ≠ x0 ∧ x22 ≠ x8)) ((x23 ∉ [x2,x3,x7] ∧ x23 ≠ x0 ∧ x23 ≠ x8)) ((x0 ∉ [x2,x3,x7,x9] ∧ x0 ≠ x0 ∧ x0 ≠ x8)) ((x7 ∉ [x2,x3,x7,x9] ∧ x7 ≠ x0 ∧ x7 ≠ x8)) ((x8 ∉ [x2,x3,x7,x9] ∧ x8 ≠ x0 ∧ x8 ≠ x8)) ((x9 ∉ [x2,x3,x7,x9] ∧ x9 ≠ x0 ∧ x9 ≠ x8)) ((x10 ∉ [x2,x3,x7,x9] ∧ x10 ≠ x0 ∧ x10 ≠ x8)) ((x2 ∉ [x2,x3,x7,x9] ∧ x2 ≠ x0 ∧ x2 ≠ x8)) ((x21 ∉ [x2,x3,x7,x9] ∧ x21 ≠ x0 ∧ x21 ≠ x8)) ((x22 ∉ [x2,x3,x7,x9] ∧ x22 ≠ x0 ∧ x22 ≠ x8)) ((x23 ∉ [x2,x3,x7,x9] ∧ x23 ≠ x0 ∧ x23 ≠ x8)) ((x3 ∉ [x2,x3,x7,x9] ∧ x3 ≠ x0 ∧ x3 ≠ x8)) ((x30 ∉ [x2,x3,x7,x9] ∧ x30 ≠ x0 ∧ x30 ≠ x8)) ((x31 ∉ [x2,x3,x7,x9] ∧ x31 ≠ x0 ∧ x31 ≠ x8)) ((x32 ∉ [x2,x3,x7,x9] ∧ x32 ≠ x0 ∧ x32 ≠ x8))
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
(combine
(fun z => n0_5 z)
(fun z => n0_6 z))))
(combine
(combine
(fun z => n0_7 z)
(fun z => n0_8 z))
(combine
(fun z => n0_9 z)
(combine
(fun z => n0_10 z)
(fun z => z (r0.edge 0 (of_decide_eq_true rfl)))))))
(combine
(combine
(combine
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r0.edge 2 (of_decide_eq_true rfl)))
(fun z => r0.ne 4 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 4 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 5 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => noMem ((r0.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))
(combine
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => noMem ((r0.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => noMem ((r0.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ))))))))))))
(combine
(combine
(fun z => noMem ((r0.adj x31).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => n1_5 z))
(combine
(fun z => n1_6 z)
(combine
(fun z => n1_7 z)
(fun z => n1_8 z)))))
(combine
(combine
(combine
(fun z => n1_9 z)
(fun z => n1_10 z))
(combine
(fun z => r1.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r1.edge 1 (of_decide_eq_true rfl)))
(fun z => r1.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r1.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r1.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r1.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2) allZ))))))
(combine
(fun z => n2_5 z)
(combine
(fun z => n2_7 z)
(fun z => n2_8 z)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => n2_9 z)
(fun z => n2_10 z))
(combine
(fun z => z (r2.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => r2.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r2.edge 2 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => noMem ((r2.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r2.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r2.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r2.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => n3_5 z)))))
(combine
(combine
(combine
(fun z => n3_7 z)
(fun z => n3_8 z))
(combine
(fun z => n3_9 z)
(combine
(fun z => n3_10 z)
(fun z => z (r3.edge 1 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => r3.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r3.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r3.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r3.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => n4_5 z))))))
(combine
(combine
(combine
(combine
(fun z => n4_6 z)
(fun z => n4_7 z))
(combine
(fun z => n4_8 z)
(combine
(fun z => n4_9 z)
(fun z => n4_10 z))))
(combine
(combine
(fun z => n5_6 z)
(fun z => n5_7 z))
(combine
(fun z => n5_8 z)
(combine
(fun z => n5_9 z)
(fun z => n5_10 z)))))
(combine
(combine
(combine
(fun z => r5.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r5.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r5.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r5.edge 1 (of_decide_eq_true rfl)))
(fun z => z (r5.edge 2 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => noMem ((r5.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r5.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r5.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r5.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r5.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r5.adj x19).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r5.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => n6_7 z))
(combine
(fun z => n6_8 z)
(combine
(fun z => n6_9 z)
(fun z => n6_10 z))))
(combine
(combine
(fun z => z (r6.edge 1 (of_decide_eq_true rfl)))
(fun z => r6.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r6.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r6.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r6.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => n7_10 z)
(fun z => noMem ((r7.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r7.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r7.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r7.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r7.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => n8_9 z)
(fun z => noMem ((r8.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(combine
(fun z => r9.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r9.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r9.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => z (r9.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r9.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r9.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r9.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r9.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r9.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r9.adj x7).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r9.adj x8).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r9.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => z (r10.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => z (r10.edge 3 (of_decide_eq_true rfl)))
(fun z => r10.ne 5 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r10.edge 6 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r10.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))
(fun z => noMem ((r10.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))))
(combine
(fun z => noMem ((r10.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r10.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))
(fun z => noMem ((r10.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r10.adj x7).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))
(fun z => noMem ((r10.adj x9).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => noMem ((r10.adj x31).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r10.adj x32).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))
(fun z => nt4 x1 (z).symm d1))))
(combine
(combine
(fun z => nt4 x6 z d6)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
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
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))))))
(combine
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z rfl)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(fun z => noMem (o5 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o5 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o6 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(fun z => noMem (o6 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(combine
(fun z => noMem (o7 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o7 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))))
(combine
(combine
(combine
(combine
(fun z => noMem (o7 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o7 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))
(combine
(fun z => noMem (o8 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o8 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o8 2 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))
(combine
(combine
(fun z => noMem (o8 3 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o8 4 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o9 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o9 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o9 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))))
(combine
(combine
(combine
(fun z => noMem (o9 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o10 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o10 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o10 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o10 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))))
(combine
(combine
(fun z => noMem (o10 2 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o10 2 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o10 2 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))
(combine
(fun z => noMem (o10 3 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o10 3 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o10 3 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem (o10 4 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o10 4 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o10 4 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(combine
(fun z => deny gr1_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => gr1_1.blockOne x0 z.1 x5 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr1_1.blockOne x0 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => gr1_1.blockOne x5 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr1_1.blockOne x5 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr1_1.blockOne x15 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr1_1.blockOne x15 z.1 x5 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))))))
(combine
(combine
(combine
(combine
(fun z => deny gr2_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => gr2_2.blockOne x0 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => gr2_2.blockOne x7 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr2_2.blockOne x7 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr2_2.blockOne x8 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr2_2.blockOne x8 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))))
(combine
(combine
(fun z => deny gr3_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => gr3_3.blockOne x0 z.1 x9 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr3_3.blockOne x0 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => gr3_3.blockOne x9 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr3_3.blockOne x9 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr3_3.blockOne x10 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr3_3.blockOne x10 z.1 x9 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => deny gr3_9.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => gr3_9.block x0 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr3_9.block x0 z.1 x31 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr3_9.outside x9 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => gr3_9.block x10 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr3_9.outside x3 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))))))))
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
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(combine
(fun z => gr3_9.block x30 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr3_9.block x30 z.1 x31 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => gr3_9.block x31 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr3_9.block x32 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => deny gr6_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ)))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => gr6_6.blockOne x5 z.1 x19 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr6_6.blockOne x19 z.1 x5 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr6_6.blockOne x19 z.1 x20 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x20 z.1 x5 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr6_6.blockOne x20 z.1 x19 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => deny ((r1.add r6.span).exit c (by simp) (by change 2 + 2 < n; omega) x0 x5) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(fun z => z.1.2.1 z.2)))))
(combine
(combine
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => deny ((r2.add (r3.add r7.span)).exit c (by simp) (by change 3 + 2 < n; omega) x0 x8) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))))))
(combine
(combine
(fun z => z.1.2.1 z.2)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.1.2.2 z.2)))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2))))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => deny ((r2.add (r3.add (r7.add r9.span))).exit c (by simp) (by change 4 + 2 < n; omega) x0 x8) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))
(fun z => z.1.2.1 z.2))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.1.2.2 z.2))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))))))
(combine
(combine
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 (z.2).symm))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (z.2).symm)))))))))))
end NineQuarters
