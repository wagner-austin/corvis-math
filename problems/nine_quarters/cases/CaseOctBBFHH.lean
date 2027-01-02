import problems.nine_quarters.RingEight
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatOctBBFHH (include_str "CaseOctBBFHH.cnf") (include_str "CaseOctBBFHH.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeOctBBFHH (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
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
    (n0_7 : x0 ≠ x7)
    (n0_8 : x0 ≠ x8)
    (n0_9 : x0 ≠ x9)
    (n0_10 : x0 ≠ x10)
    (n0_11 : x0 ≠ x11)
    (d1 : G.degree x1 = 3)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (a1_6 : G.Adj x1 x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (n1_10 : x1 ≠ x10)
    (n1_11 : x1 ≠ x11)
    (d2 : G.degree x2 = 3)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_8 : x2 ≠ x8)
    (a2_8 : G.Adj x2 x8)
    (n2_9 : x2 ≠ x9)
    (n2_10 : x2 ≠ x10)
    (n2_11 : x2 ≠ x11)
    (d3 : G.degree x3 = 3)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_8 : x3 ≠ x8)
    (n3_10 : x3 ≠ x10)
    (a3_10 : G.Adj x3 x10)
    (n3_11 : x3 ≠ x11)
    (a3_11 : G.Adj x3 x11)
    (d4 : G.degree x4 = 4)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (n4_9 : x4 ≠ x9)
    (n4_10 : x4 ≠ x10)
    (n4_11 : x4 ≠ x11)
    (d5 : G.degree x5 = 4)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (n5_8 : x5 ≠ x8)
    (n5_9 : x5 ≠ x9)
    (n5_10 : x5 ≠ x10)
    (n5_11 : x5 ≠ x11)
    (d6 : G.degree x6 = 5)
    (n6_7 : x6 ≠ x7)
    (a6_7 : G.Adj x6 x7)
    (n6_9 : x6 ≠ x9)
    (n6_10 : x6 ≠ x10)
    (n6_11 : x6 ≠ x11)
    (d7 : G.degree x7 = 3)
    (n7_8 : x7 ≠ x8)
    (n7_10 : x7 ≠ x10)
    (n7_11 : x7 ≠ x11)
    (d8 : G.degree x8 = 5)
    (n8_9 : x8 ≠ x9)
    (a8_9 : G.Adj x8 x9)
    (n8_10 : x8 ≠ x10)
    (n8_11 : x8 ≠ x11)
    (d9 : G.degree x9 = 3)
    (n9_10 : x9 ≠ x10)
    (n9_11 : x9 ≠ x11)
    (d10 : G.degree x10 = 4)
    (n10_11 : x10 ≠ x11)
    (d11 : G.degree x11 = 7)
    (off0 : ¬ G.Adj x4 x11)
    (off1 : ¬ G.Adj x5 x11)
    (nt4 : ∀ t, G.Adj x4 t → G.degree t ≠ 3)
    (nt5 : ∀ t, G.Adj x5 t → G.degree t ≠ 3)
    (two4 : ∀ y z, y ≠ z → y ≠ x0 → z ≠ x0 → G.Adj x4 y → G.Adj x4 z → G.Adj x0 y ∨ G.Adj x0 z)
    (two5 : ∀ y z, y ≠ z → y ≠ x0 → z ≠ x0 → G.Adj x5 y → G.Adj x5 z → G.Adj x0 y ∨ G.Adj x0 z)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5] [] 3 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_2.symm,n2_3,n2_4,n2_5,n1_3.symm,n2_3.symm,n3_4,n3_5,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5])
  obtain ⟨x12,l0t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x13,l0t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x14,l0t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x0 [x1,x2,x3,x4,x5,x12,x13,x14] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x6] [x2,x3,x4,x5] 1 d1 (by simp [n0_6,n0_6.symm]) (by simp [n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a0_1.symm,a1_6])
  obtain ⟨x15,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x6,x15] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x8] [x1,x3,x4,x5] 1 d2 (by simp [n0_8,n0_8.symm]) (by simp [n1_3,n1_4,n1_5,n3_4,n3_5,n4_5]) (by simp [a0_2.symm,a2_8])
  obtain ⟨x16,l2t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x2 [x0,x8,x16] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x10,x11] [x1,x2,x4,x5] 0 d3 (by simp [n0_10,n0_11,n0_10.symm,n10_11,n0_11.symm,n10_11.symm]) (by simp [n1_2,n1_4,n1_5,n2_4,n2_5,n4_5]) (by simp [a0_3.symm,a3_10,a3_11])
  obtain rfl := len0 len0x
  change Row G x3 [x0,x10,x11] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3,x5] 3 d4 (by simp []) (by simp [n1_2,n1_3,n1_5,n2_3,n2_5,n3_5]) (by simp [a0_4.symm])
  obtain ⟨x17,l4t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x18,l4t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x19,l4t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x4 [x0,x17,x18,x19] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x0] [x1,x2,x3,x4] 3 d5 (by simp []) (by simp [n1_2,n1_3,n1_4,n2_3,n2_4,n3_4]) (by simp [a0_5.symm])
  obtain ⟨x20,l5t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x21,l5t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x22,l5t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x5 [x0,x20,x21,x22] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x1,x7] [x0,x2,x3,x4,x5] 3 d6 (by simp [n1_7,n1_7.symm]) (by simp [n0_2,n0_3,n0_4,n0_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a1_6.symm,a6_7])
  obtain ⟨x23,l6t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x24,l6t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x25,l6t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x6 [x1,x7,x23,x24,x25] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x6] [x0,x1,x2,x3,x4,x5] 2 d7 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a6_7.symm])
  obtain ⟨x26,l7t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x27,l7t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x7 [x6,x26,x27] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x2,x9] [x0,x1,x3,x4,x5] 3 d8 (by simp [n2_9,n2_9.symm]) (by simp [n0_1,n0_3,n0_4,n0_5,n1_3,n1_4,n1_5,n3_4,n3_5,n4_5]) (by simp [a2_8.symm,a8_9])
  obtain ⟨x28,l8t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x29,l8t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x30,l8t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x8 [x2,x9,x28,x29,x30] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x8] [x0,x1,x2,x3,x4,x5] 2 d9 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a8_9.symm])
  obtain ⟨x31,l9t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x32,l9t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x9 [x8,x31,x32] at r9
  obtain ⟨l10,len0x,r10,o10⟩ := sortedRow x10 [x3] [x0,x1,x2,x4,x5] 3 d10 (by simp []) (by simp [n0_1,n0_2,n0_4,n0_5,n1_2,n1_4,n1_5,n2_4,n2_5,n4_5]) (by simp [a3_10.symm])
  obtain ⟨x33,l10t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x34,l10t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x35,l10t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x10 [x3,x33,x34,x35] at r10
  obtain ⟨l11,len0x,r11,o11⟩ := sortedRow x11 [x3] [x0,x1,x2,x4,x5] 6 d11 (by simp []) (by simp [n0_1,n0_2,n0_4,n0_5,n1_2,n1_4,n1_5,n2_4,n2_5,n4_5]) (by simp [a3_11.symm])
  obtain ⟨x36,l11t0,rfl,len1x⟩ := lenS (k := 5) len0x
  obtain ⟨x37,l11t1,rfl,len2x⟩ := lenS (k := 4) len1x
  obtain ⟨x38,l11t2,rfl,len3x⟩ := lenS (k := 3) len2x
  obtain ⟨x39,l11t3,rfl,len4x⟩ := lenS (k := 2) len3x
  obtain ⟨x40,l11t4,rfl,len5x⟩ := lenS (k := 1) len4x
  obtain ⟨x41,l11t5,rfl,len6x⟩ := lenS (k := 0) len5x
  obtain rfl := len0 len6x
  change Row G x11 [x3,x36,x37,x38,x39,x40,x41] at r11
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ringEight hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr0_5,gr0_5⟩ := r0.ringPair r5 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ringEight hn h (by omega)
  obtain ⟨Pr1_6,gr1_6⟩ := r1.ringPair r6 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ringEight hn h (by omega)
  obtain ⟨Pr2_8,gr2_8⟩ := r2.ringPair r8 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ringEight hn h (by omega)
  obtain ⟨Pr3_10,gr3_10⟩ := r3.ringPair r10 hn c h (by omega)
  obtain ⟨Pr3_11,gr3_11⟩ := r3.ringPair r11 hn c h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ringEight hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ringEight hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ringEight hn h (by omega)
  obtain ⟨Pr6_7,gr6_7⟩ := r6.ringPair r7 hn c h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ringEight hn h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ringEight hn h (by omega)
  obtain ⟨Pr8_9,gr8_9⟩ := r8.ringPair r9 hn c h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ringEight hn h (by omega)
  obtain ⟨Pr10_10,gr10_10⟩ := r10.ringEight hn h (by omega)
  obtain ⟨Pr11_11,gr11_11⟩ := r11.ringEight hn h (by omega)
  have bad := unsatOctBBFHH (x0 = x1) (x0 = x3) (x0 = x5) (x0 = x6) (x0 = x7) (x0 = x10) (x0 = x11) (x1 = x5) (x1 = x13) (x1 = x14) (x2 = x13) (x2 = x14) (x3 = x5) (x3 = x14) (x4 = x13) (x5 = x13) (x5 = x14) (x12 = x14) (G.Adj x0 x13) (x13 = x14) (G.Adj x0 x14) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (x5 = x6) (x6 = x12) (x6 = x13) (x6 = x14) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (x5 = x8) (x8 = x12) (x8 = x13) (x8 = x14) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (x5 = x10) (x10 = x12) (x10 = x13) (x10 = x14) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (x5 = x11) (x11 = x12) (x11 = x13) (x11 = x14) (G.Adj x0 x21) (x1 = x21) (x2 = x21) (x3 = x21) (x4 = x21) (x5 = x21) (x12 = x21) (x13 = x21) (x14 = x21) (G.Adj x0 x22) (x1 = x22) (x2 = x22) (x3 = x22) (x4 = x22) (x5 = x22) (x12 = x22) (x13 = x22) (x14 = x22) (G.Adj x0 x34) (x1 = x34) (x2 = x34) (x3 = x34) (x4 = x34) (x5 = x34) (x12 = x34) (x13 = x34) (x14 = x34) (G.Adj x0 x35) (x1 = x35) (x2 = x35) (x3 = x35) (x4 = x35) (x5 = x35) (x12 = x35) (x13 = x35) (x14 = x35) (G.Adj x1 x10) (x6 = x10) (x10 = x15) (G.Adj x2 x10) (x8 = x10) (x10 = x16) (x10 = x11) (G.Adj x3 x5) (G.Adj x3 x6) (x6 = x11) (x5 = x7) (x0 = x21) (x0 = x22) (G.Adj x5 x20) (G.Adj x5 x21) (x21 = x22) (G.Adj x5 x22) (G.Adj x6 x24) (x0 = x23) (x0 = x24) (x0 = x25) (G.Adj x5 x6) (x5 = x23) (x5 = x24) (x5 = x25) (G.Adj x6 x10) (x7 = x10) (x10 = x23) (x10 = x24) (x10 = x25) (G.Adj x6 x11) (x7 = x11) (x11 = x23) (x11 = x24) (x11 = x25) (G.Adj x6 x13) (x7 = x13) (x13 = x23) (x13 = x24) (x13 = x25) (G.Adj x6 x14) (x7 = x14) (x14 = x23) (x14 = x24) (x14 = x25) (x8 = x11) (G.Adj x10 x34) (x34 = x35) (G.Adj x10 x35) (x0 = x33) (x0 = x34) (x0 = x35) (G.Adj x5 x10) (x5 = x33) (x6 = x33) (x6 = x34) (x6 = x35) (G.Adj x10 x11) (x11 = x33) (x11 = x34) (x11 = x35) (G.Adj x10 x14) (x14 = x33) (G.Adj x4 x11) (G.Adj x5 x11) (G.Adj x1 x5) (G.Adj x2 x5) (x0 = x0) (G.Adj x0 x0) (x0 = x13) (x0 = x14) (G.Adj x0 x33) (x2 = x24) (x3 = x3) (x4 = x24) (x1 = x20) (x2 = x20) (x3 = x20) (x6 = x21) (x10 = x21) (x11 = x21) (x6 = x22) (x10 = x22) (x11 = x22) (x6 = x6) (G.Adj x6 x6) (x6 = x8) (G.Adj x6 x15) (G.Adj x6 x16) (x3 = x24) (x8 = x8) (G.Adj x8 x8) (x10 = x10) (G.Adj x10 x10) (x10 = x34) (x10 = x35) (G.Adj x10 x13) (G.Adj x10 x12) (x11 = x11) (G.Adj x11 x11) (G.Adj x11 x12) (G.Adj x11 x14) (G.Adj x11 x34) (G.Adj x11 x35) (G.Adj x12 x13) (G.Adj x13 x35) (G.Adj x12 x14) (G.Adj x14 x15) (G.Adj x14 x16) (G.Adj x14 x35) (x15 = x15) (G.Adj x15 x15) (x16 = x16) (G.Adj x8 x16) (G.Adj x16 x16) (x33 = x33) (G.Adj x33 x33) (x34 = x34) (G.Adj x33 x34) (G.Adj x34 x34) (G.Adj x34 x35) (x35 = x35) (G.Adj x33 x35) (G.Adj x35 x35) (Pr1_1 x0) (Pr1_1 x6) (Pr1_1 x15) ((Pr1_1 x0 ∧ G.Adj x0 x0)) ((Pr1_1 x6 ∧ G.Adj x0 x6)) ((Pr1_1 x0 ∧ G.Adj x6 x0)) ((Pr1_1 x6 ∧ G.Adj x6 x6)) ((Pr1_1 x15 ∧ G.Adj x6 x15)) ((Pr1_1 x0 ∧ G.Adj x15 x0)) ((Pr1_1 x6 ∧ G.Adj x15 x6)) ((Pr1_1 x15 ∧ G.Adj x15 x15)) (Pr2_2 x0) (Pr2_2 x8) (Pr2_2 x16) ((Pr2_2 x0 ∧ G.Adj x0 x0)) ((Pr2_2 x8 ∧ G.Adj x0 x8)) ((Pr2_2 x0 ∧ G.Adj x8 x0)) ((Pr2_2 x8 ∧ G.Adj x8 x8)) ((Pr2_2 x16 ∧ G.Adj x8 x16)) ((Pr2_2 x0 ∧ G.Adj x16 x0)) ((Pr2_2 x8 ∧ G.Adj x16 x8)) ((Pr2_2 x16 ∧ G.Adj x16 x16)) (Pr3_3 x0) (Pr3_3 x10) (Pr3_3 x11) ((Pr3_3 x0 ∧ G.Adj x0 x0)) ((Pr3_3 x10 ∧ G.Adj x0 x10)) ((Pr3_3 x11 ∧ G.Adj x0 x11)) ((Pr3_3 x0 ∧ G.Adj x10 x0)) ((Pr3_3 x10 ∧ G.Adj x10 x10)) ((Pr3_3 x11 ∧ G.Adj x10 x11)) ((Pr3_3 x0 ∧ G.Adj x11 x0)) ((Pr3_3 x10 ∧ G.Adj x11 x10)) ((Pr3_3 x11 ∧ G.Adj x11 x11)) (Pr3_10 x0) (Pr3_10 x10) (Pr3_10 x11) (Pr3_10 x3) (Pr3_10 x33) (Pr3_10 x34) (Pr3_10 x35) ((Pr3_10 x0 ∧ G.Adj x0 x0)) ((Pr3_10 x10 ∧ G.Adj x0 x10)) ((Pr3_10 x11 ∧ G.Adj x0 x11)) ((Pr3_10 x3 ∧ G.Adj x0 x3)) ((Pr3_10 x3 ∧ G.Adj x0 x3 ∧ x3 ∉ [x0,x10,x11])) ((Pr3_10 x33 ∧ G.Adj x0 x33 ∧ x33 ∉ [x0,x10,x11])) ((Pr3_10 x34 ∧ G.Adj x0 x34)) ((Pr3_10 x34 ∧ G.Adj x0 x34 ∧ x34 ∉ [x0,x10,x11])) ((Pr3_10 x35 ∧ G.Adj x0 x35)) ((Pr3_10 x35 ∧ G.Adj x0 x35 ∧ x35 ∉ [x0,x10,x11])) ((Pr3_10 x0 ∧ G.Adj x11 x0)) ((Pr3_10 x10 ∧ G.Adj x11 x10)) ((Pr3_10 x11 ∧ G.Adj x11 x11)) ((Pr3_10 x3 ∧ G.Adj x11 x3)) ((Pr3_10 x3 ∧ G.Adj x11 x3 ∧ x3 ∉ [x0,x10,x11])) ((Pr3_10 x33 ∧ G.Adj x11 x33 ∧ x33 ∉ [x0,x10,x11])) ((Pr3_10 x34 ∧ G.Adj x11 x34)) ((Pr3_10 x34 ∧ G.Adj x11 x34 ∧ x34 ∉ [x0,x10,x11])) ((Pr3_10 x35 ∧ G.Adj x11 x35)) ((Pr3_10 x35 ∧ G.Adj x11 x35 ∧ x35 ∉ [x0,x10,x11])) ((Pr3_10 x0 ∧ G.Adj x33 x0)) ((Pr3_10 x10 ∧ G.Adj x33 x10)) ((Pr3_10 x11 ∧ G.Adj x33 x11)) ((Pr3_10 x3 ∧ G.Adj x33 x3)) ((Pr3_10 x3 ∧ G.Adj x33 x3 ∧ x3 ∉ [x0,x10,x11])) ((Pr3_10 x33 ∧ G.Adj x33 x33)) ((Pr3_10 x33 ∧ G.Adj x33 x33 ∧ x33 ∉ [x0,x10,x11])) ((Pr3_10 x34 ∧ G.Adj x33 x34)) ((Pr3_10 x34 ∧ G.Adj x33 x34 ∧ x34 ∉ [x0,x10,x11])) ((Pr3_10 x35 ∧ G.Adj x33 x35)) ((Pr3_10 x35 ∧ G.Adj x33 x35 ∧ x35 ∉ [x0,x10,x11])) ((Pr3_10 x0 ∧ G.Adj x34 x0)) ((Pr3_10 x10 ∧ G.Adj x34 x10)) ((Pr3_10 x11 ∧ G.Adj x34 x11)) ((Pr3_10 x3 ∧ G.Adj x34 x3)) ((Pr3_10 x3 ∧ G.Adj x34 x3 ∧ x3 ∉ [x0,x10,x11])) ((Pr3_10 x33 ∧ G.Adj x34 x33 ∧ x33 ∉ [x0,x10,x11])) ((Pr3_10 x34 ∧ G.Adj x34 x34)) ((Pr3_10 x34 ∧ G.Adj x34 x34 ∧ x34 ∉ [x0,x10,x11])) ((Pr3_10 x35 ∧ G.Adj x34 x35)) ((Pr3_10 x35 ∧ G.Adj x34 x35 ∧ x35 ∉ [x0,x10,x11])) ((Pr3_10 x0 ∧ G.Adj x35 x0)) ((Pr3_10 x10 ∧ G.Adj x35 x10)) ((Pr3_10 x11 ∧ G.Adj x35 x11)) ((Pr3_10 x3 ∧ G.Adj x35 x3)) ((Pr3_10 x3 ∧ G.Adj x35 x3 ∧ x3 ∉ [x0,x10,x11])) ((Pr3_10 x33 ∧ G.Adj x35 x33 ∧ x33 ∉ [x0,x10,x11])) ((Pr3_10 x34 ∧ G.Adj x35 x34)) ((Pr3_10 x34 ∧ G.Adj x35 x34 ∧ x34 ∉ [x0,x10,x11])) ((Pr3_10 x35 ∧ G.Adj x35 x35)) ((Pr3_10 x35 ∧ G.Adj x35 x35 ∧ x35 ∉ [x0,x10,x11]))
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
(fun z => n0_3 z)
(fun z => n0_5 z)))
(combine
(fun z => n0_6 z)
(combine
(fun z => n0_7 z)
(fun z => n0_10 z))))
(combine
(combine
(fun z => n0_11 z)
(combine
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r0.ne 0 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 1 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 2 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 3 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r0.ne 4 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 4 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 5 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r0.edge 6 (of_decide_eq_true rfl)))
(combine
(fun z => r0.ne 6 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 7 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))
(combine
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(combine
(fun z => noMem ((r0.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => noMem ((r0.adj x34).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))))
(combine
(fun z => noMem ((r0.adj x35).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(combine
(fun z => n1_6 z)
(fun z => n1_8 z))))
(combine
(combine
(fun z => n1_10 z)
(combine
(fun z => n1_11 z)
(fun z => noMem ((r1.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2) allZ))))))
(combine
(fun z => n2_6 z)
(combine
(fun z => n2_8 z)
(fun z => n2_10 z)))))
(combine
(combine
(combine
(fun z => n2_11 z)
(combine
(fun z => noMem ((r2.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2) allZ))))
(fun z => n3_6 z)))
(combine
(fun z => n3_8 z)
(combine
(fun z => n3_10 z)
(fun z => n3_11 z))))
(combine
(combine
(fun z => r3.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => noMem ((r3.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r3.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(combine
(fun z => n4_6 z)
(fun z => n4_8 z))
(combine
(fun z => n4_10 z)
(fun z => n4_11 z)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => n5_6 z)
(combine
(fun z => n5_7 z)
(fun z => n5_8 z)))
(combine
(fun z => n5_10 z)
(combine
(fun z => n5_11 z)
(fun z => r5.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r5.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r5.edge 1 (of_decide_eq_true rfl)))
(fun z => z (r5.edge 2 (of_decide_eq_true rfl)))))
(combine
(fun z => r5.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r5.edge 3 (of_decide_eq_true rfl)))
(fun z => n6_10 z)))))
(combine
(combine
(combine
(fun z => n6_11 z)
(combine
(fun z => z (r6.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r6.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r6.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r6.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r6.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r6.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r6.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => n7_10 z)))
(combine
(combine
(fun z => n7_11 z)
(fun z => n8_10 z))
(combine
(fun z => n8_11 z)
(fun z => r10.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => r10.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r10.edge 2 (of_decide_eq_true rfl)))
(fun z => r10.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => z (r10.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r10.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r10.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r10.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r10.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r10.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => off0 z)
(combine
(fun z => off1 z)
(fun z => nt5 x1 (z).symm d1)))))
(combine
(combine
(combine
(fun z => nt5 x2 (z).symm d2)
(combine
(fun z => (two5 x21 x22 z.1 (Ne.symm z.2.1) (Ne.symm z.2.2.1) z.2.2.2.1 z.2.2.2.2.1).elim z.2.2.2.2.2.1 z.2.2.2.2.2.2)
(fun z => z rfl)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))))
(combine
(combine
(combine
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))))
(combine
(combine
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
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
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => noMem (o5 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem (o5 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o6 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(fun z => noMem (o6 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o6 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o10 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))
(combine
(combine
(fun z => noMem (o10 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o10 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o10 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))
(combine
(combine
(fun z => noMem (o10 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o10 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => deny gr1_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => gr1_1.blockOne x0 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => gr1_1.blockOne x6 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr1_1.blockOne x6 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr1_1.blockOne x15 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr1_1.blockOne x15 z.1 x6 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => deny gr2_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr2_2.blockOne x0 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => gr2_2.blockOne x8 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))))
(combine
(combine
(fun z => gr2_2.blockOne x8 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr2_2.blockOne x16 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr2_2.blockOne x16 z.1 x8 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny gr3_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr3_3.blockOne x0 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => gr3_3.blockOne x0 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr3_3.blockOne x10 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr3_3.blockOne x10 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr3_3.blockOne x11 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr3_3.blockOne x11 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))
(combine
(combine
(fun z => deny gr3_10.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr3_10.block x0 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr3_10.block x0 z.1 x35 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => gr3_10.outside x10 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr3_10.block x11 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr3_10.block x11 z.1 x35 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => gr3_10.outside x3 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr3_10.block x33 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr3_10.block x33 z.1 x35 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => gr3_10.block x34 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr3_10.block x34 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr3_10.block x34 z.1 x35 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr3_10.block x35 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr3_10.block x35 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))))))))))
end NineQuarters
