import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatThirdFB (include_str "CaseThirdFB.cnf") (include_str "CaseThirdFB.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeThirdFB (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Fin n)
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
    (n0_6 : x0 ≠ x6)
    (n0_7 : x0 ≠ x7)
    (n0_8 : x0 ≠ x8)
    (n0_9 : x0 ≠ x9)
    (n0_10 : x0 ≠ x10)
    (n0_11 : x0 ≠ x11)
    (d1 : G.degree x1 = 4)
    (n1_2 : x1 ≠ x2)
    (a1_2 : G.Adj x1 x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (a1_5 : G.Adj x1 x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (n1_10 : x1 ≠ x10)
    (n1_11 : x1 ≠ x11)
    (d2 : G.degree x2 = 4)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (a2_5 : G.Adj x2 x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_8 : x2 ≠ x8)
    (n2_9 : x2 ≠ x9)
    (n2_10 : x2 ≠ x10)
    (n2_11 : x2 ≠ x11)
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (a3_5 : G.Adj x3 x5)
    (n3_6 : x3 ≠ x6)
    (a3_6 : G.Adj x3 x6)
    (n3_7 : x3 ≠ x7)
    (a3_7 : G.Adj x3 x7)
    (n3_8 : x3 ≠ x8)
    (n3_9 : x3 ≠ x9)
    (n3_10 : x3 ≠ x10)
    (n3_11 : x3 ≠ x11)
    (d4 : G.degree x4 = 4)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (n4_9 : x4 ≠ x9)
    (n4_10 : x4 ≠ x10)
    (n4_11 : x4 ≠ x11)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (d6 : G.degree x6 = 5)
    (n6_7 : x6 ≠ x7)
    (n6_8 : x6 ≠ x8)
    (a6_8 : G.Adj x6 x8)
    (n6_9 : x6 ≠ x9)
    (n6_10 : x6 ≠ x10)
    (d7 : G.degree x7 = 6)
    (n7_8 : x7 ≠ x8)
    (n7_9 : x7 ≠ x9)
    (a7_9 : G.Adj x7 x9)
    (n7_10 : x7 ≠ x10)
    (n7_11 : x7 ≠ x11)
    (d8 : G.degree x8 = 3)
    (n8_10 : x8 ≠ x10)
    (n8_11 : x8 ≠ x11)
    (d9 : G.degree x9 = 3)
    (n9_10 : x9 ≠ x10)
    (a9_10 : G.Adj x9 x10)
    (n9_11 : x9 ≠ x11)
    (a9_11 : G.Adj x9 x11)
    (d10 : G.degree x10 = 4)
    (n10_11 : x10 ≠ x11)
    (d11 : G.degree x11 = 5)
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
  have a7_10 := degree_three_triangle (by omega) h.one d9 a7_9.symm a9_10 n7_10
  have a7_11 := degree_three_triangle (by omega) h.one d9 a7_9.symm a9_11 n7_11
  have a10_11 := degree_three_triangle (by omega) h.one d9 a9_10 a9_11 n10_11
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5] [x6,x7] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_2.symm,n2_3,n2_4,n2_5,n1_3.symm,n2_3.symm,n3_4,n3_5,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm]) (by simp [n6_7]) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4,x5] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x2,x5] [x3,x4,x6,x7] 1 d1 (by simp [n0_2,n0_5,n0_2.symm,n2_5,n0_5.symm,n2_5.symm]) (by simp [n3_4,n3_6,n3_7,n4_6,n4_7,n6_7]) (by simp [a0_1.symm,a1_2,a1_5])
  obtain ⟨x12,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x2,x5,x12] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x1,x5] [x3,x4,x6,x7] 1 d2 (by simp [n0_1,n0_5,n0_1.symm,n1_5,n0_5.symm,n1_5.symm]) (by simp [n3_4,n3_6,n3_7,n4_6,n4_7,n6_7]) (by simp [a0_2.symm,a1_2.symm,a2_5])
  obtain ⟨x13,l2t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x2 [x0,x1,x5,x13] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x5,x6,x7] [x1,x2,x4] 0 d3 (by simp [n0_5,n0_6,n0_7,n0_5.symm,n5_6,n5_7,n0_6.symm,n5_6.symm,n6_7,n0_7.symm,n5_7.symm,n6_7.symm]) (by simp [n1_2,n1_4,n2_4]) (by simp [a0_3.symm,a3_5,a3_6,a3_7])
  obtain rfl := len0 len0x
  change Row G x3 [x0,x5,x6,x7] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3,x5,x6,x7] 3 d4 (by simp []) (by simp [n1_2,n1_3,n1_5,n1_6,n1_7,n2_3,n2_5,n2_6,n2_7,n3_5,n3_6,n3_7,n5_6,n5_7,n6_7]) (by simp [a0_4.symm])
  obtain ⟨x14,l4t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x15,l4t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x16,l4t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x4 [x0,x14,x15,x16] at r4
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x3,x8] [x0,x1,x2,x4,x5,x7] 3 d6 (by simp [n3_8,n3_8.symm]) (by simp [n0_1,n0_2,n0_4,n0_5,n0_7,n1_2,n1_4,n1_5,n1_7,n2_4,n2_5,n2_7,n4_5,n4_7,n5_7]) (by simp [a3_6.symm,a6_8])
  obtain ⟨x17,l6t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x18,l6t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x19,l6t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x6 [x3,x8,x17,x18,x19] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x3,x9,x10,x11] [x0,x1,x2,x4,x5,x6] 2 d7 (by simp [n3_9,n3_10,n3_11,n3_9.symm,n9_10,n9_11,n3_10.symm,n9_10.symm,n10_11,n3_11.symm,n9_11.symm,n10_11.symm]) (by simp [n0_1,n0_2,n0_4,n0_5,n0_6,n1_2,n1_4,n1_5,n1_6,n2_4,n2_5,n2_6,n4_5,n4_6,n5_6]) (by simp [a3_7.symm,a7_9,a7_10,a7_11])
  obtain ⟨x20,l7t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x21,l7t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x7 [x3,x9,x10,x11,x20,x21] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x6] [x0,x1,x2,x3,x4,x5,x7] 2 d8 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_7,n1_2,n1_3,n1_4,n1_5,n1_7,n2_3,n2_4,n2_5,n2_7,n3_4,n3_5,n3_7,n4_5,n4_7,n5_7]) (by simp [a6_8.symm])
  obtain ⟨x22,l8t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x23,l8t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x8 [x6,x22,x23] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x7,x10,x11] [x0,x1,x2,x3,x4,x5,x6] 0 d9 (by simp [n7_10,n7_11,n7_10.symm,n10_11,n7_11.symm,n10_11.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a7_9.symm,a9_10,a9_11])
  obtain rfl := len0 len0x
  change Row G x9 [x7,x10,x11] at r9
  obtain ⟨l10,len0x,r10,o10⟩ := sortedRow x10 [x9,x7,x11] [x0,x1,x2,x3,x4,x5,x6] 1 d10 (by simp [n7_9.symm,n9_11,n7_9,n7_11,n9_11.symm,n7_11.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a9_10.symm,a7_10.symm,a10_11])
  obtain ⟨x24,l10t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x10 [x9,x7,x11,x24] at r10
  obtain ⟨l11,len0x,r11,o11⟩ := sortedRow x11 [x9,x7,x10] [x0,x1,x2,x3,x4,x5,x6] 2 d11 (by simp [n7_9.symm,n9_10,n7_9,n7_10,n9_10.symm,n7_10.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a9_11.symm,a7_11.symm,a10_11.symm])
  obtain ⟨x25,l11t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x26,l11t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x11 [x9,x7,x10,x25,x26] at r11
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_6,gr3_6⟩ := r3.ringPair r6 hn c h (by omega)
  obtain ⟨Pr3_7,gr3_7⟩ := r3.ringPair r7 hn c h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr6_8,gr6_8⟩ := r6.ringPair r8 hn c h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr7_9,gr7_9⟩ := r7.ringPair r9 hn c h (by omega)
  obtain ⟨Pr7_10,gr7_10⟩ := r7.ringPair r10 hn c h (by omega)
  obtain ⟨Pr7_11,gr7_11⟩ := r7.ringPair r11 hn c h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ring hn h (by omega)
  obtain ⟨Pr9_10,gr9_10⟩ := r9.ringPair r10 hn c h (by omega)
  obtain ⟨Pr9_11,gr9_11⟩ := r9.ringPair r11 hn c h (by omega)
  obtain ⟨Pr10_10,gr10_10⟩ := r10.ring hn h (by omega)
  obtain ⟨Pr10_11,gr10_11⟩ := r10.ringPair r11 hn c h (by omega)
  obtain ⟨Pr11_11,gr11_11⟩ := r11.ring hn h (by omega)
  have bad := unsatThirdFB (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x7) (x0 = x9) (x0 = x10) (x0 = x11) (G.Adj x0 x1) (x1 = x3) (x1 = x5) (G.Adj x0 x2) (x2 = x5) (x3 = x5) (G.Adj x0 x4) (x4 = x5) (G.Adj x0 x5) (G.Adj x0 x0) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (x5 = x6) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (x5 = x10) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (x5 = x11) (G.Adj x0 x23) (x1 = x23) (x2 = x23) (x3 = x23) (x4 = x23) (x5 = x23) (x1 = x9) (G.Adj x1 x5) (x3 = x8) (x3 = x9) (G.Adj x3 x5) (G.Adj x3 x6) (x6 = x7) (G.Adj x1 x3) (G.Adj x2 x3) (G.Adj x3 x3) (G.Adj x3 x4) (G.Adj x3 x10) (x6 = x10) (x7 = x10) (G.Adj x3 x11) (x6 = x11) (x7 = x11) (G.Adj x3 x20) (x0 = x20) (x5 = x20) (x6 = x20) (x7 = x20) (G.Adj x3 x21) (x0 = x21) (x5 = x21) (x6 = x21) (x7 = x21) (G.Adj x3 x24) (x0 = x24) (x5 = x24) (x6 = x24) (x7 = x24) (G.Adj x3 x26) (x0 = x26) (x5 = x26) (x6 = x26) (x7 = x26) (x6 = x9) (G.Adj x6 x8) (G.Adj x6 x17) (G.Adj x6 x18) (G.Adj x5 x6) (x5 = x8) (x5 = x17) (x5 = x18) (x5 = x19) (G.Adj x6 x7) (x7 = x8) (x7 = x17) (x7 = x18) (x7 = x19) (G.Adj x6 x11) (x8 = x11) (x11 = x17) (x11 = x18) (x11 = x19) (G.Adj x6 x23) (x8 = x23) (x17 = x23) (x18 = x23) (x19 = x23) (x7 = x9) (x9 = x10) (x9 = x11) (x9 = x20) (x9 = x21) (x10 = x20) (x10 = x21) (x11 = x20) (x11 = x21) (G.Adj x7 x20) (x20 = x21) (G.Adj x7 x21) (G.Adj x5 x7) (x5 = x9) (G.Adj x7 x8) (x8 = x9) (x8 = x10) (x8 = x20) (x8 = x21) (G.Adj x7 x24) (x3 = x24) (x9 = x24) (x10 = x24) (x11 = x24) (x20 = x24) (x21 = x24) (G.Adj x7 x25) (x3 = x25) (x9 = x25) (x10 = x25) (x11 = x25) (x20 = x25) (x21 = x25) (G.Adj x7 x26) (x3 = x26) (x9 = x26) (x10 = x26) (x11 = x26) (x20 = x26) (x21 = x26) (G.Adj x8 x22) (G.Adj x8 x23) (G.Adj x0 x9) (G.Adj x3 x9) (G.Adj x6 x9) (G.Adj x9 x9) (G.Adj x9 x20) (G.Adj x9 x21) (G.Adj x9 x24) (G.Adj x9 x25) (x7 = x25) (G.Adj x9 x26) (G.Adj x10 x24) (G.Adj x1 x10) (x1 = x24) (G.Adj x10 x20) (G.Adj x10 x21) (G.Adj x10 x25) (x24 = x25) (G.Adj x10 x26) (x24 = x26) (G.Adj x11 x25) (x25 = x26) (G.Adj x11 x26) (x0 = x25) (G.Adj x1 x11) (x1 = x25) (x1 = x26) (G.Adj x5 x11) (x5 = x25) (G.Adj x8 x11) (x8 = x25) (x8 = x26) (G.Adj x11 x21) (G.Adj x11 x24) (G.Adj x4 x5) (G.Adj x0 x8) (G.Adj x1 x8) (G.Adj x2 x8) (G.Adj x3 x8) (G.Adj x4 x8) (x1 = x17) (G.Adj x0 x17) (x2 = x17) (x4 = x17) (x1 = x20) (G.Adj x1 x25) (x1 = x21) (G.Adj x1 x26) (x2 = x18) (x2 = x20) (x2 = x26) (G.Adj x2 x25) (x2 = x25) (x2 = x21) (G.Adj x2 x26) (G.Adj x3 x25) (x4 = x18) (x4 = x20) (x4 = x26) (G.Adj x4 x21) (G.Adj x4 x25) (x4 = x25) (x4 = x21) (x5 = x5) (G.Adj x5 x25) (G.Adj x5 x26) (G.Adj x5 x5) (x6 = x6) (G.Adj x6 x6) (x0 = x17) (x0 = x18) (x7 = x7) (G.Adj x7 x7) (x7 = x23) (x0 = x22) (x1 = x22) (x2 = x22) (x3 = x22) (x4 = x22) (x11 = x23) (x9 = x9) (x10 = x10) (G.Adj x10 x10) (x11 = x11) (G.Adj x11 x11) (x20 = x20) (G.Adj x20 x20) (G.Adj x20 x24) (G.Adj x20 x21) (G.Adj x20 x25) (G.Adj x20 x26) (x21 = x21) (G.Adj x21 x24) (G.Adj x21 x21) (G.Adj x21 x25) (G.Adj x21 x26) (x22 = x22) (G.Adj x22 x22) (x23 = x23) (G.Adj x23 x23) (x24 = x24) (G.Adj x24 x24) (G.Adj x24 x25) (G.Adj x24 x26) (x25 = x25) (G.Adj x25 x26) (G.Adj x25 x25) (x26 = x26) (G.Adj x26 x26) (x1 = x18) (Pr3_3 x0) (Pr3_3 x5) (Pr3_3 x6) (Pr3_3 x7) ((Pr3_3 x0 ∧ G.Adj x0 x0)) ((Pr3_3 x6 ∧ G.Adj x0 x6)) ((Pr3_3 x7 ∧ G.Adj x0 x7)) ((Pr3_3 x0 ∧ G.Adj x5 x0)) ((Pr3_3 x5 ∧ G.Adj x5 x5)) ((Pr3_3 x6 ∧ G.Adj x5 x6)) ((Pr3_3 x0 ∧ G.Adj x6 x0)) ((Pr3_3 x5 ∧ G.Adj x6 x5)) ((Pr3_3 x6 ∧ G.Adj x6 x6)) ((Pr3_3 x7 ∧ G.Adj x6 x7)) ((Pr3_3 x0 ∧ G.Adj x7 x0)) ((Pr3_3 x5 ∧ G.Adj x7 x5)) ((Pr3_3 x6 ∧ G.Adj x7 x6)) ((Pr3_3 x7 ∧ G.Adj x7 x7)) (Pr7_11 x3) (Pr7_11 x9) (Pr7_11 x10) (Pr7_11 x11) (Pr7_11 x20) (Pr7_11 x21) (Pr7_11 x7) (Pr7_11 x25) (Pr7_11 x26) ((Pr7_11 x3 ∧ G.Adj x3 x3)) ((Pr7_11 x9 ∧ G.Adj x3 x9)) ((Pr7_11 x9 ∧ G.Adj x3 x9 ∧ x9 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x10 ∧ G.Adj x3 x10)) ((Pr7_11 x10 ∧ G.Adj x3 x10 ∧ x10 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x11 ∧ G.Adj x3 x11)) ((Pr7_11 x20 ∧ G.Adj x3 x20)) ((Pr7_11 x21 ∧ G.Adj x3 x21)) ((Pr7_11 x7 ∧ G.Adj x3 x7)) ((Pr7_11 x7 ∧ G.Adj x3 x7 ∧ x7 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x25 ∧ G.Adj x3 x25 ∧ x25 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x26 ∧ G.Adj x3 x26 ∧ x26 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x3 ∧ G.Adj x9 x3)) ((Pr7_11 x9 ∧ G.Adj x9 x9)) ((Pr7_11 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x11 ∧ G.Adj x9 x11)) ((Pr7_11 x20 ∧ G.Adj x9 x20)) ((Pr7_11 x21 ∧ G.Adj x9 x21)) ((Pr7_11 x7 ∧ G.Adj x9 x7)) ((Pr7_11 x7 ∧ G.Adj x9 x7 ∧ x7 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x25 ∧ G.Adj x9 x25)) ((Pr7_11 x25 ∧ G.Adj x9 x25 ∧ x25 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x26 ∧ G.Adj x9 x26)) ((Pr7_11 x26 ∧ G.Adj x9 x26 ∧ x26 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x3 ∧ G.Adj x10 x3)) ((Pr7_11 x9 ∧ G.Adj x10 x9)) ((Pr7_11 x9 ∧ G.Adj x10 x9 ∧ x9 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x10 ∧ G.Adj x10 x10)) ((Pr7_11 x10 ∧ G.Adj x10 x10 ∧ x10 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x11 ∧ G.Adj x10 x11)) ((Pr7_11 x20 ∧ G.Adj x10 x20)) ((Pr7_11 x21 ∧ G.Adj x10 x21)) ((Pr7_11 x7 ∧ G.Adj x10 x7)) ((Pr7_11 x7 ∧ G.Adj x10 x7 ∧ x7 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x25 ∧ G.Adj x10 x25)) ((Pr7_11 x25 ∧ G.Adj x10 x25 ∧ x25 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x26 ∧ G.Adj x10 x26)) ((Pr7_11 x26 ∧ G.Adj x10 x26 ∧ x26 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x3 ∧ G.Adj x20 x3)) ((Pr7_11 x9 ∧ G.Adj x20 x9)) ((Pr7_11 x9 ∧ G.Adj x20 x9 ∧ x9 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x10 ∧ G.Adj x20 x10)) ((Pr7_11 x10 ∧ G.Adj x20 x10 ∧ x10 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x11 ∧ G.Adj x20 x11)) ((Pr7_11 x20 ∧ G.Adj x20 x20)) ((Pr7_11 x21 ∧ G.Adj x20 x21)) ((Pr7_11 x7 ∧ G.Adj x20 x7)) ((Pr7_11 x7 ∧ G.Adj x20 x7 ∧ x7 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x25 ∧ G.Adj x20 x25 ∧ x25 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x26 ∧ G.Adj x20 x26 ∧ x26 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x3 ∧ G.Adj x21 x3)) ((Pr7_11 x9 ∧ G.Adj x21 x9)) ((Pr7_11 x9 ∧ G.Adj x21 x9 ∧ x9 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x10 ∧ G.Adj x21 x10)) ((Pr7_11 x10 ∧ G.Adj x21 x10 ∧ x10 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x11 ∧ G.Adj x21 x11)) ((Pr7_11 x20 ∧ G.Adj x21 x20)) ((Pr7_11 x21 ∧ G.Adj x21 x21)) ((Pr7_11 x7 ∧ G.Adj x21 x7)) ((Pr7_11 x7 ∧ G.Adj x21 x7 ∧ x7 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x25 ∧ G.Adj x21 x25)) ((Pr7_11 x25 ∧ G.Adj x21 x25 ∧ x25 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x26 ∧ G.Adj x21 x26 ∧ x26 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x3 ∧ G.Adj x25 x3)) ((Pr7_11 x9 ∧ G.Adj x25 x9)) ((Pr7_11 x9 ∧ G.Adj x25 x9 ∧ x9 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x10 ∧ G.Adj x25 x10)) ((Pr7_11 x10 ∧ G.Adj x25 x10 ∧ x10 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x11 ∧ G.Adj x25 x11)) ((Pr7_11 x20 ∧ G.Adj x25 x20)) ((Pr7_11 x21 ∧ G.Adj x25 x21)) ((Pr7_11 x7 ∧ G.Adj x25 x7)) ((Pr7_11 x7 ∧ G.Adj x25 x7 ∧ x7 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x25 ∧ G.Adj x25 x25)) ((Pr7_11 x25 ∧ G.Adj x25 x25 ∧ x25 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x26 ∧ G.Adj x25 x26 ∧ x26 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x3 ∧ G.Adj x26 x3)) ((Pr7_11 x9 ∧ G.Adj x26 x9)) ((Pr7_11 x9 ∧ G.Adj x26 x9 ∧ x9 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x10 ∧ G.Adj x26 x10)) ((Pr7_11 x10 ∧ G.Adj x26 x10 ∧ x10 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x11 ∧ G.Adj x26 x11)) ((Pr7_11 x20 ∧ G.Adj x26 x20)) ((Pr7_11 x21 ∧ G.Adj x26 x21)) ((Pr7_11 x7 ∧ G.Adj x26 x7)) ((Pr7_11 x7 ∧ G.Adj x26 x7 ∧ x7 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x25 ∧ G.Adj x26 x25)) ((Pr7_11 x25 ∧ G.Adj x26 x25 ∧ x25 ∉ [x3,x9,x10,x11,x20,x21])) ((Pr7_11 x26 ∧ G.Adj x26 x26)) ((Pr7_11 x26 ∧ G.Adj x26 x26 ∧ x26 ∉ [x3,x9,x10,x11,x20,x21])) (Pr8_8 x6) (Pr8_8 x22) (Pr8_8 x23) ((Pr8_8 x6 ∧ G.Adj x6 x6)) ((Pr8_8 x23 ∧ G.Adj x6 x23)) ((Pr8_8 x22 ∧ G.Adj x22 x22)) ((Pr8_8 x23 ∧ G.Adj x22 x23)) ((Pr8_8 x6 ∧ G.Adj x23 x6)) ((Pr8_8 x23 ∧ G.Adj x23 x23)) (Pr9_10 x7) (Pr9_10 x10) (Pr9_10 x11) (Pr9_10 x9) (Pr9_10 x24) ((Pr9_10 x7 ∧ G.Adj x7 x7)) ((Pr9_10 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x7,x10,x11])) ((Pr9_10 x11 ∧ G.Adj x7 x11)) ((Pr9_10 x11 ∧ G.Adj x7 x11 ∧ x11 ∉ [x7,x10,x11])) ((Pr9_10 x9 ∧ G.Adj x7 x9)) ((Pr9_10 x9 ∧ G.Adj x7 x9 ∧ x9 ∉ [x7,x10,x11])) ((Pr9_10 x24 ∧ G.Adj x7 x24)) ((Pr9_10 x24 ∧ G.Adj x7 x24 ∧ x24 ∉ [x7,x10,x11])) ((Pr9_10 x10 ∧ G.Adj x11 x10)) ((Pr9_10 x11 ∧ G.Adj x11 x11)) ((Pr9_10 x11 ∧ G.Adj x11 x11 ∧ x11 ∉ [x7,x10,x11])) ((Pr9_10 x9 ∧ G.Adj x11 x9)) ((Pr9_10 x9 ∧ G.Adj x11 x9 ∧ x9 ∉ [x7,x10,x11])) ((Pr9_10 x24 ∧ G.Adj x11 x24)) ((Pr9_10 x24 ∧ G.Adj x11 x24 ∧ x24 ∉ [x7,x10,x11])) ((Pr9_10 x10 ∧ G.Adj x24 x10)) ((Pr9_10 x11 ∧ G.Adj x24 x11)) ((Pr9_10 x11 ∧ G.Adj x24 x11 ∧ x11 ∉ [x7,x10,x11])) ((Pr9_10 x9 ∧ G.Adj x24 x9)) ((Pr9_10 x9 ∧ G.Adj x24 x9 ∧ x9 ∉ [x7,x10,x11])) ((Pr9_10 x24 ∧ G.Adj x24 x24)) ((Pr9_10 x24 ∧ G.Adj x24 x24 ∧ x24 ∉ [x7,x10,x11])) (Pr10_11 x9) (Pr10_11 x7) (Pr10_11 x11) (Pr10_11 x24) (Pr10_11 x10) (Pr10_11 x25) (Pr10_11 x26) ((Pr10_11 x9 ∧ G.Adj x9 x9)) ((Pr10_11 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x9,x7,x11,x24])) ((Pr10_11 x11 ∧ G.Adj x9 x11)) ((Pr10_11 x24 ∧ G.Adj x9 x24)) ((Pr10_11 x10 ∧ G.Adj x9 x10)) ((Pr10_11 x10 ∧ G.Adj x9 x10 ∧ x10 ∉ [x9,x7,x11,x24])) ((Pr10_11 x25 ∧ G.Adj x9 x25)) ((Pr10_11 x25 ∧ G.Adj x9 x25 ∧ x25 ∉ [x9,x7,x11,x24])) ((Pr10_11 x26 ∧ G.Adj x9 x26)) ((Pr10_11 x26 ∧ G.Adj x9 x26 ∧ x26 ∉ [x9,x7,x11,x24])) ((Pr10_11 x9 ∧ G.Adj x7 x9)) ((Pr10_11 x9 ∧ G.Adj x7 x9 ∧ x9 ∉ [x9,x7,x11,x24])) ((Pr10_11 x7 ∧ G.Adj x7 x7)) ((Pr10_11 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x9,x7,x11,x24])) ((Pr10_11 x11 ∧ G.Adj x7 x11)) ((Pr10_11 x24 ∧ G.Adj x7 x24)) ((Pr10_11 x10 ∧ G.Adj x7 x10)) ((Pr10_11 x10 ∧ G.Adj x7 x10 ∧ x10 ∉ [x9,x7,x11,x24])) ((Pr10_11 x25 ∧ G.Adj x7 x25)) ((Pr10_11 x25 ∧ G.Adj x7 x25 ∧ x25 ∉ [x9,x7,x11,x24])) ((Pr10_11 x26 ∧ G.Adj x7 x26)) ((Pr10_11 x26 ∧ G.Adj x7 x26 ∧ x26 ∉ [x9,x7,x11,x24])) ((Pr10_11 x9 ∧ G.Adj x24 x9)) ((Pr10_11 x9 ∧ G.Adj x24 x9 ∧ x9 ∉ [x9,x7,x11,x24])) ((Pr10_11 x7 ∧ G.Adj x24 x7)) ((Pr10_11 x7 ∧ G.Adj x24 x7 ∧ x7 ∉ [x9,x7,x11,x24])) ((Pr10_11 x11 ∧ G.Adj x24 x11)) ((Pr10_11 x24 ∧ G.Adj x24 x24)) ((Pr10_11 x10 ∧ G.Adj x24 x10)) ((Pr10_11 x10 ∧ G.Adj x24 x10 ∧ x10 ∉ [x9,x7,x11,x24])) ((Pr10_11 x25 ∧ G.Adj x24 x25)) ((Pr10_11 x25 ∧ G.Adj x24 x25 ∧ x25 ∉ [x9,x7,x11,x24])) ((Pr10_11 x26 ∧ G.Adj x24 x26 ∧ x26 ∉ [x9,x7,x11,x24])) ((Pr10_11 x9 ∧ G.Adj x25 x9)) ((Pr10_11 x9 ∧ G.Adj x25 x9 ∧ x9 ∉ [x9,x7,x11,x24])) ((Pr10_11 x7 ∧ G.Adj x25 x7)) ((Pr10_11 x7 ∧ G.Adj x25 x7 ∧ x7 ∉ [x9,x7,x11,x24])) ((Pr10_11 x11 ∧ G.Adj x25 x11)) ((Pr10_11 x24 ∧ G.Adj x25 x24)) ((Pr10_11 x10 ∧ G.Adj x25 x10)) ((Pr10_11 x10 ∧ G.Adj x25 x10 ∧ x10 ∉ [x9,x7,x11,x24])) ((Pr10_11 x25 ∧ G.Adj x25 x25)) ((Pr10_11 x25 ∧ G.Adj x25 x25 ∧ x25 ∉ [x9,x7,x11,x24])) ((Pr10_11 x26 ∧ G.Adj x25 x26)) ((Pr10_11 x26 ∧ G.Adj x25 x26 ∧ x26 ∉ [x9,x7,x11,x24])) ((Pr10_11 x9 ∧ G.Adj x26 x9)) ((Pr10_11 x9 ∧ G.Adj x26 x9 ∧ x9 ∉ [x9,x7,x11,x24])) ((Pr10_11 x7 ∧ G.Adj x26 x7)) ((Pr10_11 x7 ∧ G.Adj x26 x7 ∧ x7 ∉ [x9,x7,x11,x24])) ((Pr10_11 x11 ∧ G.Adj x26 x11)) ((Pr10_11 x24 ∧ G.Adj x26 x24)) ((Pr10_11 x10 ∧ G.Adj x26 x10)) ((Pr10_11 x10 ∧ G.Adj x26 x10 ∧ x10 ∉ [x9,x7,x11,x24])) ((Pr10_11 x25 ∧ G.Adj x26 x25)) ((Pr10_11 x25 ∧ G.Adj x26 x25 ∧ x25 ∉ [x9,x7,x11,x24])) ((Pr10_11 x26 ∧ G.Adj x26 x26)) ((Pr10_11 x26 ∧ G.Adj x26 x26 ∧ x26 ∉ [x9,x7,x11,x24]))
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
(fun z => n0_7 z))
(combine
(fun z => n0_9 z)
(combine
(fun z => n0_10 z)
(fun z => n0_11 z)))))
(combine
(combine
(combine
(fun z => z (r0.edge 0 (of_decide_eq_true rfl)))
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 1 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => r0.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r0.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => r0.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 4 (of_decide_eq_true rfl))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))
(combine
(combine
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => n1_6 z)
(combine
(fun z => n1_7 z)
(fun z => n1_9 z)))))
(combine
(combine
(combine
(fun z => n1_10 z)
(fun z => n1_11 z))
(combine
(fun z => z (r1.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => n2_6 z)
(fun z => n2_7 z))))
(combine
(combine
(fun z => n2_10 z)
(fun z => n2_11 z))
(combine
(fun z => n3_6 z)
(combine
(fun z => n3_7 z)
(fun z => n3_8 z)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => n3_9 z)
(fun z => n3_10 z))
(combine
(fun z => n3_11 z)
(fun z => z (r3.edge 1 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => r3.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r3.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => r3.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r3.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r3.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r3.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r3.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r3.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r3.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))
(combine
(combine
(fun z => noMem ((r3.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r3.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r3.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r3.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => n4_6 z))))))
(combine
(combine
(combine
(combine
(fun z => n4_7 z)
(fun z => n4_10 z))
(combine
(fun z => n4_11 z)
(fun z => n6_9 z)))
(combine
(combine
(fun z => n6_10 z)
(fun z => z (r6.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => z (r6.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => z (r6.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r6.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => noMem ((r6.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r6.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r6.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => n7_8 z)
(fun z => n7_9 z))))
(combine
(combine
(fun z => n7_10 z)
(fun z => n7_11 z))
(combine
(fun z => r7.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r7.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r7.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => r7.ne 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r7.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r7.ne 2 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r7.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r7.ne 3 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r7.edge 4 (of_decide_eq_true rfl))))
(combine
(fun z => r7.ne 4 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r7.edge 5 (of_decide_eq_true rfl)))
(fun z => noMem ((r7.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(fun z => noMem ((r7.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r7.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r7.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => noMem ((r7.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))))
(combine
(combine
(fun z => noMem ((r7.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => n8_10 z))
(combine
(fun z => n8_11 z)
(combine
(fun z => z (r8.edge 1 (of_decide_eq_true rfl)))
(fun z => z (r8.edge 2 (of_decide_eq_true rfl))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r9.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r9.adj x3).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r9.adj x6).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r9.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(combine
(fun z => noMem ((r9.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r9.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r9.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r9.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r9.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))))
(combine
(combine
(combine
(fun z => r10.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r10.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r10.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r10.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r10.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r10.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r10.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r10.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r10.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r10.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => r11.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r11.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r11.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r11.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r11.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r11.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r11.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => r11.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r11.edge 4 (of_decide_eq_true rfl)))))))
(combine
(combine
(combine
(fun z => noMem ((r11.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r11.adj x3).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r11.adj x5).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x8).mp (z.1).symm) (allC (z.2.1) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r11.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => off5 z)
(combine
(fun z => nt0 x8 z d8)
(fun z => nt1 x8 z d8))))))
(combine
(combine
(combine
(combine
(fun z => nt2 x8 z d8)
(fun z => nt3 x8 z d8))
(combine
(fun z => nt4 x8 z d8)
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.1.ne z.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))))
(combine
(combine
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
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => noMem (o6 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o6 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))
(combine
(fun z => noMem (o6 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem (o6 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o6 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem (o6 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem (o7 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o7 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o7 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(combine
(fun z => noMem (o7 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o7 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem (o8 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem (o11 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o11 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))))))
(combine
(combine
(combine
(combine
(fun z => noMem (o11 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o11 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => noMem (o11 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o11 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))
(combine
(combine
(fun z => noMem (o11 0 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => deny gr3_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => gr3_3.blockOne x0 z.1 x5 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => gr3_3.blockOne x5 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr3_3.blockOne x6 z.1 x5 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr3_3.blockOne x6 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr3_3.blockOne x7 z.1 x5 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => gr3_3.blockOne x7 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => deny gr7_11.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr7_11.block x3 z.1 x20 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr7_11.block x3 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr7_11.block x9 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))))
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))))))
(combine
(combine
(combine
(combine
(fun z => gr7_11.block x10 z.1 x20 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr7_11.block x10 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr7_11.outside x11 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr7_11.block x20 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr7_11.block x20 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr7_11.block x21 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr7_11.block x21 z.1 x20 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr7_11.outside x7 z.1 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))
(combine
(fun z => gr7_11.block x25 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr7_11.block x25 z.1 x20 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr7_11.block x25 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr7_11.block x26 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr7_11.block x26 z.1 x20 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => deny gr8_8.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr8_8.blockOne x6 z.1 x22 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => gr8_8.blockOne x22 z.1 x6 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => gr8_8.blockOne x23 z.1 x22 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => deny gr9_10.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => gr9_10.block x7 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr9_10.outside x10 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr9_10.block x11 z.1 x7 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => gr9_10.outside x9 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr9_10.block x24 z.1 x7 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => deny gr10_11.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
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
(fun z => gr10_11.block x9 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr10_11.block x7 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(fun z => gr10_11.block x7 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr10_11.block x7 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(fun z => gr10_11.outside x11 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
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
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => gr10_11.block x24 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => gr10_11.block x24 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr10_11.block x24 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(fun z => gr10_11.outside x10 z.1 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => gr10_11.block x25 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr10_11.block x25 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr10_11.block x25 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr10_11.block x26 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr10_11.block x26 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr10_11.block x26 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))))))))))
end NineQuarters
