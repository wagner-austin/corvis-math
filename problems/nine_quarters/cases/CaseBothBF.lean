import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatBothBF (include_str "CaseBothBF.cnf") (include_str "CaseBothBF.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeBothBF (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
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
    (a1_6 : G.Adj x1 x6)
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
    (a2_7 : G.Adj x2 x7)
    (n2_8 : x2 ≠ x8)
    (n2_9 : x2 ≠ x9)
    (n2_10 : x2 ≠ x10)
    (n2_11 : x2 ≠ x11)
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (a3_5 : G.Adj x3 x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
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
    (d6 : G.degree x6 = 6)
    (n6_7 : x6 ≠ x7)
    (n6_8 : x6 ≠ x8)
    (a6_8 : G.Adj x6 x8)
    (n6_9 : x6 ≠ x9)
    (n6_10 : x6 ≠ x10)
    (n6_11 : x6 ≠ x11)
    (d7 : G.degree x7 = 5)
    (n7_8 : x7 ≠ x8)
    (n7_9 : x7 ≠ x9)
    (n7_11 : x7 ≠ x11)
    (a7_11 : G.Adj x7 x11)
    (d8 : G.degree x8 = 3)
    (n8_9 : x8 ≠ x9)
    (a8_9 : G.Adj x8 x9)
    (n8_10 : x8 ≠ x10)
    (a8_10 : G.Adj x8 x10)
    (d9 : G.degree x9 = 4)
    (n9_10 : x9 ≠ x10)
    (n9_11 : x9 ≠ x11)
    (d10 : G.degree x10 = 5)
    (n10_11 : x10 ≠ x11)
    (d11 : G.degree x11 = 3)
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
  have a6_9 := degree_three_triangle (by omega) h.one d8 a6_8.symm a8_9 n6_9
  have a6_10 := degree_three_triangle (by omega) h.one d8 a6_8.symm a8_10 n6_10
  have a9_10 := degree_three_triangle (by omega) h.one d8 a8_9 a8_10 n9_10
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5] [x6] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_2.symm,n2_3,n2_4,n2_5,n1_3.symm,n2_3.symm,n3_4,n3_5,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4,x5] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x2,x5,x6] [x3,x4] 0 d1 (by simp [n0_2,n0_5,n0_6,n0_2.symm,n2_5,n2_6,n0_5.symm,n2_5.symm,n5_6,n0_6.symm,n2_6.symm,n5_6.symm]) (by simp [n3_4]) (by simp [a0_1.symm,a1_2,a1_5,a1_6])
  obtain rfl := len0 len0x
  change Row G x1 [x0,x2,x5,x6] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x1,x5,x7] [x3,x4,x6] 0 d2 (by simp [n0_1,n0_5,n0_7,n0_1.symm,n1_5,n1_7,n0_5.symm,n1_5.symm,n5_7,n0_7.symm,n1_7.symm,n5_7.symm]) (by simp [n3_4,n3_6,n4_6]) (by simp [a0_2.symm,a1_2.symm,a2_5,a2_7])
  obtain rfl := len0 len0x
  change Row G x2 [x0,x1,x5,x7] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x5] [x1,x2,x4,x6] 2 d3 (by simp [n0_5,n0_5.symm]) (by simp [n1_2,n1_4,n1_6,n2_4,n2_6,n4_6]) (by simp [a0_3.symm,a3_5])
  obtain ⟨x12,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x13,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x0,x5,x12,x13] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3,x5,x6] 3 d4 (by simp []) (by simp [n1_2,n1_3,n1_5,n1_6,n2_3,n2_5,n2_6,n3_5,n3_6,n5_6]) (by simp [a0_4.symm])
  obtain ⟨x14,l4t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x15,l4t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x16,l4t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x4 [x0,x14,x15,x16] at r4
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x1,x8,x9,x10] [x0,x2,x3,x4,x5] 2 d6 (by simp [n1_8,n1_9,n1_10,n1_8.symm,n8_9,n8_10,n1_9.symm,n8_9.symm,n9_10,n1_10.symm,n8_10.symm,n9_10.symm]) (by simp [n0_2,n0_3,n0_4,n0_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a1_6.symm,a6_8,a6_9,a6_10])
  obtain ⟨x17,l6t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x18,l6t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x6 [x1,x8,x9,x10,x17,x18] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x2,x11] [x0,x1,x3,x4,x5,x6] 3 d7 (by simp [n2_11,n2_11.symm]) (by simp [n0_1,n0_3,n0_4,n0_5,n0_6,n1_3,n1_4,n1_5,n1_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a2_7.symm,a7_11])
  obtain ⟨x19,l7t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x20,l7t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x21,l7t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x7 [x2,x11,x19,x20,x21] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x6,x9,x10] [x0,x1,x2,x3,x4,x5] 0 d8 (by simp [n6_9,n6_10,n6_9.symm,n9_10,n6_10.symm,n9_10.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a6_8.symm,a8_9,a8_10])
  obtain rfl := len0 len0x
  change Row G x8 [x6,x9,x10] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x8,x6,x10] [x0,x1,x2,x3,x4,x5] 1 d9 (by simp [n6_8.symm,n8_10,n6_8,n6_10,n8_10.symm,n6_10.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a8_9.symm,a6_9.symm,a9_10])
  obtain ⟨x22,l9t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x9 [x8,x6,x10,x22] at r9
  obtain ⟨l10,len0x,r10,o10⟩ := sortedRow x10 [x8,x6,x9] [x0,x1,x2,x3,x4,x5] 2 d10 (by simp [n6_8.symm,n8_9,n6_8,n6_9,n8_9.symm,n6_9.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a8_10.symm,a6_10.symm,a9_10.symm])
  obtain ⟨x23,l10t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x24,l10t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x10 [x8,x6,x9,x23,x24] at r10
  obtain ⟨l11,len0x,r11,o11⟩ := sortedRow x11 [x7] [x0,x1,x2,x3,x4,x5,x6] 2 d11 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a7_11.symm])
  obtain ⟨x25,l11t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x26,l11t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x11 [x7,x25,x26] at r11
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_6,gr1_6⟩ := r1.ringPair r6 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_7,gr2_7⟩ := r2.ringPair r7 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr6_8,gr6_8⟩ := r6.ringPair r8 hn c h (by omega)
  obtain ⟨Pr6_9,gr6_9⟩ := r6.ringPair r9 hn c h (by omega)
  obtain ⟨Pr6_10,gr6_10⟩ := r6.ringPair r10 hn c h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr7_11,gr7_11⟩ := r7.ringPair r11 hn c h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr8_9,gr8_9⟩ := r8.ringPair r9 hn c h (by omega)
  obtain ⟨Pr8_10,gr8_10⟩ := r8.ringPair r10 hn c h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ring hn h (by omega)
  obtain ⟨Pr9_10,gr9_10⟩ := r9.ringPair r10 hn c h (by omega)
  obtain ⟨Pr10_10,gr10_10⟩ := r10.ring hn h (by omega)
  obtain ⟨Pr11_11,gr11_11⟩ := r11.ring hn h (by omega)
  have bad := unsatBothBF (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x7) (x0 = x8) (x0 = x9) (x0 = x10) (x1 = x2) (x1 = x3) (x1 = x4) (x1 = x5) (x2 = x3) (x2 = x4) (x2 = x5) (G.Adj x0 x3) (x3 = x5) (G.Adj x0 x4) (x4 = x5) (G.Adj x0 x5) (G.Adj x0 x0) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (x5 = x6) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (x5 = x9) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (x5 = x10) (G.Adj x0 x26) (x1 = x26) (x2 = x26) (x3 = x26) (x4 = x26) (x5 = x26) (x1 = x8) (G.Adj x1 x5) (G.Adj x1 x1) (G.Adj x1 x3) (G.Adj x1 x4) (G.Adj x1 x7) (x6 = x7) (x2 = x8) (G.Adj x2 x5) (G.Adj x2 x2) (G.Adj x2 x3) (G.Adj x2 x4) (G.Adj x2 x6) (x3 = x8) (x3 = x11) (G.Adj x3 x5) (x6 = x11) (G.Adj x6 x17) (G.Adj x3 x6) (x3 = x17) (x3 = x18) (G.Adj x5 x6) (x5 = x8) (x5 = x17) (x5 = x18) (G.Adj x6 x7) (x7 = x8) (x7 = x9) (x7 = x10) (x7 = x17) (x7 = x18) (G.Adj x7 x19) (G.Adj x7 x20) (G.Adj x3 x7) (x3 = x19) (x3 = x20) (x3 = x21) (G.Adj x5 x7) (x5 = x11) (x5 = x19) (x5 = x20) (x5 = x21) (G.Adj x7 x8) (x8 = x11) (x8 = x19) (x8 = x20) (x8 = x21) (G.Adj x7 x25) (x2 = x25) (x11 = x25) (x19 = x25) (x20 = x25) (x21 = x25) (G.Adj x7 x26) (x11 = x26) (x19 = x26) (x20 = x26) (x21 = x26) (G.Adj x8 x10) (G.Adj x0 x8) (G.Adj x8 x11) (x9 = x11) (x10 = x11) (G.Adj x8 x20) (x6 = x20) (x9 = x20) (x10 = x20) (x0 = x22) (G.Adj x1 x9) (x1 = x22) (x0 = x23) (x0 = x24) (G.Adj x2 x10) (x2 = x23) (x2 = x24) (G.Adj x3 x10) (x3 = x23) (x3 = x24) (G.Adj x11 x25) (x25 = x26) (G.Adj x11 x26) (G.Adj x3 x4) (G.Adj x4 x5) (G.Adj x0 x11) (G.Adj x1 x11) (G.Adj x2 x11) (G.Adj x3 x11) (G.Adj x4 x11) (x0 = x0) (G.Adj x0 x17) (x4 = x17) (x4 = x20) (G.Adj x0 x20) (x1 = x1) (x2 = x2) (x3 = x3) (G.Adj x3 x3) (x3 = x25) (x4 = x4) (G.Adj x4 x4) (x5 = x5) (G.Adj x5 x5) (x6 = x6) (G.Adj x6 x6) (x0 = x17) (x2 = x17) (x7 = x7) (G.Adj x7 x7) (x0 = x19) (x1 = x19) (x0 = x20) (x1 = x20) (x8 = x26) (G.Adj x8 x25) (x0 = x25) (x1 = x25) (x4 = x25) (x25 = x25) (G.Adj x25 x25) (x26 = x26) (G.Adj x26 x26) (Pr0_1 x1) (Pr0_1 x2) (Pr0_1 x3) (Pr0_1 x4) (Pr0_1 x5) (Pr0_1 x0) (Pr0_1 x6) ((Pr0_1 x1 ∧ G.Adj x2 x1)) ((Pr0_1 x2 ∧ G.Adj x2 x2)) ((Pr0_1 x2 ∧ G.Adj x2 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x2 x3)) ((Pr0_1 x4 ∧ G.Adj x2 x4)) ((Pr0_1 x0 ∧ G.Adj x2 x0)) ((Pr0_1 x0 ∧ G.Adj x2 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x6 ∧ G.Adj x2 x6)) ((Pr0_1 x6 ∧ G.Adj x2 x6 ∧ x6 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x3 x1)) ((Pr0_1 x2 ∧ G.Adj x3 x2)) ((Pr0_1 x2 ∧ G.Adj x3 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x3 x3)) ((Pr0_1 x4 ∧ G.Adj x3 x4)) ((Pr0_1 x0 ∧ G.Adj x3 x0)) ((Pr0_1 x0 ∧ G.Adj x3 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x6 ∧ G.Adj x3 x6)) ((Pr0_1 x6 ∧ G.Adj x3 x6 ∧ x6 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x4 x1)) ((Pr0_1 x2 ∧ G.Adj x4 x2)) ((Pr0_1 x2 ∧ G.Adj x4 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x4 x3)) ((Pr0_1 x4 ∧ G.Adj x4 x4)) ((Pr0_1 x5 ∧ G.Adj x4 x5)) ((Pr0_1 x5 ∧ G.Adj x4 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x0 ∧ G.Adj x4 x0)) ((Pr0_1 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x5 x1)) ((Pr0_1 x2 ∧ G.Adj x5 x2)) ((Pr0_1 x2 ∧ G.Adj x5 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x5 x3)) ((Pr0_1 x4 ∧ G.Adj x5 x4)) ((Pr0_1 x5 ∧ G.Adj x5 x5)) ((Pr0_1 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x0 ∧ G.Adj x5 x0)) ((Pr0_1 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x6 ∧ G.Adj x5 x6)) ((Pr0_1 x6 ∧ G.Adj x5 x6 ∧ x6 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x6 x1)) ((Pr0_1 x2 ∧ G.Adj x6 x2)) ((Pr0_1 x2 ∧ G.Adj x6 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x6 x3)) ((Pr0_1 x4 ∧ G.Adj x6 x4)) ((Pr0_1 x0 ∧ G.Adj x6 x0)) ((Pr0_1 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x6 ∧ G.Adj x6 x6)) ((Pr0_1 x6 ∧ G.Adj x6 x6 ∧ x6 ∉ [x1,x2,x3,x4,x5])) (Pr0_2 x1) (Pr0_2 x2) (Pr0_2 x3) (Pr0_2 x4) (Pr0_2 x5) (Pr0_2 x0) (Pr0_2 x7) ((Pr0_2 x1 ∧ G.Adj x1 x1)) ((Pr0_2 x1 ∧ G.Adj x1 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x1 x2)) ((Pr0_2 x3 ∧ G.Adj x1 x3)) ((Pr0_2 x4 ∧ G.Adj x1 x4)) ((Pr0_2 x0 ∧ G.Adj x1 x0)) ((Pr0_2 x0 ∧ G.Adj x1 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x7 ∧ G.Adj x1 x7)) ((Pr0_2 x7 ∧ G.Adj x1 x7 ∧ x7 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x1 ∧ G.Adj x3 x1)) ((Pr0_2 x1 ∧ G.Adj x3 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x3 x2)) ((Pr0_2 x3 ∧ G.Adj x3 x3)) ((Pr0_2 x4 ∧ G.Adj x3 x4)) ((Pr0_2 x0 ∧ G.Adj x3 x0)) ((Pr0_2 x0 ∧ G.Adj x3 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x7 ∧ G.Adj x3 x7)) ((Pr0_2 x7 ∧ G.Adj x3 x7 ∧ x7 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x1 ∧ G.Adj x4 x1)) ((Pr0_2 x1 ∧ G.Adj x4 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x4 x2)) ((Pr0_2 x3 ∧ G.Adj x4 x3)) ((Pr0_2 x4 ∧ G.Adj x4 x4)) ((Pr0_2 x5 ∧ G.Adj x4 x5)) ((Pr0_2 x5 ∧ G.Adj x4 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x0 ∧ G.Adj x4 x0)) ((Pr0_2 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x5 x2)) ((Pr0_2 x3 ∧ G.Adj x5 x3)) ((Pr0_2 x4 ∧ G.Adj x5 x4)) ((Pr0_2 x5 ∧ G.Adj x5 x5)) ((Pr0_2 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x0 ∧ G.Adj x5 x0)) ((Pr0_2 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x7 ∧ G.Adj x5 x7)) ((Pr0_2 x7 ∧ G.Adj x5 x7 ∧ x7 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x1 ∧ G.Adj x7 x1)) ((Pr0_2 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x7 x2)) ((Pr0_2 x3 ∧ G.Adj x7 x3)) ((Pr0_2 x4 ∧ G.Adj x7 x4)) ((Pr0_2 x0 ∧ G.Adj x7 x0)) ((Pr0_2 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x7 ∧ G.Adj x7 x7)) ((Pr0_2 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x1,x2,x3,x4,x5])) (Pr1_2 x0) (Pr1_2 x2) (Pr1_2 x5) (Pr1_2 x6) (Pr1_2 x1) (Pr1_2 x7) ((Pr1_2 x0 ∧ G.Adj x0 x0)) ((Pr1_2 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x2,x5,x6])) ((Pr1_2 x2 ∧ G.Adj x0 x2)) ((Pr1_2 x6 ∧ G.Adj x0 x6)) ((Pr1_2 x1 ∧ G.Adj x0 x1)) ((Pr1_2 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x2,x5,x6])) ((Pr1_2 x7 ∧ G.Adj x0 x7)) ((Pr1_2 x7 ∧ G.Adj x0 x7 ∧ x7 ∉ [x0,x2,x5,x6])) ((Pr1_2 x0 ∧ G.Adj x5 x0)) ((Pr1_2 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x0,x2,x5,x6])) ((Pr1_2 x2 ∧ G.Adj x5 x2)) ((Pr1_2 x5 ∧ G.Adj x5 x5)) ((Pr1_2 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x0,x2,x5,x6])) ((Pr1_2 x6 ∧ G.Adj x5 x6)) ((Pr1_2 x1 ∧ G.Adj x5 x1)) ((Pr1_2 x1 ∧ G.Adj x5 x1 ∧ x1 ∉ [x0,x2,x5,x6])) ((Pr1_2 x7 ∧ G.Adj x5 x7)) ((Pr1_2 x7 ∧ G.Adj x5 x7 ∧ x7 ∉ [x0,x2,x5,x6])) ((Pr1_2 x0 ∧ G.Adj x6 x0)) ((Pr1_2 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x0,x2,x5,x6])) ((Pr1_2 x2 ∧ G.Adj x6 x2)) ((Pr1_2 x5 ∧ G.Adj x6 x5)) ((Pr1_2 x5 ∧ G.Adj x6 x5 ∧ x5 ∉ [x0,x2,x5,x6])) ((Pr1_2 x6 ∧ G.Adj x6 x6)) ((Pr1_2 x1 ∧ G.Adj x6 x1)) ((Pr1_2 x1 ∧ G.Adj x6 x1 ∧ x1 ∉ [x0,x2,x5,x6])) ((Pr1_2 x7 ∧ G.Adj x6 x7)) ((Pr1_2 x7 ∧ G.Adj x6 x7 ∧ x7 ∉ [x0,x2,x5,x6])) ((Pr1_2 x0 ∧ G.Adj x7 x0)) ((Pr1_2 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x0,x2,x5,x6])) ((Pr1_2 x2 ∧ G.Adj x7 x2)) ((Pr1_2 x5 ∧ G.Adj x7 x5)) ((Pr1_2 x5 ∧ G.Adj x7 x5 ∧ x5 ∉ [x0,x2,x5,x6])) ((Pr1_2 x6 ∧ G.Adj x7 x6)) ((Pr1_2 x1 ∧ G.Adj x7 x1)) ((Pr1_2 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x0,x2,x5,x6])) ((Pr1_2 x7 ∧ G.Adj x7 x7)) ((Pr1_2 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x0,x2,x5,x6])) (Pr11_11 x7) (Pr11_11 x25) (Pr11_11 x26) ((Pr11_11 x7 ∧ G.Adj x7 x7)) ((Pr11_11 x26 ∧ G.Adj x7 x26)) ((Pr11_11 x7 ∧ G.Adj x25 x7)) ((Pr11_11 x25 ∧ G.Adj x25 x25)) ((Pr11_11 x26 ∧ G.Adj x25 x26)) ((Pr11_11 x7 ∧ G.Adj x26 x7)) ((Pr11_11 x25 ∧ G.Adj x26 x25)) ((Pr11_11 x26 ∧ G.Adj x26 x26))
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
(fun z => n0_8 z)
(combine
(fun z => n0_9 z)
(fun z => n0_10 z)))))
(combine
(combine
(combine
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 2 (of_decide_eq_true rfl)))))
(combine
(fun z => r0.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r0.edge 3 (of_decide_eq_true rfl)))
(fun z => r0.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => z (r0.edge 4 (of_decide_eq_true rfl)))
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))))
(combine
(combine
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r0.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => n1_6 z)))
(combine
(fun z => n1_7 z)
(combine
(fun z => n1_8 z)
(fun z => n1_9 z)))))
(combine
(combine
(combine
(fun z => n1_10 z)
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r1.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => r1.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r1.adj x1).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r1.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r1.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r1.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(fun z => n2_7 z)
(combine
(fun z => n2_8 z)
(fun z => n2_9 z)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => n2_10 z)
(fun z => z (r2.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => r2.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => noMem ((r2.adj x2).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r2.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r2.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r2.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => n3_6 z)))
(combine
(fun z => n3_7 z)
(combine
(fun z => n3_8 z)
(fun z => n3_9 z)))))
(combine
(combine
(combine
(fun z => n3_10 z)
(fun z => n3_11 z))
(combine
(fun z => z (r3.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => n4_6 z)
(fun z => n4_7 z))))
(combine
(combine
(fun z => n4_9 z)
(combine
(fun z => n4_10 z)
(fun z => n6_7 z)))
(combine
(fun z => n6_11 z)
(combine
(fun z => z (r6.edge 4 (of_decide_eq_true rfl)))
(fun z => noMem ((r6.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r6.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r6.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => n7_8 z)
(combine
(fun z => n7_9 z)
(fun z => z (r7.edge 2 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => z (r7.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r7.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r7.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r7.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r7.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r7.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(fun z => z (r8.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r8.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r8.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r8.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => n9_11 z))))
(combine
(combine
(fun z => noMem ((r9.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r9.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => n10_11 z)))
(combine
(fun z => noMem ((r10.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r10.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r10.adj x3).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z (r11.edge 1 (of_decide_eq_true rfl)))
(fun z => r11.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r11.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => off4 z)
(fun z => off5 z))))
(combine
(combine
(fun z => nt0 x11 z d11)
(fun z => nt1 x11 z d11))
(combine
(fun z => nt2 x11 z d11)
(combine
(fun z => nt3 x11 z d11)
(fun z => nt4 x11 z d11)))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))))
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
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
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
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => noMem (o6 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(combine
(fun z => noMem (o6 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o7 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))))
(combine
(combine
(fun z => noMem (o7 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(combine
(fun z => noMem (o7 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o10 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(fun z => noMem (o11 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => deny gr0_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))
(fun z => gr0_1.outside x1 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_1.block x2 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr0_1.block x3 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => gr0_1.block x4 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_1.block x5 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr0_1.block x5 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_1.outside x0 z.1 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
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
(fun z => gr0_1.block x6 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => deny gr0_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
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
(fun z => gr0_2.block x1 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2)))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => gr0_2.block x3 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_2.block x4 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr0_2.block x5 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_2.outside x0 z.1 (List.mem_cons.mpr (.inl z.2)))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr0_2.block x7 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => deny gr1_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))))))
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
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => gr1_2.block x0 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr1_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_2.block x5 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr1_2.block x5 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr1_2.block x6 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr1_2.block x6 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr1_2.block x6 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))
(combine
(combine
(fun z => gr1_2.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr1_2.block x7 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr1_2.block x7 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => deny gr11_11.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => gr11_11.blockOne x7 z.1 x25 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => gr11_11.blockOne x25 z.1 x7 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))))
(combine
(combine
(fun z => gr11_11.blockOne x25 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr11_11.blockOne x26 z.1 x7 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr11_11.blockOne x26 z.1 x25 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))))))))))
end NineQuarters
