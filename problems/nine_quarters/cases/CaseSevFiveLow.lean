import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatSevFiveLow (include_str "CaseSevFiveLow.cnf") (include_str "CaseSevFiveLow.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeSevFiveLow (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 : Fin n)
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
    (d1 : G.degree x1 = 4)
    (n1_2 : x1 ≠ x2)
    (a1_2 : G.Adj x1 x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (a1_4 : G.Adj x1 x4)
    (n1_5 : x1 ≠ x5)
    (d2 : G.degree x2 = 5)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (a2_4 : G.Adj x2 x4)
    (n2_5 : x2 ≠ x5)
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (a3_5 : G.Adj x3 x5)
    (d4 : G.degree x4 = 3)
    (n4_5 : x4 ≠ x5)
    (d5 : G.degree x5 = 3)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5] [] 2 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_2.symm,n2_3,n2_4,n2_5,n1_3.symm,n2_3.symm,n3_4,n3_5,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5])
  obtain ⟨x6,l0t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x7,l0t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x0 [x1,x2,x3,x4,x5,x6,x7] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x4,x2] [x3,x5] 1 d1 (by simp [n0_4,n0_2,n0_4.symm,n2_4.symm,n0_2.symm,n2_4]) (by simp [n3_5]) (by simp [a0_1.symm,a1_4,a1_2])
  obtain ⟨x8,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x4,x2,x8] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x4,x1] [x3,x5] 2 d2 (by simp [n0_4,n0_1,n0_4.symm,n1_4.symm,n0_1.symm,n1_4]) (by simp [n3_5]) (by simp [a0_2.symm,a2_4,a1_2.symm])
  obtain ⟨x9,l2t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x10,l2t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x2 [x0,x4,x1,x9,x10] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x5] [x1,x2,x4] 2 d3 (by simp [n0_5,n0_5.symm]) (by simp [n1_2,n1_4,n2_4]) (by simp [a0_3.symm,a3_5])
  obtain ⟨x11,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x12,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x0,x5,x11,x12] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0,x1,x2] [x3,x5] 0 d4 (by simp [n0_1,n0_2,n0_1.symm,n1_2,n0_2.symm,n1_2.symm]) (by simp [n3_5]) (by simp [a0_4.symm,a1_4.symm,a2_4.symm])
  obtain rfl := len0 len0x
  change Row G x4 [x0,x1,x2] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x0,x3] [x1,x2,x4] 1 d5 (by simp [n0_3,n0_3.symm]) (by simp [n1_2,n1_4,n2_4]) (by simp [a0_5.symm,a3_5.symm])
  obtain ⟨x13,l5t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x5 [x0,x3,x13] at r5
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr0_5,gr0_5⟩ := r0.ringPair r5 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_4,gr1_4⟩ := r1.ringPair r4 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_4,gr2_4⟩ := r2.ringPair r4 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_5,gr3_5⟩ := r3.ringPair r5 hn c h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  have bad := unsatSevFiveLow (x0 = x1) (x0 = x3) (x0 = x4) (x0 = x5) (x1 = x3) (x1 = x4) (x1 = x5) (x2 = x3) (x2 = x4) (x2 = x5) (x3 = x4) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (x5 = x8) (x6 = x8) (x7 = x8) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (x5 = x9) (x6 = x9) (x7 = x9) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (x5 = x10) (x6 = x10) (x7 = x10) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (x5 = x11) (x6 = x11) (x7 = x11) (G.Adj x0 x12) (x1 = x12) (x2 = x12) (x3 = x12) (x4 = x12) (x5 = x12) (x6 = x12) (x7 = x12) (G.Adj x0 x13) (x1 = x13) (x2 = x13) (x3 = x13) (x4 = x13) (x5 = x13) (x6 = x13) (x7 = x13) (x0 = x8) (G.Adj x1 x8) (G.Adj x1 x3) (x0 = x9) (x0 = x10) (G.Adj x2 x9) (G.Adj x2 x10) (G.Adj x2 x8) (x8 = x9) (x8 = x10) (G.Adj x3 x11) (G.Adj x3 x12) (G.Adj x3 x13) (x0 = x13) (x11 = x13) (x12 = x13) (G.Adj x3 x4) (G.Adj x4 x4) (G.Adj x4 x5) (G.Adj x4 x8) (G.Adj x4 x9) (G.Adj x4 x10) (G.Adj x5 x13) (G.Adj x1 x5) (x0 = x0) (G.Adj x0 x0) (x1 = x1) (x2 = x2) (G.Adj x2 x2) (x3 = x3) (G.Adj x3 x3) (x4 = x4) (x5 = x5) (x6 = x6) (x7 = x7) (x8 = x8) (G.Adj x8 x8) (G.Adj x8 x9) (G.Adj x8 x10) (x9 = x9) (G.Adj x9 x9) (x10 = x10) (G.Adj x10 x10) (x11 = x11) (G.Adj x11 x11) (G.Adj x11 x13) (x12 = x12) (G.Adj x12 x12) (G.Adj x12 x13) (x13 = x13) (G.Adj x13 x13) (Pr1_2 x0) (Pr1_2 x4) (Pr1_2 x2) (Pr1_2 x8) (Pr1_2 x1) (Pr1_2 x9) (Pr1_2 x10) ((Pr1_2 x0 ∧ G.Adj x0 x0)) ((Pr1_2 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x4,x2,x8])) ((Pr1_2 x4 ∧ G.Adj x0 x4)) ((Pr1_2 x4 ∧ G.Adj x0 x4 ∧ x4 ∉ [x0,x4,x2,x8])) ((Pr1_2 x2 ∧ G.Adj x0 x2)) ((Pr1_2 x1 ∧ G.Adj x0 x1)) ((Pr1_2 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x4,x2,x8])) ((Pr1_2 x9 ∧ G.Adj x0 x9)) ((Pr1_2 x9 ∧ G.Adj x0 x9 ∧ x9 ∉ [x0,x4,x2,x8])) ((Pr1_2 x10 ∧ G.Adj x0 x10)) ((Pr1_2 x10 ∧ G.Adj x0 x10 ∧ x10 ∉ [x0,x4,x2,x8])) ((Pr1_2 x4 ∧ G.Adj x4 x4)) ((Pr1_2 x4 ∧ G.Adj x4 x4 ∧ x4 ∉ [x0,x4,x2,x8])) ((Pr1_2 x2 ∧ G.Adj x4 x2)) ((Pr1_2 x8 ∧ G.Adj x4 x8)) ((Pr1_2 x1 ∧ G.Adj x4 x1)) ((Pr1_2 x1 ∧ G.Adj x4 x1 ∧ x1 ∉ [x0,x4,x2,x8])) ((Pr1_2 x9 ∧ G.Adj x4 x9)) ((Pr1_2 x9 ∧ G.Adj x4 x9 ∧ x9 ∉ [x0,x4,x2,x8])) ((Pr1_2 x10 ∧ G.Adj x4 x10)) ((Pr1_2 x10 ∧ G.Adj x4 x10 ∧ x10 ∉ [x0,x4,x2,x8])) ((Pr1_2 x0 ∧ G.Adj x8 x0)) ((Pr1_2 x0 ∧ G.Adj x8 x0 ∧ x0 ∉ [x0,x4,x2,x8])) ((Pr1_2 x4 ∧ G.Adj x8 x4)) ((Pr1_2 x4 ∧ G.Adj x8 x4 ∧ x4 ∉ [x0,x4,x2,x8])) ((Pr1_2 x2 ∧ G.Adj x8 x2)) ((Pr1_2 x8 ∧ G.Adj x8 x8)) ((Pr1_2 x1 ∧ G.Adj x8 x1)) ((Pr1_2 x1 ∧ G.Adj x8 x1 ∧ x1 ∉ [x0,x4,x2,x8])) ((Pr1_2 x9 ∧ G.Adj x8 x9 ∧ x9 ∉ [x0,x4,x2,x8])) ((Pr1_2 x10 ∧ G.Adj x8 x10)) ((Pr1_2 x10 ∧ G.Adj x8 x10 ∧ x10 ∉ [x0,x4,x2,x8])) ((Pr1_2 x0 ∧ G.Adj x9 x0)) ((Pr1_2 x0 ∧ G.Adj x9 x0 ∧ x0 ∉ [x0,x4,x2,x8])) ((Pr1_2 x4 ∧ G.Adj x9 x4)) ((Pr1_2 x4 ∧ G.Adj x9 x4 ∧ x4 ∉ [x0,x4,x2,x8])) ((Pr1_2 x2 ∧ G.Adj x9 x2)) ((Pr1_2 x8 ∧ G.Adj x9 x8)) ((Pr1_2 x1 ∧ G.Adj x9 x1)) ((Pr1_2 x1 ∧ G.Adj x9 x1 ∧ x1 ∉ [x0,x4,x2,x8])) ((Pr1_2 x9 ∧ G.Adj x9 x9)) ((Pr1_2 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x0,x4,x2,x8])) ((Pr1_2 x10 ∧ G.Adj x9 x10)) ((Pr1_2 x10 ∧ G.Adj x9 x10 ∧ x10 ∉ [x0,x4,x2,x8])) ((Pr1_2 x0 ∧ G.Adj x10 x0)) ((Pr1_2 x0 ∧ G.Adj x10 x0 ∧ x0 ∉ [x0,x4,x2,x8])) ((Pr1_2 x4 ∧ G.Adj x10 x4)) ((Pr1_2 x4 ∧ G.Adj x10 x4 ∧ x4 ∉ [x0,x4,x2,x8])) ((Pr1_2 x2 ∧ G.Adj x10 x2)) ((Pr1_2 x8 ∧ G.Adj x10 x8)) ((Pr1_2 x1 ∧ G.Adj x10 x1)) ((Pr1_2 x1 ∧ G.Adj x10 x1 ∧ x1 ∉ [x0,x4,x2,x8])) ((Pr1_2 x9 ∧ G.Adj x10 x9 ∧ x9 ∉ [x0,x4,x2,x8])) ((Pr1_2 x10 ∧ G.Adj x10 x10)) ((Pr1_2 x10 ∧ G.Adj x10 x10 ∧ x10 ∉ [x0,x4,x2,x8])) (Pr1_4 x0) (Pr1_4 x4) (Pr1_4 x2) (Pr1_4 x8) (Pr1_4 x1) ((Pr1_4 x0 ∧ G.Adj x0 x0)) ((Pr1_4 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x4,x2,x8])) ((Pr1_4 x4 ∧ G.Adj x0 x4)) ((Pr1_4 x2 ∧ G.Adj x0 x2)) ((Pr1_4 x2 ∧ G.Adj x0 x2 ∧ x2 ∉ [x0,x4,x2,x8])) ((Pr1_4 x8 ∧ G.Adj x0 x8)) ((Pr1_4 x1 ∧ G.Adj x0 x1)) ((Pr1_4 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x4,x2,x8])) ((Pr1_4 x4 ∧ G.Adj x2 x4)) ((Pr1_4 x2 ∧ G.Adj x2 x2)) ((Pr1_4 x2 ∧ G.Adj x2 x2 ∧ x2 ∉ [x0,x4,x2,x8])) ((Pr1_4 x8 ∧ G.Adj x2 x8)) ((Pr1_4 x1 ∧ G.Adj x2 x1)) ((Pr1_4 x1 ∧ G.Adj x2 x1 ∧ x1 ∉ [x0,x4,x2,x8])) ((Pr1_4 x0 ∧ G.Adj x8 x0)) ((Pr1_4 x0 ∧ G.Adj x8 x0 ∧ x0 ∉ [x0,x4,x2,x8])) ((Pr1_4 x4 ∧ G.Adj x8 x4)) ((Pr1_4 x2 ∧ G.Adj x8 x2)) ((Pr1_4 x2 ∧ G.Adj x8 x2 ∧ x2 ∉ [x0,x4,x2,x8])) ((Pr1_4 x8 ∧ G.Adj x8 x8)) ((Pr1_4 x1 ∧ G.Adj x8 x1)) ((Pr1_4 x1 ∧ G.Adj x8 x1 ∧ x1 ∉ [x0,x4,x2,x8])) (Pr3_5 x0) (Pr3_5 x5) (Pr3_5 x11) (Pr3_5 x12) (Pr3_5 x3) (Pr3_5 x13) ((Pr3_5 x0 ∧ G.Adj x0 x0)) ((Pr3_5 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x5,x11,x12])) ((Pr3_5 x5 ∧ G.Adj x0 x5)) ((Pr3_5 x11 ∧ G.Adj x0 x11)) ((Pr3_5 x12 ∧ G.Adj x0 x12)) ((Pr3_5 x3 ∧ G.Adj x0 x3)) ((Pr3_5 x3 ∧ G.Adj x0 x3 ∧ x3 ∉ [x0,x5,x11,x12])) ((Pr3_5 x13 ∧ G.Adj x0 x13)) ((Pr3_5 x13 ∧ G.Adj x0 x13 ∧ x13 ∉ [x0,x5,x11,x12])) ((Pr3_5 x0 ∧ G.Adj x11 x0)) ((Pr3_5 x0 ∧ G.Adj x11 x0 ∧ x0 ∉ [x0,x5,x11,x12])) ((Pr3_5 x5 ∧ G.Adj x11 x5)) ((Pr3_5 x11 ∧ G.Adj x11 x11)) ((Pr3_5 x12 ∧ G.Adj x11 x12)) ((Pr3_5 x3 ∧ G.Adj x11 x3)) ((Pr3_5 x3 ∧ G.Adj x11 x3 ∧ x3 ∉ [x0,x5,x11,x12])) ((Pr3_5 x13 ∧ G.Adj x11 x13)) ((Pr3_5 x13 ∧ G.Adj x11 x13 ∧ x13 ∉ [x0,x5,x11,x12])) ((Pr3_5 x0 ∧ G.Adj x12 x0)) ((Pr3_5 x0 ∧ G.Adj x12 x0 ∧ x0 ∉ [x0,x5,x11,x12])) ((Pr3_5 x5 ∧ G.Adj x12 x5)) ((Pr3_5 x12 ∧ G.Adj x12 x12)) ((Pr3_5 x3 ∧ G.Adj x12 x3)) ((Pr3_5 x3 ∧ G.Adj x12 x3 ∧ x3 ∉ [x0,x5,x11,x12])) ((Pr3_5 x13 ∧ G.Adj x12 x13 ∧ x13 ∉ [x0,x5,x11,x12])) ((Pr3_5 x0 ∧ G.Adj x13 x0)) ((Pr3_5 x0 ∧ G.Adj x13 x0 ∧ x0 ∉ [x0,x5,x11,x12])) ((Pr3_5 x11 ∧ G.Adj x13 x11)) ((Pr3_5 x12 ∧ G.Adj x13 x12)) ((Pr3_5 x3 ∧ G.Adj x13 x3)) ((Pr3_5 x3 ∧ G.Adj x13 x3 ∧ x3 ∉ [x0,x5,x11,x12])) ((Pr3_5 x13 ∧ G.Adj x13 x13)) ((Pr3_5 x13 ∧ G.Adj x13 x13 ∧ x13 ∉ [x0,x5,x11,x12])) (Pr5_5 x0) (Pr5_5 x3) (Pr5_5 x13) ((Pr5_5 x0 ∧ G.Adj x0 x0)) ((Pr5_5 x3 ∧ G.Adj x0 x3)) ((Pr5_5 x13 ∧ G.Adj x0 x13)) ((Pr5_5 x3 ∧ G.Adj x3 x3)) ((Pr5_5 x13 ∧ G.Adj x3 x13)) ((Pr5_5 x0 ∧ G.Adj x13 x0)) ((Pr5_5 x3 ∧ G.Adj x13 x3)) ((Pr5_5 x13 ∧ G.Adj x13 x13)) ((x1 ∉ [x0,x1,x2,x3,x4,x5] ∧ x1 ≠ x6 ∧ x1 ≠ x7)) ((x2 ∉ [x0,x1,x2,x3,x4,x5] ∧ x2 ≠ x6 ∧ x2 ≠ x7)) ((x3 ∉ [x0,x1,x2,x3,x4,x5] ∧ x3 ≠ x6 ∧ x3 ≠ x7)) ((x4 ∉ [x0,x1,x2,x3,x4,x5] ∧ x4 ≠ x6 ∧ x4 ≠ x7)) ((x5 ∉ [x0,x1,x2,x3,x4,x5] ∧ x5 ≠ x6 ∧ x5 ≠ x7)) ((x6 ∉ [x0,x1,x2,x3,x4,x5] ∧ x6 ≠ x6 ∧ x6 ≠ x7)) ((x7 ∉ [x0,x1,x2,x3,x4,x5] ∧ x7 ≠ x6 ∧ x7 ≠ x7)) ((x0 ∉ [x0,x1,x2,x3,x4,x5] ∧ x0 ≠ x6 ∧ x0 ≠ x7)) ((x8 ∉ [x0,x1,x2,x3,x4,x5] ∧ x8 ≠ x6 ∧ x8 ≠ x7)) ((x9 ∉ [x0,x1,x2,x3,x4,x5] ∧ x9 ≠ x6 ∧ x9 ≠ x7)) ((x10 ∉ [x0,x1,x2,x3,x4,x5] ∧ x10 ≠ x6 ∧ x10 ≠ x7)) ((x11 ∉ [x0,x1,x2,x3,x4,x5] ∧ x11 ≠ x6 ∧ x11 ≠ x7)) ((x12 ∉ [x0,x1,x2,x3,x4,x5] ∧ x12 ≠ x6 ∧ x12 ≠ x7)) ((x13 ∉ [x0,x1,x2,x3,x4,x5] ∧ x13 ≠ x6 ∧ x13 ≠ x7))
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
(fun z => n0_3 z))
(combine
(fun z => n0_4 z)
(fun z => n0_5 z)))
(combine
(combine
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))))
(combine
(combine
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ)))))))))
(combine
(fun z => noMem ((r0.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem ((r0.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))
(fun z => r1.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r1.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r1.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => r2.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r2.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r2.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r2.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r2.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r2.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r2.edge 3 (of_decide_eq_true rfl))))
(combine
(fun z => z (r2.edge 4 (of_decide_eq_true rfl)))
(fun z => noMem ((r2.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => r3.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r3.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => z (r3.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r3.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r3.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r4.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r4.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r4.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(combine
(fun z => noMem ((r4.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r4.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r4.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => r5.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r5.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => z (r5.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r5.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl))))))
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z rfl))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))))
(combine
(combine
(combine
(combine
(fun z => noMem (o2 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o3 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => deny gr1_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr1_2.block x0 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_2.block x4 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr1_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_2.block x8 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr1_2.block x8 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => gr1_2.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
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
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr1_2.block x9 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr1_2.block x9 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr1_2.block x10 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr1_2.block x10 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(fun z => deny gr1_4.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2) (allC (z.2.2.1) allZ))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_4.block x0 z.1 x4 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr1_4.block x0 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(combine
(fun z => gr1_4.outside x4 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_4.block x2 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_4.block x8 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(combine
(fun z => gr1_4.block x8 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => gr1_4.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => deny gr3_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr3_5.block x0 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => gr3_5.block x0 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))
(fun z => gr3_5.outside x5 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(fun z => gr3_5.block x11 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ))))
(fun z => gr3_5.block x11 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => gr3_5.block x12 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))
(combine
(fun z => gr3_5.outside x3 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => gr3_5.block x13 z.1 x5 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))
(fun z => deny gr5_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ)))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr5_5.blockOne x0 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr5_5.blockOne x0 z.1 x3 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr5_5.blockOne x3 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr5_5.blockOne x13 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr5_5.blockOne x13 z.1 x3 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => deny ((r0.add (r1.add (r2.add (r3.add (r4.add r5.span))))).exit c (by simp) (by change 6 + 2 < n; omega) x6 x7) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))))
(combine
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.2.2 z.2))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.1 (z.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => z.1.2.1 (z.2).symm)))
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.1 (z.2).symm))
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.1 (z.2).symm))))
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.2.2 (z.2).symm))))))))))
end NineQuarters
