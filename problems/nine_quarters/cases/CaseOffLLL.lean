import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatOffLLL (include_str "CaseOffLLL.cnf") (include_str "CaseOffLLL.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeOffLLL (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 : Fin n)
    (d0 : G.degree x0 = 4)
    (n0_1 : x0 ≠ x1)
    (a0_1 : G.Adj x0 x1)
    (n0_2 : x0 ≠ x2)
    (a0_2 : G.Adj x0 x2)
    (n0_3 : x0 ≠ x3)
    (a0_3 : G.Adj x0 x3)
    (n0_4 : x0 ≠ x4)
    (a0_4 : G.Adj x0 x4)
    (d1 : G.degree x1 = 4)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (d2 : G.degree x2 = 4)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (off1 : ¬ G.Adj x1 x4)
    (off2 : ¬ G.Adj x2 x4)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4] [] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_2.symm,n2_3,n2_4,n1_3.symm,n2_3.symm,n3_4,n1_4.symm,n2_4.symm,n3_4.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0] [x2,x3,x4] 3 d1 (by simp []) (by simp [n2_3,n2_4,n3_4]) (by simp [a0_1.symm])
  obtain ⟨x5,l1t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x6,l1t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x7,l1t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x1 [x0,x5,x6,x7] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0] [x1,x3,x4] 3 d2 (by simp []) (by simp [n1_3,n1_4,n3_4]) (by simp [a0_2.symm])
  obtain ⟨x8,l2t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x9,l2t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x10,l2t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x2 [x0,x8,x9,x10] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0] [x1,x2,x4] 3 d3 (by simp []) (by simp [n1_2,n1_4,n2_4]) (by simp [a0_3.symm])
  obtain ⟨x11,l3t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x12,l3t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x13,l3t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x3 [x0,x11,x12,x13] at r3
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_3,gr1_3⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_3,gr2_3⟩ := r2.ringPair r3 hn c h (by omega)
  have bad := unsatOffLLL (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x1 = x2) (x1 = x3) (x1 = x4) (G.Adj x0 x2) (x2 = x3) (x2 = x4) (G.Adj x0 x3) (G.Adj x0 x0) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (G.Adj x1 x7) (G.Adj x1 x2) (x2 = x5) (x2 = x6) (G.Adj x1 x3) (x3 = x5) (x3 = x6) (G.Adj x1 x10) (x0 = x10) (x5 = x10) (x6 = x10) (x7 = x10) (G.Adj x2 x10) (x1 = x8) (x1 = x9) (G.Adj x2 x3) (x3 = x8) (x3 = x9) (x1 = x11) (x1 = x12) (x1 = x13) (x2 = x11) (x2 = x12) (x2 = x13) (G.Adj x3 x4) (x4 = x11) (x4 = x12) (x4 = x13) (G.Adj x1 x4) (G.Adj x2 x4) (x0 = x0) (G.Adj x0 x5) (x1 = x1) (G.Adj x1 x1) (G.Adj x1 x8) (G.Adj x1 x11) (G.Adj x1 x13) (x2 = x2) (G.Adj x2 x2) (G.Adj x2 x12) (x3 = x3) (G.Adj x3 x3) (G.Adj x3 x6) (G.Adj x3 x9) (x4 = x4) (G.Adj x4 x4) (G.Adj x4 x8) (G.Adj x4 x9) (G.Adj x4 x11) (G.Adj x4 x12) (x6 = x6) (x6 = x9) (G.Adj x6 x6) (G.Adj x6 x9) (x7 = x7) (G.Adj x7 x7) (G.Adj x7 x10) (x8 = x8) (G.Adj x8 x8) (x9 = x9) (G.Adj x9 x9) (x10 = x10) (G.Adj x8 x10) (G.Adj x10 x10) (x11 = x11) (G.Adj x11 x11) (x12 = x12) (G.Adj x12 x12) (x13 = x13) (G.Adj x13 x13) (Pr0_0 x1) (Pr0_0 x2) (Pr0_0 x3) (Pr0_0 x4) ((Pr0_0 x1 ∧ G.Adj x1 x1)) ((Pr0_0 x2 ∧ G.Adj x1 x2)) ((Pr0_0 x3 ∧ G.Adj x1 x3)) ((Pr0_0 x4 ∧ G.Adj x1 x4)) ((Pr0_0 x1 ∧ G.Adj x2 x1)) ((Pr0_0 x2 ∧ G.Adj x2 x2)) ((Pr0_0 x3 ∧ G.Adj x2 x3)) ((Pr0_0 x4 ∧ G.Adj x2 x4)) ((Pr0_0 x1 ∧ G.Adj x3 x1)) ((Pr0_0 x2 ∧ G.Adj x3 x2)) ((Pr0_0 x3 ∧ G.Adj x3 x3)) ((Pr0_0 x4 ∧ G.Adj x3 x4)) ((Pr0_0 x1 ∧ G.Adj x4 x1)) ((Pr0_0 x2 ∧ G.Adj x4 x2)) ((Pr0_0 x4 ∧ G.Adj x4 x4)) (Pr0_2 x1) (Pr0_2 x2) (Pr0_2 x3) (Pr0_2 x4) (Pr0_2 x0) (Pr0_2 x8) (Pr0_2 x9) (Pr0_2 x10) ((Pr0_2 x1 ∧ G.Adj x1 x1)) ((Pr0_2 x2 ∧ G.Adj x1 x2)) ((Pr0_2 x4 ∧ G.Adj x1 x4)) ((Pr0_2 x0 ∧ G.Adj x1 x0)) ((Pr0_2 x0 ∧ G.Adj x1 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_2 x8 ∧ G.Adj x1 x8 ∧ x8 ∉ [x1,x2,x3,x4])) ((Pr0_2 x9 ∧ G.Adj x1 x9 ∧ x9 ∉ [x1,x2,x3,x4])) ((Pr0_2 x10 ∧ G.Adj x1 x10)) ((Pr0_2 x10 ∧ G.Adj x1 x10 ∧ x10 ∉ [x1,x2,x3,x4])) ((Pr0_2 x1 ∧ G.Adj x3 x1)) ((Pr0_2 x2 ∧ G.Adj x3 x2)) ((Pr0_2 x3 ∧ G.Adj x3 x3)) ((Pr0_2 x0 ∧ G.Adj x3 x0)) ((Pr0_2 x0 ∧ G.Adj x3 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_2 x8 ∧ G.Adj x3 x8 ∧ x8 ∉ [x1,x2,x3,x4])) ((Pr0_2 x9 ∧ G.Adj x3 x9 ∧ x9 ∉ [x1,x2,x3,x4])) ((Pr0_2 x10 ∧ G.Adj x3 x10)) ((Pr0_2 x10 ∧ G.Adj x3 x10 ∧ x10 ∉ [x1,x2,x3,x4])) ((Pr0_2 x1 ∧ G.Adj x4 x1)) ((Pr0_2 x2 ∧ G.Adj x4 x2)) ((Pr0_2 x3 ∧ G.Adj x4 x3)) ((Pr0_2 x4 ∧ G.Adj x4 x4)) ((Pr0_2 x0 ∧ G.Adj x4 x0)) ((Pr0_2 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_2 x8 ∧ G.Adj x4 x8 ∧ x8 ∉ [x1,x2,x3,x4])) ((Pr0_2 x9 ∧ G.Adj x4 x9 ∧ x9 ∉ [x1,x2,x3,x4])) ((Pr0_2 x1 ∧ G.Adj x8 x1)) ((Pr0_2 x2 ∧ G.Adj x8 x2)) ((Pr0_2 x4 ∧ G.Adj x8 x4)) ((Pr0_2 x0 ∧ G.Adj x8 x0)) ((Pr0_2 x0 ∧ G.Adj x8 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_2 x8 ∧ G.Adj x8 x8)) ((Pr0_2 x8 ∧ G.Adj x8 x8 ∧ x8 ∉ [x1,x2,x3,x4])) ((Pr0_2 x9 ∧ G.Adj x8 x9 ∧ x9 ∉ [x1,x2,x3,x4])) ((Pr0_2 x10 ∧ G.Adj x8 x10)) ((Pr0_2 x10 ∧ G.Adj x8 x10 ∧ x10 ∉ [x1,x2,x3,x4])) ((Pr0_2 x1 ∧ G.Adj x9 x1)) ((Pr0_2 x3 ∧ G.Adj x9 x3)) ((Pr0_2 x4 ∧ G.Adj x9 x4)) ((Pr0_2 x0 ∧ G.Adj x9 x0)) ((Pr0_2 x0 ∧ G.Adj x9 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_2 x8 ∧ G.Adj x9 x8 ∧ x8 ∉ [x1,x2,x3,x4])) ((Pr0_2 x9 ∧ G.Adj x9 x9)) ((Pr0_2 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x1,x2,x3,x4])) ((Pr0_2 x10 ∧ G.Adj x9 x10)) ((Pr0_2 x10 ∧ G.Adj x9 x10 ∧ x10 ∉ [x1,x2,x3,x4])) ((Pr0_2 x1 ∧ G.Adj x10 x1)) ((Pr0_2 x2 ∧ G.Adj x10 x2)) ((Pr0_2 x4 ∧ G.Adj x10 x4)) ((Pr0_2 x0 ∧ G.Adj x10 x0)) ((Pr0_2 x0 ∧ G.Adj x10 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_2 x8 ∧ G.Adj x10 x8 ∧ x8 ∉ [x1,x2,x3,x4])) ((Pr0_2 x9 ∧ G.Adj x10 x9 ∧ x9 ∉ [x1,x2,x3,x4])) ((Pr0_2 x10 ∧ G.Adj x10 x10)) ((Pr0_2 x10 ∧ G.Adj x10 x10 ∧ x10 ∉ [x1,x2,x3,x4])) (Pr0_3 x1) (Pr0_3 x2) (Pr0_3 x3) (Pr0_3 x4) (Pr0_3 x0) (Pr0_3 x11) (Pr0_3 x12) (Pr0_3 x13) ((Pr0_3 x1 ∧ G.Adj x1 x1)) ((Pr0_3 x3 ∧ G.Adj x1 x3)) ((Pr0_3 x4 ∧ G.Adj x1 x4)) ((Pr0_3 x0 ∧ G.Adj x1 x0)) ((Pr0_3 x0 ∧ G.Adj x1 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_3 x11 ∧ G.Adj x1 x11 ∧ x11 ∉ [x1,x2,x3,x4])) ((Pr0_3 x12 ∧ G.Adj x1 x12 ∧ x12 ∉ [x1,x2,x3,x4])) ((Pr0_3 x13 ∧ G.Adj x1 x13 ∧ x13 ∉ [x1,x2,x3,x4])) ((Pr0_3 x2 ∧ G.Adj x2 x2)) ((Pr0_3 x3 ∧ G.Adj x2 x3)) ((Pr0_3 x4 ∧ G.Adj x2 x4)) ((Pr0_3 x0 ∧ G.Adj x2 x0)) ((Pr0_3 x0 ∧ G.Adj x2 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_3 x11 ∧ G.Adj x2 x11 ∧ x11 ∉ [x1,x2,x3,x4])) ((Pr0_3 x12 ∧ G.Adj x2 x12 ∧ x12 ∉ [x1,x2,x3,x4])) ((Pr0_3 x13 ∧ G.Adj x2 x13 ∧ x13 ∉ [x1,x2,x3,x4])) ((Pr0_3 x1 ∧ G.Adj x4 x1)) ((Pr0_3 x2 ∧ G.Adj x4 x2)) ((Pr0_3 x3 ∧ G.Adj x4 x3)) ((Pr0_3 x4 ∧ G.Adj x4 x4)) ((Pr0_3 x0 ∧ G.Adj x4 x0)) ((Pr0_3 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_3 x11 ∧ G.Adj x4 x11 ∧ x11 ∉ [x1,x2,x3,x4])) ((Pr0_3 x12 ∧ G.Adj x4 x12 ∧ x12 ∉ [x1,x2,x3,x4])) ((Pr0_3 x1 ∧ G.Adj x11 x1)) ((Pr0_3 x3 ∧ G.Adj x11 x3)) ((Pr0_3 x4 ∧ G.Adj x11 x4)) ((Pr0_3 x0 ∧ G.Adj x11 x0)) ((Pr0_3 x0 ∧ G.Adj x11 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_3 x11 ∧ G.Adj x11 x11)) ((Pr0_3 x11 ∧ G.Adj x11 x11 ∧ x11 ∉ [x1,x2,x3,x4])) ((Pr0_3 x12 ∧ G.Adj x11 x12 ∧ x12 ∉ [x1,x2,x3,x4])) ((Pr0_3 x13 ∧ G.Adj x11 x13 ∧ x13 ∉ [x1,x2,x3,x4])) ((Pr0_3 x2 ∧ G.Adj x12 x2)) ((Pr0_3 x3 ∧ G.Adj x12 x3)) ((Pr0_3 x4 ∧ G.Adj x12 x4)) ((Pr0_3 x0 ∧ G.Adj x12 x0)) ((Pr0_3 x0 ∧ G.Adj x12 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_3 x11 ∧ G.Adj x12 x11 ∧ x11 ∉ [x1,x2,x3,x4])) ((Pr0_3 x12 ∧ G.Adj x12 x12)) ((Pr0_3 x12 ∧ G.Adj x12 x12 ∧ x12 ∉ [x1,x2,x3,x4])) ((Pr0_3 x13 ∧ G.Adj x12 x13 ∧ x13 ∉ [x1,x2,x3,x4])) ((Pr0_3 x1 ∧ G.Adj x13 x1)) ((Pr0_3 x3 ∧ G.Adj x13 x3)) ((Pr0_3 x4 ∧ G.Adj x13 x4)) ((Pr0_3 x0 ∧ G.Adj x13 x0)) ((Pr0_3 x0 ∧ G.Adj x13 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_3 x11 ∧ G.Adj x13 x11 ∧ x11 ∉ [x1,x2,x3,x4])) ((Pr0_3 x12 ∧ G.Adj x13 x12 ∧ x12 ∉ [x1,x2,x3,x4])) ((Pr0_3 x13 ∧ G.Adj x13 x13)) ((Pr0_3 x13 ∧ G.Adj x13 x13 ∧ x13 ∉ [x1,x2,x3,x4])) (Pr1_2 x0) (Pr1_2 x5) (Pr1_2 x6) (Pr1_2 x7) (Pr1_2 x8) (Pr1_2 x9) (Pr1_2 x10) ((Pr1_2 x0 ∧ G.Adj x0 x0)) ((Pr1_2 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x5,x6,x7])) ((Pr1_2 x5 ∧ G.Adj x0 x5)) ((Pr1_2 x7 ∧ G.Adj x0 x7)) ((Pr1_2 x8 ∧ G.Adj x0 x8)) ((Pr1_2 x8 ∧ G.Adj x0 x8 ∧ x8 ∉ [x0,x5,x6,x7])) ((Pr1_2 x9 ∧ G.Adj x0 x9 ∧ x9 ∉ [x0,x5,x6,x7])) ((Pr1_2 x10 ∧ G.Adj x0 x10)) ((Pr1_2 x10 ∧ G.Adj x0 x10 ∧ x10 ∉ [x0,x5,x6,x7])) ((Pr1_2 x0 ∧ G.Adj x6 x0)) ((Pr1_2 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x0,x5,x6,x7])) ((Pr1_2 x5 ∧ G.Adj x6 x5)) ((Pr1_2 x6 ∧ G.Adj x6 x6)) ((Pr1_2 x8 ∧ G.Adj x6 x8)) ((Pr1_2 x8 ∧ G.Adj x6 x8 ∧ x8 ∉ [x0,x5,x6,x7])) ((Pr1_2 x9 ∧ G.Adj x6 x9 ∧ x9 ∉ [x0,x5,x6,x7])) ((Pr1_2 x10 ∧ G.Adj x6 x10 ∧ x10 ∉ [x0,x5,x6,x7])) ((Pr1_2 x0 ∧ G.Adj x7 x0)) ((Pr1_2 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x0,x5,x6,x7])) ((Pr1_2 x5 ∧ G.Adj x7 x5)) ((Pr1_2 x7 ∧ G.Adj x7 x7)) ((Pr1_2 x8 ∧ G.Adj x7 x8)) ((Pr1_2 x8 ∧ G.Adj x7 x8 ∧ x8 ∉ [x0,x5,x6,x7])) ((Pr1_2 x9 ∧ G.Adj x7 x9 ∧ x9 ∉ [x0,x5,x6,x7])) ((Pr1_2 x10 ∧ G.Adj x7 x10 ∧ x10 ∉ [x0,x5,x6,x7])) ((Pr1_2 x0 ∧ G.Adj x9 x0)) ((Pr1_2 x0 ∧ G.Adj x9 x0 ∧ x0 ∉ [x0,x5,x6,x7])) ((Pr1_2 x5 ∧ G.Adj x9 x5)) ((Pr1_2 x6 ∧ G.Adj x9 x6)) ((Pr1_2 x8 ∧ G.Adj x9 x8)) ((Pr1_2 x8 ∧ G.Adj x9 x8 ∧ x8 ∉ [x0,x5,x6,x7])) ((Pr1_2 x9 ∧ G.Adj x9 x9)) ((Pr1_2 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x0,x5,x6,x7])) ((Pr1_2 x10 ∧ G.Adj x9 x10 ∧ x10 ∉ [x0,x5,x6,x7])) ((Pr1_2 x0 ∧ G.Adj x10 x0)) ((Pr1_2 x0 ∧ G.Adj x10 x0 ∧ x0 ∉ [x0,x5,x6,x7])) ((Pr1_2 x5 ∧ G.Adj x10 x5)) ((Pr1_2 x7 ∧ G.Adj x10 x7)) ((Pr1_2 x8 ∧ G.Adj x10 x8)) ((Pr1_2 x8 ∧ G.Adj x10 x8 ∧ x8 ∉ [x0,x5,x6,x7])) ((Pr1_2 x9 ∧ G.Adj x10 x9 ∧ x9 ∉ [x0,x5,x6,x7])) ((Pr1_2 x10 ∧ G.Adj x10 x10)) ((Pr1_2 x10 ∧ G.Adj x10 x10 ∧ x10 ∉ [x0,x5,x6,x7]))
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
(fun z => n0_4 z)))
(combine
(combine
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r0.edge 1 (of_decide_eq_true rfl)))
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => z (r1.edge 3 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r1.adj x2).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r1.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r1.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => r2.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r2.edge 3 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r2.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r2.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r3.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r3.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r3.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => off1 z)
(fun z => off2 z)))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))))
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
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => noMem (o1 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o1 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))))
(combine
(combine
(combine
(fun z => noMem (o1 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o1 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o2 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o2 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(combine
(fun z => noMem (o2 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o3 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o3 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o3 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => deny gr0_0.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr0_0.blockOne x1 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => gr0_0.blockOne x1 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => gr0_0.blockOne x1 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr0_0.blockOne x2 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x2 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => gr0_0.blockOne x3 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x3 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr0_0.blockOne x4 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => deny gr0_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => gr0_2.block x1 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr0_2.block x3 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr0_2.block x4 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => gr0_2.outside x0 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => gr0_2.block x8 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr0_2.block x9 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr0_2.block x10 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => deny gr0_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr0_3.block x1 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr0_3.block x2 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => gr0_3.outside x3 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(combine
(fun z => gr0_3.block x4 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => gr0_3.outside x0 z.1 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr0_3.block x11 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => gr0_3.block x12 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_3.block x13 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => deny gr1_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(fun z => z.2 z.1.2))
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_2.block x0 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_2.outside x5 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))))))
(combine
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => gr1_2.block x6 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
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
(fun z => gr1_2.block x7 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr1_2.outside x8 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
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
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr1_2.block x9 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_2.block x10 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))))))))))
end NineQuarters
