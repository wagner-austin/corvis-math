import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsat3555s1 (include_str "Case3555s1.cnf") (include_str "Case3555s1.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem exclude3555s1 (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 : Fin n)
    (d0 : G.degree x0 = 3)
    (n01 : x0 ≠ x1)
    (a01 : G.Adj x0 x1)
    (n02 : x0 ≠ x2)
    (a02 : G.Adj x0 x2)
    (n03 : x0 ≠ x3)
    (a03 : G.Adj x0 x3)
    (n04 : x0 ≠ x4)
    (d1 : G.degree x1 = 5)
    (n12 : x1 ≠ x2)
    (n13 : x1 ≠ x3)
    (n14 : x1 ≠ x4)
    (a14 : G.Adj x1 x4)
    (d2 : G.degree x2 = 5)
    (n23 : x2 ≠ x3)
    (n24 : x2 ≠ x4)
    (d3 : G.degree x3 = 5)
    (n34 : x3 ≠ x4)
    (d4 : G.degree x4 = 3)
    : False := by
  have a12 := degree_three_triangle (by omega) h.one d0 a01 a02 n12
  have a13 := degree_three_triangle (by omega) h.one d0 a01 a03 n13
  have a23 := degree_three_triangle (by omega) h.one d0 a02 a03 n23
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3] [x4] 0 d0 (by simp [n12,n13,n12.symm,n23,n13.symm,n23.symm]) (by simp []) (by simp [a01,a02,a03])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x4,x2,x3] [] 1 d1 (by simp [n04,n02,n03,n04.symm,n24.symm,n34.symm,n02.symm,n24,n23,n03.symm,n34,n23.symm]) (by simp []) (by simp [a01.symm,a14,a12,a13])
  obtain ⟨x5,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x4,x2,x3,x5] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x1,x3] [x4] 2 d2 (by simp [n01,n03,n01.symm,n13,n03.symm,n13.symm]) (by simp []) (by simp [a02.symm,a12.symm,a23])
  obtain ⟨x6,l2t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x7,l2t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x2 [x0,x1,x3,x6,x7] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x1,x2] [x4] 2 d3 (by simp [n01,n02,n01.symm,n12,n02.symm,n12.symm]) (by simp []) (by simp [a03.symm,a13.symm,a23.symm])
  obtain ⟨x8,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x9,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x0,x1,x2,x8,x9] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x1] [x0,x2,x3] 2 d4 (by simp []) (by simp [n02,n03,n23]) (by simp [a14.symm])
  obtain ⟨x10,l4t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x11,l4t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x4 [x1,x10,x11] at r4
  obtain ⟨P00,g00⟩ := r0.ring hn h (by omega)
  obtain ⟨P01,g01⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨P02,g02⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨P03,g03⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨P11,g11⟩ := r1.ring hn h (by omega)
  obtain ⟨P12,g12⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨P13,g13⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨P14,g14⟩ := r1.ringPair r4 hn c h (by omega)
  obtain ⟨P22,g22⟩ := r2.ring hn h (by omega)
  obtain ⟨P23,g23⟩ := r2.ringPair r3 hn c h (by omega)
  obtain ⟨P33,g33⟩ := r3.ring hn h (by omega)
  obtain ⟨P44,g44⟩ := r4.ring hn h (by omega)
  have bad := unsat3555s1 (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x1 = x2) (x1 = x3) (G.Adj x0 x2) (x2 = x3) (G.Adj x0 x3) (G.Adj x0 x0) (G.Adj x0 x4) (x1 = x4) (x2 = x4) (x3 = x4) (G.Adj x0 x5) (x1 = x5) (x2 = x5) (x3 = x5) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x0 = x5) (x4 = x5) (G.Adj x1 x5) (G.Adj x1 x7) (x0 = x7) (x4 = x7) (x5 = x7) (G.Adj x1 x10) (x0 = x10) (x4 = x10) (x5 = x10) (G.Adj x1 x11) (x0 = x11) (x4 = x11) (x2 = x11) (x3 = x11) (x5 = x11) (x0 = x6) (G.Adj x2 x6) (G.Adj x2 x7) (G.Adj x2 x4) (x4 = x6) (G.Adj x2 x11) (x1 = x11) (x6 = x11) (x7 = x11) (G.Adj x3 x8) (G.Adj x3 x9) (G.Adj x3 x4) (x4 = x8) (x4 = x9) (G.Adj x3 x5) (x5 = x8) (x5 = x9) (G.Adj x3 x6) (x6 = x8) (x6 = x9) (G.Adj x4 x10) (x10 = x11) (G.Adj x4 x11) (G.Adj x4 x5) (G.Adj x4 x7) (x7 = x10) (G.Adj x4 x8) (x8 = x10) (x8 = x11) (G.Adj x4 x9) (x9 = x10) (x9 = x11) (x0 = x0) (x1 = x1) (G.Adj x1 x1) (x2 = x2) (G.Adj x2 x2) (G.Adj x2 x8) (x3 = x3) (G.Adj x3 x3) (G.Adj x3 x11) (x4 = x4) (G.Adj x4 x4) (G.Adj x4 x6) (x5 = x5) (G.Adj x5 x5) (G.Adj x5 x6) (G.Adj x5 x7) (G.Adj x5 x11) (G.Adj x5 x9) (x6 = x6) (G.Adj x6 x6) (G.Adj x6 x11) (x7 = x7) (G.Adj x6 x7) (G.Adj x7 x7) (G.Adj x7 x8) (x8 = x8) (G.Adj x6 x8) (G.Adj x8 x8) (x9 = x9) (G.Adj x6 x9) (G.Adj x8 x9) (G.Adj x9 x9) (x10 = x10) (G.Adj x10 x10) (x11 = x11) (G.Adj x10 x11) (G.Adj x11 x11) (P12 x0) (P12 x4) (P12 x2) (P12 x3) (P12 x5) (P12 x1) (P12 x6) (P12 x7) ((P12 x0 ∧ G.Adj x0 x0)) ((P12 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x4,x2,x3,x5])) ((P12 x4 ∧ G.Adj x0 x4)) ((P12 x2 ∧ G.Adj x0 x2)) ((P12 x5 ∧ G.Adj x0 x5)) ((P12 x1 ∧ G.Adj x0 x1)) ((P12 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x4,x2,x3,x5])) ((P12 x6 ∧ G.Adj x0 x6)) ((P12 x6 ∧ G.Adj x0 x6 ∧ x6 ∉ [x0,x4,x2,x3,x5])) ((P12 x7 ∧ G.Adj x0 x7)) ((P12 x7 ∧ G.Adj x0 x7 ∧ x7 ∉ [x0,x4,x2,x3,x5])) ((P12 x0 ∧ G.Adj x4 x0)) ((P12 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x0,x4,x2,x3,x5])) ((P12 x4 ∧ G.Adj x4 x4)) ((P12 x2 ∧ G.Adj x4 x2)) ((P12 x3 ∧ G.Adj x4 x3)) ((P12 x3 ∧ G.Adj x4 x3 ∧ x3 ∉ [x0,x4,x2,x3,x5])) ((P12 x5 ∧ G.Adj x4 x5)) ((P12 x1 ∧ G.Adj x4 x1)) ((P12 x1 ∧ G.Adj x4 x1 ∧ x1 ∉ [x0,x4,x2,x3,x5])) ((P12 x6 ∧ G.Adj x4 x6 ∧ x6 ∉ [x0,x4,x2,x3,x5])) ((P12 x7 ∧ G.Adj x4 x7)) ((P12 x7 ∧ G.Adj x4 x7 ∧ x7 ∉ [x0,x4,x2,x3,x5])) ((P12 x0 ∧ G.Adj x3 x0)) ((P12 x0 ∧ G.Adj x3 x0 ∧ x0 ∉ [x0,x4,x2,x3,x5])) ((P12 x4 ∧ G.Adj x3 x4)) ((P12 x2 ∧ G.Adj x3 x2)) ((P12 x3 ∧ G.Adj x3 x3)) ((P12 x3 ∧ G.Adj x3 x3 ∧ x3 ∉ [x0,x4,x2,x3,x5])) ((P12 x1 ∧ G.Adj x3 x1)) ((P12 x1 ∧ G.Adj x3 x1 ∧ x1 ∉ [x0,x4,x2,x3,x5])) ((P12 x6 ∧ G.Adj x3 x6 ∧ x6 ∉ [x0,x4,x2,x3,x5])) ((P12 x7 ∧ G.Adj x3 x7 ∧ x7 ∉ [x0,x4,x2,x3,x5])) ((P12 x0 ∧ G.Adj x5 x0)) ((P12 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x0,x4,x2,x3,x5])) ((P12 x4 ∧ G.Adj x5 x4)) ((P12 x2 ∧ G.Adj x5 x2)) ((P12 x5 ∧ G.Adj x5 x5)) ((P12 x1 ∧ G.Adj x5 x1)) ((P12 x1 ∧ G.Adj x5 x1 ∧ x1 ∉ [x0,x4,x2,x3,x5])) ((P12 x6 ∧ G.Adj x5 x6 ∧ x6 ∉ [x0,x4,x2,x3,x5])) ((P12 x7 ∧ G.Adj x5 x7 ∧ x7 ∉ [x0,x4,x2,x3,x5])) ((P12 x0 ∧ G.Adj x6 x0)) ((P12 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x0,x4,x2,x3,x5])) ((P12 x4 ∧ G.Adj x6 x4)) ((P12 x2 ∧ G.Adj x6 x2)) ((P12 x3 ∧ G.Adj x6 x3)) ((P12 x3 ∧ G.Adj x6 x3 ∧ x3 ∉ [x0,x4,x2,x3,x5])) ((P12 x5 ∧ G.Adj x6 x5)) ((P12 x1 ∧ G.Adj x6 x1)) ((P12 x1 ∧ G.Adj x6 x1 ∧ x1 ∉ [x0,x4,x2,x3,x5])) ((P12 x6 ∧ G.Adj x6 x6)) ((P12 x6 ∧ G.Adj x6 x6 ∧ x6 ∉ [x0,x4,x2,x3,x5])) ((P12 x7 ∧ G.Adj x6 x7)) ((P12 x7 ∧ G.Adj x6 x7 ∧ x7 ∉ [x0,x4,x2,x3,x5])) ((P12 x0 ∧ G.Adj x7 x0)) ((P12 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x0,x4,x2,x3,x5])) ((P12 x4 ∧ G.Adj x7 x4)) ((P12 x2 ∧ G.Adj x7 x2)) ((P12 x5 ∧ G.Adj x7 x5)) ((P12 x1 ∧ G.Adj x7 x1)) ((P12 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x0,x4,x2,x3,x5])) ((P12 x6 ∧ G.Adj x7 x6 ∧ x6 ∉ [x0,x4,x2,x3,x5])) ((P12 x7 ∧ G.Adj x7 x7)) ((P12 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x0,x4,x2,x3,x5])) (P13 x0) (P13 x4) (P13 x2) (P13 x3) (P13 x5) (P13 x1) (P13 x8) (P13 x9) ((P13 x0 ∧ G.Adj x0 x0)) ((P13 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x4,x2,x3,x5])) ((P13 x4 ∧ G.Adj x0 x4)) ((P13 x3 ∧ G.Adj x0 x3)) ((P13 x5 ∧ G.Adj x0 x5)) ((P13 x1 ∧ G.Adj x0 x1)) ((P13 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x4,x2,x3,x5])) ((P13 x8 ∧ G.Adj x0 x8)) ((P13 x8 ∧ G.Adj x0 x8 ∧ x8 ∉ [x0,x4,x2,x3,x5])) ((P13 x9 ∧ G.Adj x0 x9)) ((P13 x9 ∧ G.Adj x0 x9 ∧ x9 ∉ [x0,x4,x2,x3,x5])) ((P13 x0 ∧ G.Adj x4 x0)) ((P13 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x0,x4,x2,x3,x5])) ((P13 x4 ∧ G.Adj x4 x4)) ((P13 x2 ∧ G.Adj x4 x2)) ((P13 x2 ∧ G.Adj x4 x2 ∧ x2 ∉ [x0,x4,x2,x3,x5])) ((P13 x3 ∧ G.Adj x4 x3)) ((P13 x1 ∧ G.Adj x4 x1)) ((P13 x1 ∧ G.Adj x4 x1 ∧ x1 ∉ [x0,x4,x2,x3,x5])) ((P13 x8 ∧ G.Adj x4 x8 ∧ x8 ∉ [x0,x4,x2,x3,x5])) ((P13 x9 ∧ G.Adj x4 x9 ∧ x9 ∉ [x0,x4,x2,x3,x5])) ((P13 x0 ∧ G.Adj x2 x0)) ((P13 x0 ∧ G.Adj x2 x0 ∧ x0 ∉ [x0,x4,x2,x3,x5])) ((P13 x4 ∧ G.Adj x2 x4)) ((P13 x2 ∧ G.Adj x2 x2)) ((P13 x2 ∧ G.Adj x2 x2 ∧ x2 ∉ [x0,x4,x2,x3,x5])) ((P13 x3 ∧ G.Adj x2 x3)) ((P13 x1 ∧ G.Adj x2 x1)) ((P13 x1 ∧ G.Adj x2 x1 ∧ x1 ∉ [x0,x4,x2,x3,x5])) ((P13 x8 ∧ G.Adj x2 x8 ∧ x8 ∉ [x0,x4,x2,x3,x5])) ((P13 x9 ∧ G.Adj x2 x9 ∧ x9 ∉ [x0,x4,x2,x3,x5])) ((P13 x0 ∧ G.Adj x5 x0)) ((P13 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x0,x4,x2,x3,x5])) ((P13 x4 ∧ G.Adj x5 x4)) ((P13 x3 ∧ G.Adj x5 x3)) ((P13 x5 ∧ G.Adj x5 x5)) ((P13 x1 ∧ G.Adj x5 x1)) ((P13 x1 ∧ G.Adj x5 x1 ∧ x1 ∉ [x0,x4,x2,x3,x5])) ((P13 x8 ∧ G.Adj x5 x8 ∧ x8 ∉ [x0,x4,x2,x3,x5])) ((P13 x9 ∧ G.Adj x5 x9 ∧ x9 ∉ [x0,x4,x2,x3,x5])) ((P13 x0 ∧ G.Adj x8 x0)) ((P13 x0 ∧ G.Adj x8 x0 ∧ x0 ∉ [x0,x4,x2,x3,x5])) ((P13 x4 ∧ G.Adj x8 x4)) ((P13 x2 ∧ G.Adj x8 x2)) ((P13 x2 ∧ G.Adj x8 x2 ∧ x2 ∉ [x0,x4,x2,x3,x5])) ((P13 x3 ∧ G.Adj x8 x3)) ((P13 x1 ∧ G.Adj x8 x1)) ((P13 x1 ∧ G.Adj x8 x1 ∧ x1 ∉ [x0,x4,x2,x3,x5])) ((P13 x8 ∧ G.Adj x8 x8)) ((P13 x8 ∧ G.Adj x8 x8 ∧ x8 ∉ [x0,x4,x2,x3,x5])) ((P13 x9 ∧ G.Adj x8 x9 ∧ x9 ∉ [x0,x4,x2,x3,x5])) ((P13 x0 ∧ G.Adj x9 x0)) ((P13 x0 ∧ G.Adj x9 x0 ∧ x0 ∉ [x0,x4,x2,x3,x5])) ((P13 x4 ∧ G.Adj x9 x4)) ((P13 x3 ∧ G.Adj x9 x3)) ((P13 x5 ∧ G.Adj x9 x5)) ((P13 x1 ∧ G.Adj x9 x1)) ((P13 x1 ∧ G.Adj x9 x1 ∧ x1 ∉ [x0,x4,x2,x3,x5])) ((P13 x8 ∧ G.Adj x9 x8 ∧ x8 ∉ [x0,x4,x2,x3,x5])) ((P13 x9 ∧ G.Adj x9 x9)) ((P13 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x0,x4,x2,x3,x5])) (P23 x0) (P23 x1) (P23 x3) (P23 x6) (P23 x7) (P23 x2) (P23 x8) (P23 x9) ((P23 x0 ∧ G.Adj x0 x0)) ((P23 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x1,x3,x6,x7])) ((P23 x3 ∧ G.Adj x0 x3)) ((P23 x6 ∧ G.Adj x0 x6)) ((P23 x7 ∧ G.Adj x0 x7)) ((P23 x2 ∧ G.Adj x0 x2)) ((P23 x2 ∧ G.Adj x0 x2 ∧ x2 ∉ [x0,x1,x3,x6,x7])) ((P23 x8 ∧ G.Adj x0 x8)) ((P23 x8 ∧ G.Adj x0 x8 ∧ x8 ∉ [x0,x1,x3,x6,x7])) ((P23 x9 ∧ G.Adj x0 x9)) ((P23 x9 ∧ G.Adj x0 x9 ∧ x9 ∉ [x0,x1,x3,x6,x7])) ((P23 x0 ∧ G.Adj x1 x0)) ((P23 x0 ∧ G.Adj x1 x0 ∧ x0 ∉ [x0,x1,x3,x6,x7])) ((P23 x1 ∧ G.Adj x1 x1)) ((P23 x1 ∧ G.Adj x1 x1 ∧ x1 ∉ [x0,x1,x3,x6,x7])) ((P23 x3 ∧ G.Adj x1 x3)) ((P23 x6 ∧ G.Adj x1 x6)) ((P23 x7 ∧ G.Adj x1 x7)) ((P23 x2 ∧ G.Adj x1 x2)) ((P23 x2 ∧ G.Adj x1 x2 ∧ x2 ∉ [x0,x1,x3,x6,x7])) ((P23 x8 ∧ G.Adj x1 x8 ∧ x8 ∉ [x0,x1,x3,x6,x7])) ((P23 x0 ∧ G.Adj x6 x0)) ((P23 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x0,x1,x3,x6,x7])) ((P23 x3 ∧ G.Adj x6 x3)) ((P23 x6 ∧ G.Adj x6 x6)) ((P23 x7 ∧ G.Adj x6 x7)) ((P23 x2 ∧ G.Adj x6 x2)) ((P23 x2 ∧ G.Adj x6 x2 ∧ x2 ∉ [x0,x1,x3,x6,x7])) ((P23 x8 ∧ G.Adj x6 x8 ∧ x8 ∉ [x0,x1,x3,x6,x7])) ((P23 x9 ∧ G.Adj x6 x9)) ((P23 x9 ∧ G.Adj x6 x9 ∧ x9 ∉ [x0,x1,x3,x6,x7])) ((P23 x0 ∧ G.Adj x7 x0)) ((P23 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x0,x1,x3,x6,x7])) ((P23 x1 ∧ G.Adj x7 x1)) ((P23 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x0,x1,x3,x6,x7])) ((P23 x3 ∧ G.Adj x7 x3)) ((P23 x6 ∧ G.Adj x7 x6)) ((P23 x7 ∧ G.Adj x7 x7)) ((P23 x2 ∧ G.Adj x7 x2)) ((P23 x2 ∧ G.Adj x7 x2 ∧ x2 ∉ [x0,x1,x3,x6,x7])) ((P23 x8 ∧ G.Adj x7 x8 ∧ x8 ∉ [x0,x1,x3,x6,x7])) ((P23 x0 ∧ G.Adj x8 x0)) ((P23 x0 ∧ G.Adj x8 x0 ∧ x0 ∉ [x0,x1,x3,x6,x7])) ((P23 x3 ∧ G.Adj x8 x3)) ((P23 x6 ∧ G.Adj x8 x6)) ((P23 x7 ∧ G.Adj x8 x7)) ((P23 x2 ∧ G.Adj x8 x2)) ((P23 x2 ∧ G.Adj x8 x2 ∧ x2 ∉ [x0,x1,x3,x6,x7])) ((P23 x8 ∧ G.Adj x8 x8)) ((P23 x8 ∧ G.Adj x8 x8 ∧ x8 ∉ [x0,x1,x3,x6,x7])) ((P23 x9 ∧ G.Adj x8 x9)) ((P23 x9 ∧ G.Adj x8 x9 ∧ x9 ∉ [x0,x1,x3,x6,x7])) ((P23 x0 ∧ G.Adj x9 x0)) ((P23 x0 ∧ G.Adj x9 x0 ∧ x0 ∉ [x0,x1,x3,x6,x7])) ((P23 x1 ∧ G.Adj x9 x1)) ((P23 x1 ∧ G.Adj x9 x1 ∧ x1 ∉ [x0,x1,x3,x6,x7])) ((P23 x3 ∧ G.Adj x9 x3)) ((P23 x7 ∧ G.Adj x9 x7)) ((P23 x2 ∧ G.Adj x9 x2)) ((P23 x2 ∧ G.Adj x9 x2 ∧ x2 ∉ [x0,x1,x3,x6,x7])) ((P23 x8 ∧ G.Adj x9 x8 ∧ x8 ∉ [x0,x1,x3,x6,x7])) ((P23 x9 ∧ G.Adj x9 x9)) ((P23 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x0,x1,x3,x6,x7])) (P44 x1) (P44 x10) (P44 x11) ((P44 x1 ∧ G.Adj x1 x1)) ((P44 x11 ∧ G.Adj x1 x11)) ((P44 x1 ∧ G.Adj x10 x1)) ((P44 x10 ∧ G.Adj x10 x10)) ((P44 x11 ∧ G.Adj x10 x11)) ((P44 x1 ∧ G.Adj x11 x1)) ((P44 x10 ∧ G.Adj x11 x10)) ((P44 x11 ∧ G.Adj x11 x11))
  refine (?_ : ¬ _) bad
  exact (combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => n01 z)
(fun z => n02 z))
(combine
(fun z => n03 z)
(combine
(fun z => n04 z)
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r0.edge 1 (of_decide_eq_true rfl)))
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => z (r0.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r0.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))))
(combine
(combine
(combine
(fun z => noMem ((r0.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))))
(combine
(combine
(fun z => n14 z)
(combine
(fun z => r1.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm)))
(combine
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm)
(combine
(fun z => r1.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => r1.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r1.edge 4 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r1.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r1.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r1.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))))
(combine
(combine
(fun z => r2.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r2.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r2.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r2.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r2.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r2.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => z (r2.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => z (r2.edge 4 (of_decide_eq_true rfl)))
(fun z => noMem ((r2.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r2.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => r3.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r3.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r3.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r3.edge 3 (of_decide_eq_true rfl)))))
(combine
(fun z => z (r3.edge 4 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r3.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r3.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r3.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => r4.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r4.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r4.edge 1 (of_decide_eq_true rfl)))
(fun z => r4.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r4.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r4.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r4.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(fun z => noMem ((r4.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r4.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r4.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => noMem ((r4.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))))
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2)))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => noMem (o2 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(fun z => noMem (o3 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o4 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o4 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))))
(combine
(combine
(fun z => deny g12.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))))
(combine
(combine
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
(combine
(fun z => g12.block x0 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(fun z => g12.block x4 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => g12.block x4 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => g12.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2)))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => g12.block x3 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => g12.block x5 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => g12.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))))))))))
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
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(fun z => g12.block x6 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => g12.block x6 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => g12.block x7 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => deny g13.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => g13.block x0 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))
(combine
(combine
(fun z => g13.block x4 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => g13.block x2 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => g13.outside x3 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => g13.block x5 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => g13.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))
(combine
(combine
(fun z => g13.block x8 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => g13.block x9 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => deny g23.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))
(combine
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
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => g23.block x0 z.1 x1 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => g23.block x1 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(fun z => g23.outside x3 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => g23.block x6 z.1 x1 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(combine
(combine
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => g23.block x7 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(fun z => g23.outside x2 z.1 (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => g23.block x8 z.1 x1 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => g23.block x9 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => deny g44.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => g44.blockOne x1 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => g44.blockOne x10 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => g44.blockOne x10 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => g44.blockOne x11 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => g44.blockOne x11 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))))))))))
end NineQuarters
