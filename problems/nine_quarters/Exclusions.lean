import problems.nine_quarters.Seats
import problems.nine_quarters.cases.CaseOctAAAAAB
import problems.nine_quarters.cases.CaseOctAAAAX
import problems.nine_quarters.cases.CaseOctAAABOO
import problems.nine_quarters.cases.CaseOctAAAD
import problems.nine_quarters.cases.CaseOctAAAXOO
import problems.nine_quarters.cases.CaseOctAABBB
import problems.nine_quarters.cases.CaseOctAABCO
import problems.nine_quarters.cases.CaseOctAABEO
import problems.nine_quarters.cases.CaseOctAABFO
import problems.nine_quarters.cases.CaseOctAABOOO
import problems.nine_quarters.cases.CaseOctAAXOOO
import problems.nine_quarters.cases.CaseOctAAXX
import problems.nine_quarters.cases.CaseOctAAZZ
import problems.nine_quarters.cases.CaseOctABDHH
import problems.nine_quarters.cases.CaseOctABEOO
import problems.nine_quarters.cases.CaseOctABZOO
import problems.nine_quarters.cases.CaseOctADDO
import problems.nine_quarters.cases.CaseOctADEO
import problems.nine_quarters.cases.CaseOctADLOO
import problems.nine_quarters.cases.CaseOctAEEO
import problems.nine_quarters.cases.CaseOctAEFO
import problems.nine_quarters.cases.CaseOctAXOOOO
import problems.nine_quarters.cases.CaseOctBBBE
import problems.nine_quarters.cases.CaseOctBBBXH
import problems.nine_quarters.cases.CaseOctBBDOO
import problems.nine_quarters.cases.CaseOctBBFHH
import problems.nine_quarters.cases.CaseOctBCLLLL
import problems.nine_quarters.cases.CaseOctBDX
import problems.nine_quarters.cases.CaseOctBEOOO
import problems.nine_quarters.cases.CaseOctBEXO
import problems.nine_quarters.cases.CaseOctBFFO
import problems.nine_quarters.cases.CaseOctCCLLLV
import problems.nine_quarters.cases.CaseOctCFLLL
import problems.nine_quarters.cases.CaseOctCXA
import problems.nine_quarters.cases.CaseOctDDHV
import problems.nine_quarters.cases.CaseOctDDLL
import problems.nine_quarters.cases.CaseOctDDOOO
import problems.nine_quarters.cases.CaseOctDEHL
import problems.nine_quarters.cases.CaseOctDEHV
import problems.nine_quarters.cases.CaseOctDEOOO
import problems.nine_quarters.cases.CaseOctDFA
import problems.nine_quarters.cases.CaseOctDFHH
import problems.nine_quarters.cases.CaseOctDFOOO
import problems.nine_quarters.cases.CaseOctDHHHHV
import problems.nine_quarters.cases.CaseOctDLLLLL
import problems.nine_quarters.cases.CaseOctEEOOO
import problems.nine_quarters.cases.CaseOctEFHH
import problems.nine_quarters.cases.CaseOctEFOOO
import problems.nine_quarters.cases.CaseOctEHHHHL
import problems.nine_quarters.cases.CaseOctEHHHHV
import problems.nine_quarters.cases.CaseOctEXHHV
import problems.nine_quarters.cases.CaseOctEXLLL
import problems.nine_quarters.cases.CaseOctFFHHL
import problems.nine_quarters.cases.CaseOctFFHHV
import problems.nine_quarters.cases.CaseOctFHHHHH
import problems.nine_quarters.cases.CaseOctFXHHH
import problems.nine_quarters.cases.CaseOctHHHHHHHL
import problems.nine_quarters.cases.CaseOctHHHHHHHV
import problems.nine_quarters.cases.CaseOctXXAOO
import problems.nine_quarters.cases.CaseOctXXX
import problems.nine_quarters.cases.CaseOctYEE
import problems.nine_quarters.cases.CaseOctEGOO
import problems.nine_quarters.cases.CaseOctIIHO

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule.Eight
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem separate {v a t x : Fin n} (p : Free G v a) (e : G.Adj t x) (dt : G.degree t = 3) : a ≠ x := by
  rintro rfl
  exact p.nt t e.symm dt

theorem small {v t a : Fin n} (dt : G.degree t = 3) (p : Free G v a) : t ≠ a := by
  have := p.deg
  grind

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem barOctAAAAAB {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (hx6 : x6 ∈ ts G x0)
    (_nd : [x1,x2,x3,x4,x5,x6].Nodup)
    (m6 : B G x6) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨a0_4,d4⟩ := ts_edge hx4
  obtain ⟨a0_5,d5⟩ := ts_edge hx5
  obtain ⟨a0_6,d6⟩ := ts_edge hx6
  obtain ⟨x7,⟨a6_7,d7,x8,n6_8,a7_8,d8⟩⟩ := m6
  exact excludeOctAAAAAB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1
    (by grind) (by grind) (by grind) (by grind)
    (by grind) (unequal_degrees d1 d7 (by decide)) d2 (by grind)
    (by grind) (by grind) (by grind) (unequal_degrees d2 d7 (by decide))
    d3 (by grind) (by grind) (by grind)
    (unequal_degrees d3 d7 (by decide)) d4 (by grind) (by grind)
    (unequal_degrees d4 d7 (by decide)) d5 (by grind) (unequal_degrees d5 d7 (by decide))
    d6 a6_7.ne a6_7 n6_8
    d7 a7_8.ne a7_8 d8

theorem barOctAAAAX {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (_nd : [x1,x2,x3,x4,x5].Nodup)
    (m5 : L G x5) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨a0_4,d4⟩ := ts_edge hx4
  obtain ⟨a0_5,d5⟩ := ts_edge hx5
  obtain ⟨x6,a5_6,d6⟩ := m5
  exact excludeOctAAAAX hn c h x0 x1 x2 x3 x4 x5 x6
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    d1 (by grind) (by grind) (by grind)
    (by grind) (unequal_degrees d1 d6 (by decide)) d2 (by grind)
    (by grind) (by grind) (unequal_degrees d2 d6 (by decide)) d3
    (by grind) (by grind) (unequal_degrees d3 d6 (by decide)) d4
    (by grind) (unequal_degrees d4 d6 (by decide)) d5 a5_6.ne
    a5_6 d6

theorem barOctAAABOO {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (p5 : Free G x0 x5)
    (p6 : Free G x0 x6)
    (_nd : [x1,x2,x3,x4].Nodup)
    (_ns : [x5,x6].Nodup)
    (m4 : B G x4) : False := by
  have f5 := p5
  have a0_5 := f5.edge
  have f6 := p6
  have a0_6 := f6.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨a0_4,d4⟩ := ts_edge hx4
  obtain ⟨x7,⟨a4_7,d7,x8,n4_8,a7_8,d8⟩⟩ := m4
  exact excludeOctAAABOO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1
    (by grind) (by grind) (by grind) (small d1 f5)
    (small d1 f6) (unequal_degrees d1 d7 (by decide)) d2 (by grind)
    (by grind) (small d2 f5) (small d2 f6) (unequal_degrees d2 d7 (by decide))
    d3 (by grind) (small d3 f5) (small d3 f6)
    (unequal_degrees d3 d7 (by decide)) d4 (small d4 f5) (small d4 f6)
    a4_7.ne a4_7 n4_8 (by grind)
    (separate f5 a4_7 d4) (small d8 f5).symm (separate f6 a4_7 d4) (small d8 f6).symm
    d7 a7_8.ne a7_8 d8
    f5.nt f6.nt

theorem barOctAAAD {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (_nd : [x1,x2,x3,x4].Nodup)
    (m4 : D G x4 5) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨a0_4,d4⟩ := ts_edge hx4
  obtain ⟨x5,x6,a4_5,d5,a4_6,d6⟩ := m4
  exact excludeOctAAAD hn c h x0 x1 x2 x3 x4 x5 x6
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) d1
    (by grind) (by grind) (by grind) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) d2 (by grind) (by grind)
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) d3 (by grind)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) d4 a4_5.ne
    a4_5 a4_6.ne a4_6 d5
    (unequal_degrees d5 d6 (by decide)) d6

theorem barOctAAAXOO {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (p5 : Free G x0 x5)
    (p6 : Free G x0 x6)
    (_nd : [x1,x2,x3,x4].Nodup)
    (_ns : [x5,x6].Nodup)
    (m4 : L G x4) : False := by
  have f5 := p5
  have a0_5 := f5.edge
  have f6 := p6
  have a0_6 := f6.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨a0_4,d4⟩ := ts_edge hx4
  obtain ⟨x7,a4_7,d7⟩ := m4
  exact excludeOctAAAXOO hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) d1 (by grind)
    (by grind) (by grind) (small d1 f5) (small d1 f6)
    (unequal_degrees d1 d7 (by decide)) d2 (by grind) (by grind)
    (small d2 f5) (small d2 f6) (unequal_degrees d2 d7 (by decide)) d3
    (by grind) (small d3 f5) (small d3 f6) (unequal_degrees d3 d7 (by decide))
    d4 (small d4 f5) (small d4 f6) a4_7.ne
    a4_7 (by grind) (separate f5 a4_7 d4) (separate f6 a4_7 d4)
    d7 f5.nt f6.nt

theorem barOctAABBB {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (_nd : [x1,x2,x3,x4,x5].Nodup)
    (m3 : B G x3)
    (m4 : B G x4)
    (m5 : B G x5) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x6,⟨a3_6,d6,x7,n3_7,a6_7,d7⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := ts_edge hx4
  obtain ⟨x8,⟨a4_8,d8,x9,n4_9,a8_9,d9⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := ts_edge hx5
  obtain ⟨x10,⟨a5_10,d10,x11,n5_11,a10_11,d11⟩⟩ := m5
  exact excludeOctAABBB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 (by grind) (by grind)
    (by grind) (by grind) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 (by grind) (by grind)
    (by grind) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 (by grind) (by grind) a3_6.ne
    a3_6 n3_7 (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d10 (by decide))
    d4 (by grind) (unequal_degrees d4 d6 (by decide)) a4_8.ne
    a4_8 n4_9 (unequal_degrees d4 d10 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) a5_10.ne a5_10
    n5_11 d6 a6_7.ne a6_7
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d10 (by decide)) d8 a8_9.ne a8_9
    (unequal_degrees d8 d11 (by decide)) d9 (unequal_degrees d9 d10 (by decide)) d10
    a10_11.ne a10_11 d11

theorem barOctAABCO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2,x3,x4].Nodup)
    (m3 : B G x3)
    (m4 : C G x4) : False := by
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x6,⟨a3_6,d6,x7,n3_7,a6_7,d7⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := ts_edge hx4
  obtain ⟨x8,x10,n8_10,⟨a4_8,d8,x9,n4_9,a8_9,d9⟩,⟨a4_10,d10,x11,n4_11,a10_11,d11⟩⟩ := m4
  exact excludeOctAABCO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 (by grind) (by grind)
    (by grind) (small d1 f5) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 (by grind) (by grind)
    (small d2 f5) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 (by grind) (small d3 f5) a3_6.ne
    a3_6 n3_7 (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d10 (by decide))
    d4 (small d4 f5) (unequal_degrees d4 d6 (by decide)) a4_8.ne
    a4_8 n4_9 a4_10.ne a4_10
    n4_11 (separate f5 a3_6 d3) (small d7 f5).symm (separate f5 a4_8 d4)
    (small d9 f5).symm (separate f5 a4_10 d4) (small d11 f5).symm d6
    a6_7.ne a6_7 (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d10 (by decide)) d8
    a8_9.ne a8_9 n8_10 (unequal_degrees d8 d11 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) d10 a10_11.ne
    a10_11 d11 f5.nt

theorem barOctAABEO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2,x3,x4].Nodup)
    (m3 : B G x3)
    (m4 : D G x4 6) : False := by
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x6,⟨a3_6,d6,x7,n3_7,a6_7,d7⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := ts_edge hx4
  obtain ⟨x8,x9,a4_8,d8,a4_9,d9⟩ := m4
  exact excludeOctAABEO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (by grind) (by grind) (by grind) (small d1 f5)
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2
    (by grind) (by grind) (small d2 f5) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) d3 (by grind)
    (small d3 f5) a3_6.ne a3_6 n3_7
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) d4 (small d4 f5)
    (unequal_degrees d4 d6 (by decide)) a4_8.ne a4_8 a4_9.ne
    a4_9 (separate f5 a3_6 d3) (small d7 f5).symm (separate f5 a4_8 d4)
    (separate f5 a4_9 d4) d6 a6_7.ne a6_7
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) d9
    f5.nt

theorem barOctAABFO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2,x3,x4].Nodup)
    (m3 : B G x3)
    (m4 : D G x4 7) : False := by
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x6,⟨a3_6,d6,x7,n3_7,a6_7,d7⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := ts_edge hx4
  obtain ⟨x8,x9,a4_8,d8,a4_9,d9⟩ := m4
  exact excludeOctAABFO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (by grind) (by grind) (by grind) (small d1 f5)
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2
    (by grind) (by grind) (small d2 f5) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) d3 (by grind)
    (small d3 f5) a3_6.ne a3_6 n3_7
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) d4 (small d4 f5)
    (unequal_degrees d4 d6 (by decide)) a4_8.ne a4_8 a4_9.ne
    a4_9 (separate f5 a3_6 d3) (small d7 f5).symm (separate f5 a4_8 d4)
    (separate f5 a4_9 d4) d6 a6_7.ne a6_7
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) d9
    f5.nt

theorem barOctAABOOO {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (p6 : Free G x0 x6)
    (_nd : [x1,x2,x3].Nodup)
    (_ns : [x4,x5,x6].Nodup)
    (m3 : B G x3) : False := by
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  have f6 := p6
  have a0_6 := f6.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x7,⟨a3_7,d7,x8,n3_8,a7_8,d8⟩⟩ := m3
  exact excludeOctAABOOO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1
    (by grind) (by grind) (small d1 f4) (small d1 f5)
    (small d1 f6) (unequal_degrees d1 d7 (by decide)) d2 (by grind)
    (small d2 f4) (small d2 f5) (small d2 f6) (unequal_degrees d2 d7 (by decide))
    d3 (small d3 f4) (small d3 f5) (small d3 f6)
    a3_7.ne a3_7 n3_8 (by grind)
    (by grind) (separate f4 a3_7 d3) (small d8 f4).symm (by grind)
    (separate f5 a3_7 d3) (small d8 f5).symm (separate f6 a3_7 d3) (small d8 f6).symm
    d7 a7_8.ne a7_8 d8
    f4.nt f5.nt f6.nt

theorem barOctAAXOOO {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (p6 : Free G x0 x6)
    (_nd : [x1,x2,x3].Nodup)
    (_ns : [x4,x5,x6].Nodup)
    (m3 : L G x3) : False := by
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  have f6 := p6
  have a0_6 := f6.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x7,a3_7,d7⟩ := m3
  exact excludeOctAAXOOO hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) d1 (by grind)
    (by grind) (small d1 f4) (small d1 f5) (small d1 f6)
    (unequal_degrees d1 d7 (by decide)) d2 (by grind) (small d2 f4)
    (small d2 f5) (small d2 f6) (unequal_degrees d2 d7 (by decide)) d3
    (small d3 f4) (small d3 f5) (small d3 f6) a3_7.ne
    a3_7 (by grind) (by grind) (separate f4 a3_7 d3)
    (by grind) (separate f5 a3_7 d3) (separate f6 a3_7 d3) d7
    f4.nt f5.nt f6.nt

theorem barOctAAXX {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (_nd : [x1,x2,x3,x4].Nodup)
    (m3 : L G x3)
    (m4 : L G x4) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x5,a3_5,d5⟩ := m3
  obtain ⟨a0_4,d4⟩ := ts_edge hx4
  obtain ⟨x6,a4_6,d6⟩ := m4
  exact excludeOctAAXX hn c h x0 x1 x2 x3 x4 x5 x6
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) d1
    (by grind) (by grind) (by grind) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) d2 (by grind) (by grind)
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) d3 (by grind)
    a3_5.ne a3_5 (unequal_degrees d3 d6 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) a4_6.ne a4_6 d5
    d6

theorem barOctAAZZ {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (_nd : [x1,x2,x3,x4].Nodup)
    (m3 : C G x3)
    (m4 : C G x4) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x5,x6,n5_6,⟨a3_5,d5,_⟩,⟨a3_6,d6,_⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := ts_edge hx4
  obtain ⟨x7,x8,n7_8,⟨a4_7,d7,_⟩,⟨a4_8,d8,_⟩⟩ := m4
  exact excludeOctAAZZ hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (by grind) (by grind)
    (by grind) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (by grind)
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    d3 (by grind) a3_5.ne a3_5
    a3_6.ne a3_6 (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) a4_7.ne
    a4_7 a4_8.ne a4_8 d5
    n5_6 d6 d7 n7_8
    d8

theorem barOctABDHH {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Paid G x0 x4)
    (p5 : Paid G x0 x5)
    (_nd : [x1,x2,x3].Nodup)
    (_ns : [x4,x5].Nodup)
    (m2 : B G x2)
    (m3 : D G x3 5) : False := by
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  have d5 := p5.ord.1
  have f5 := p5.free
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x6,⟨a2_6,d6,x7,n2_7,a6_7,d7⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x8,x9,a3_8,d8,a3_9,d9⟩ := m3
  exact excludeOctABDHH hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (by grind) (by grind) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2
    (by grind) (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide)) a2_6.ne
    a2_6 n2_7 (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    d3 (unequal_degrees d3 d4 (by decide)) (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    a3_8.ne a3_8 a3_9.ne a3_9
    d4 (by grind) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (separate f4 a3_8 d3) (unequal_degrees d4 d9 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    (unequal_degrees d5 d7 (by decide)) (separate f5 a3_8 d3) (unequal_degrees d5 d9 (by decide)) d6
    a6_7.ne a6_7 (unequal_degrees d6 d8 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    d9 f4.nt f5.nt (Paid.two hn c h d0 p4)
    (Paid.two hn c h d0 p5)

theorem barOctABEOO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2,x3].Nodup)
    (_ns : [x4,x5].Nodup)
    (m2 : B G x2)
    (m3 : D G x3 6) : False := by
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x6,⟨a2_6,d6,x7,n2_7,a6_7,d7⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x8,x9,a3_8,d8,a3_9,d9⟩ := m3
  exact excludeOctABEOO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (by grind) (by grind) (small d1 f4) (small d1 f5)
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2
    (by grind) (small d2 f4) (small d2 f5) a2_6.ne
    a2_6 n2_7 (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    d3 (small d3 f4) (small d3 f5) (unequal_degrees d3 d6 (by decide))
    a3_8.ne a3_8 a3_9.ne a3_9
    (by grind) (separate f4 a2_6 d2) (small d7 f4).symm (separate f4 a3_8 d3)
    (separate f4 a3_9 d3) (separate f5 a2_6 d2) (small d7 f5).symm (separate f5 a3_8 d3)
    (separate f5 a3_9 d3) d6 a6_7.ne a6_7
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) d9
    f4.nt f5.nt

theorem barOctABZOO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2,x3].Nodup)
    (_ns : [x4,x5].Nodup)
    (m2 : B G x2)
    (m3 : C G x3) : False := by
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x6,⟨a2_6,d6,x7,n2_7,a6_7,d7⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x8,x9,n8_9,⟨a3_8,d8,_⟩,⟨a3_9,d9,_⟩⟩ := m3
  exact excludeOctABZOO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (by grind) (by grind) (small d1 f4) (small d1 f5)
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2
    (by grind) (small d2 f4) (small d2 f5) a2_6.ne
    a2_6 n2_7 (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    d3 (small d3 f4) (small d3 f5) (unequal_degrees d3 d6 (by decide))
    a3_8.ne a3_8 a3_9.ne a3_9
    (by grind) (separate f4 a2_6 d2) (small d7 f4).symm (separate f4 a3_8 d3)
    (separate f4 a3_9 d3) (separate f5 a2_6 d2) (small d7 f5).symm (separate f5 a3_8 d3)
    (separate f5 a3_9 d3) d6 a6_7.ne a6_7
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) d8
    n8_9 d9 f4.nt f5.nt

theorem barOctADDO {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Free G x0 x4)
    (_nd : [x1,x2,x3].Nodup)
    (m2 : D G x2 5)
    (m3 : D G x3 5) : False := by
  have f4 := p4
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x5,x6,a2_5,d5,a2_6,d6⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x7,x8,a3_7,d7,a3_8,d8⟩ := m3
  exact excludeOctADDO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (by grind) (by grind)
    (small d1 f4) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (small d2 f4)
    a2_5.ne a2_5 a2_6.ne a2_6
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3 (small d3 f4)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) a3_7.ne a3_7
    a3_8.ne a3_8 (separate f4 a2_5 d2) (separate f4 a2_6 d2)
    (separate f4 a3_7 d3) (separate f4 a3_8 d3) d5 (unequal_degrees d5 d6 (by decide))
    (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) d8 f4.nt

theorem barOctADEO {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Free G x0 x4)
    (_nd : [x1,x2,x3].Nodup)
    (m2 : D G x2 5)
    (m3 : D G x3 6) : False := by
  have f4 := p4
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x5,x6,a2_5,d5,a2_6,d6⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x7,x8,a3_7,d7,a3_8,d8⟩ := m3
  exact excludeOctADEO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (by grind) (by grind)
    (small d1 f4) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (small d2 f4)
    a2_5.ne a2_5 a2_6.ne a2_6
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3 (small d3 f4)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) a3_7.ne a3_7
    a3_8.ne a3_8 (separate f4 a2_5 d2) (separate f4 a2_6 d2)
    (separate f4 a3_7 d3) (separate f4 a3_8 d3) d5 (unequal_degrees d5 d6 (by decide))
    (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) d8 f4.nt

theorem barOctADLOO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3) (d3 : G.degree x3 = 4)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5].Nodup)
    (m2 : D G x2 5) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x6,x7,a2_6,d6,a2_7,d7⟩ := m2
  exact excludeOctADLOO hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) d1 (by grind) (unequal_degrees d1 d3 (by decide))
    (small d1 f4) (small d1 f5) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    d2 (unequal_degrees d2 d3 (by decide)) (small d2 f4) (small d2 f5)
    a2_6.ne a2_6 a2_7.ne a2_7
    d3 (by grind) (by grind) (separate f3 a2_6 d2)
    (unequal_degrees d3 d7 (by decide)) (by grind) (separate f4 a2_6 d2) (separate f4 a2_7 d2)
    (separate f5 a2_6 d2) (separate f5 a2_7 d2) d6 (unequal_degrees d6 d7 (by decide))
    d7 f3.nt f4.nt f5.nt

theorem barOctAEEO {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Free G x0 x4)
    (_nd : [x1,x2,x3].Nodup)
    (m2 : D G x2 6)
    (m3 : D G x3 6) : False := by
  have f4 := p4
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x5,x6,a2_5,d5,a2_6,d6⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x7,x8,a3_7,d7,a3_8,d8⟩ := m3
  exact excludeOctAEEO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (by grind) (by grind)
    (small d1 f4) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (small d2 f4)
    a2_5.ne a2_5 a2_6.ne a2_6
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3 (small d3 f4)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) a3_7.ne a3_7
    a3_8.ne a3_8 (separate f4 a2_5 d2) (separate f4 a2_6 d2)
    (separate f4 a3_7 d3) (separate f4 a3_8 d3) d5 (unequal_degrees d5 d6 (by decide))
    (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) d8 f4.nt

theorem barOctAEFO {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Free G x0 x4)
    (_nd : [x1,x2,x3].Nodup)
    (m2 : D G x2 6)
    (m3 : D G x3 7) : False := by
  have f4 := p4
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x5,x6,a2_5,d5,a2_6,d6⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x7,x8,a3_7,d7,a3_8,d8⟩ := m3
  exact excludeOctAEFO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (by grind) (by grind)
    (small d1 f4) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (small d2 f4)
    a2_5.ne a2_5 a2_6.ne a2_6
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3 (small d3 f4)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) a3_7.ne a3_7
    a3_8.ne a3_8 (separate f4 a2_5 d2) (separate f4 a2_6 d2)
    (separate f4 a3_7 d3) (separate f4 a3_8 d3) d5 (unequal_degrees d5 d6 (by decide))
    (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) d8 f4.nt

theorem barOctAXOOOO {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (p6 : Free G x0 x6)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5,x6].Nodup)
    (m2 : L G x2) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  have f6 := p6
  have a0_6 := f6.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x7,a2_7,d7⟩ := m2
  exact excludeOctAXOOOO hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) d1 (by grind)
    (small d1 f3) (small d1 f4) (small d1 f5) (small d1 f6)
    (unequal_degrees d1 d7 (by decide)) d2 (small d2 f3) (small d2 f4)
    (small d2 f5) (small d2 f6) a2_7.ne a2_7
    (by grind) (by grind) (by grind) (separate f3 a2_7 d2)
    (by grind) (by grind) (separate f4 a2_7 d2) (by grind)
    (separate f5 a2_7 d2) (separate f6 a2_7 d2) d7 f3.nt
    f4.nt f5.nt f6.nt

theorem barOctBBBE {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (_nd : [x1,x2,x3,x4].Nodup)
    (m1 : B G x1)
    (m2 : B G x2)
    (m3 : B G x3)
    (m4 : D G x4 6) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x5,⟨a1_5,d5,x6,n1_6,a5_6,d6⟩⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x7,⟨a2_7,d7,x8,n2_8,a7_8,d8⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x9,⟨a3_9,d9,x10,n3_10,a9_10,d10⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := ts_edge hx4
  obtain ⟨x11,x12,a4_11,d11,a4_12,d12⟩ := m4
  exact excludeOctBBBE hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide))
    (unequal_degrees d0 d12 (by decide)) d1 (by grind) (by grind)
    (by grind) a1_5.ne a1_5 n1_6
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide))
    d2 (by grind) (by grind) (unequal_degrees d2 d5 (by decide))
    a2_7.ne a2_7 n2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d12 (by decide)) d3 (by grind)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_9.ne a3_9
    n3_10 (unequal_degrees d3 d11 (by decide)) (unequal_degrees d3 d12 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d9 (by decide)) a4_11.ne
    a4_11 a4_12.ne a4_12 d5
    a5_6.ne a5_6 (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d10 (by decide))
    (unequal_degrees d5 d11 (by decide)) (unequal_degrees d5 d12 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d12 (by decide)) d7
    a7_8.ne a7_8 (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide))
    (unequal_degrees d7 d12 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d11 (by decide))
    (unequal_degrees d8 d12 (by decide)) d9 a9_10.ne a9_10
    (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d12 (by decide)) d10 (unequal_degrees d10 d11 (by decide))
    (unequal_degrees d10 d12 (by decide)) d11 (unequal_degrees d11 d12 (by decide)) d12

theorem barOctBBBXH {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (p5 : Paid G x0 x5)
    (_nd : [x1,x2,x3,x4].Nodup)
    (m1 : B G x1)
    (m2 : B G x2)
    (m3 : B G x3)
    (m4 : L G x4) : False := by
  have d5 := p5.ord.1
  have f5 := p5.free
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,⟨a1_6,d6,x7,n1_7,a6_7,d7⟩⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,⟨a2_8,d8,x9,n2_9,a8_9,d9⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x10,⟨a3_10,d10,x11,n3_11,a10_11,d11⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := ts_edge hx4
  obtain ⟨x12,a4_12,d12⟩ := m4
  exact excludeOctBBBXH hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) d1 (by grind)
    (by grind) (by grind) (unequal_degrees d1 d5 (by decide)) a1_6.ne
    a1_6 n1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d12 (by decide)) d2 (by grind) (by grind)
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) a2_8.ne a2_8
    n2_9 (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d12 (by decide)) d3
    (by grind) (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_10.ne a3_10 n3_11 (unequal_degrees d3 d12 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d10 (by decide)) a4_12.ne a4_12 d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d11 (by decide)) (separate f5 a4_12 d4) d6
    a6_7.ne a6_7 (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide))
    (unequal_degrees d6 d12 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d10 (by decide))
    (unequal_degrees d7 d12 (by decide)) d8 a8_9.ne a8_9
    (unequal_degrees d8 d11 (by decide)) (unequal_degrees d8 d12 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d12 (by decide)) d10 a10_11.ne a10_11
    (unequal_degrees d10 d12 (by decide)) d11 (unequal_degrees d11 d12 (by decide)) d12
    f5.nt (Paid.two hn c h d0 p5)

theorem barOctBBDOO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2,x3].Nodup)
    (_ns : [x4,x5].Nodup)
    (m1 : B G x1)
    (m2 : B G x2)
    (m3 : D G x3 5) : False := by
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,⟨a1_6,d6,x7,n1_7,a6_7,d7⟩⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,⟨a2_8,d8,x9,n2_9,a8_9,d9⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x10,x11,a3_10,d10,a3_11,d11⟩ := m3
  exact excludeOctBBDOO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 (by grind) (by grind)
    (small d1 f4) (small d1 f5) a1_6.ne a1_6
    n1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    d2 (by grind) (small d2 f4) (small d2 f5)
    (unequal_degrees d2 d6 (by decide)) a2_8.ne a2_8 n2_9
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3 (small d3 f4)
    (small d3 f5) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d8 (by decide)) a3_10.ne
    a3_10 a3_11.ne a3_11 (by grind)
    (separate f4 a1_6 d1) (small d7 f4).symm (separate f4 a2_8 d2) (small d9 f4).symm
    (separate f4 a3_10 d3) (separate f4 a3_11 d3) (separate f5 a1_6 d1) (small d7 f5).symm
    (separate f5 a2_8 d2) (small d9 f5).symm (separate f5 a3_10 d3) (separate f5 a3_11 d3)
    d6 a6_7.ne a6_7 (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d10 (by decide))
    (unequal_degrees d7 d11 (by decide)) d8 a8_9.ne a8_9
    (unequal_degrees d8 d10 (by decide)) d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    d10 (unequal_degrees d10 d11 (by decide)) d11 f4.nt
    f5.nt

theorem barOctBBFHH {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Paid G x0 x4)
    (p5 : Paid G x0 x5)
    (_nd : [x1,x2,x3].Nodup)
    (_ns : [x4,x5].Nodup)
    (m1 : B G x1)
    (m2 : B G x2)
    (m3 : D G x3 7) : False := by
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  have d5 := p5.ord.1
  have f5 := p5.free
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,⟨a1_6,d6,x7,n1_7,a6_7,d7⟩⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,⟨a2_8,d8,x9,n2_9,a8_9,d9⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x10,x11,a3_10,d10,a3_11,d11⟩ := m3
  exact excludeOctBBFHH hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 (by grind) (by grind)
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) a1_6.ne a1_6
    n1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    d2 (by grind) (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) a2_8.ne a2_8 n2_9
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3 (unequal_degrees d3 d4 (by decide))
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d8 (by decide)) a3_10.ne
    a3_10 a3_11.ne a3_11 d4
    (by grind) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (separate f4 a3_10 d3) (unequal_degrees d4 d11 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d9 (by decide))
    (separate f5 a3_10 d3) (unequal_degrees d5 d11 (by decide)) d6 a6_7.ne
    a6_7 (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide))
    d8 a8_9.ne a8_9 (unequal_degrees d8 d10 (by decide))
    (unequal_degrees d8 d11 (by decide)) d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    d10 (unequal_degrees d10 d11 (by decide)) d11 (Paid.no7 hn c h p4 d3 a0_3 a3_11 d0 d11)
    (Paid.no7 hn c h p5 d3 a0_3 a3_11 d0 d11) f4.nt f5.nt (Paid.two hn c h d0 p4)
    (Paid.two hn c h d0 p5)

theorem barOctBCLLLL {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3) (d3 : G.degree x3 = 4)
    (p4 : Free G x0 x4) (d4 : G.degree x4 = 4)
    (p5 : Free G x0 x5) (d5 : G.degree x5 = 4)
    (p6 : Free G x0 x6) (d6 : G.degree x6 = 4)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5,x6].Nodup)
    (m1 : B G x1)
    (m2 : C G x2) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  have f6 := p6
  have a0_6 := f6.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x7,⟨a1_7,d7,x8,n1_8,a7_8,d8⟩⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x9,x11,n9_11,⟨a2_9,d9,x10,n2_10,a9_10,d10⟩,⟨a2_11,d11,x12,n2_12,a11_12,d12⟩⟩ := m2
  exact excludeOctBCLLLL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide))
    (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) d1
    (by grind) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) a1_7.ne a1_7 n1_8
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d11 (by decide)) d2 (unequal_degrees d2 d3 (by decide))
    (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    a2_9.ne a2_9 n2_10 a2_11.ne
    a2_11 n2_12 d3 (by grind)
    (by grind) (by grind) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) (unequal_degrees d3 d12 (by decide))
    d4 (by grind) (by grind) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide))
    (unequal_degrees d4 d12 (by decide)) d5 (by grind) (unequal_degrees d5 d7 (by decide))
    (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d11 (by decide))
    (unequal_degrees d5 d12 (by decide)) d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d12 (by decide))
    d7 a7_8.ne a7_8 (unequal_degrees d7 d10 (by decide))
    (unequal_degrees d7 d12 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d11 (by decide))
    d9 a9_10.ne a9_10 n9_11
    (unequal_degrees d9 d12 (by decide)) d10 (unequal_degrees d10 d11 (by decide)) d11
    a11_12.ne a11_12 d12 f3.nt
    f4.nt f5.nt f6.nt

theorem barOctBDX {x0 x1 x2 x3 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (_nd : [x1,x2,x3].Nodup)
    (m1 : B G x1)
    (m2 : D G x2 5)
    (m3 : L G x3) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x4,⟨a1_4,d4,x5,n1_5,a4_5,d5⟩⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x6,x7,a2_6,d6,a2_7,d7⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x8,a3_8,d8⟩ := m3
  exact excludeOctBDX hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 (unequal_degrees d0 d4 (by decide))
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide))
    d1 (by grind) (by grind) a1_4.ne
    a1_4 n1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (unequal_degrees d2 d4 (by decide))
    a2_6.ne a2_6 a2_7.ne a2_7
    (unequal_degrees d2 d8 (by decide)) d3 (unequal_degrees d3 d4 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) a3_8.ne a3_8 d4
    a4_5.ne a4_5 (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d8 (by decide))
    d5 (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    d8

theorem barOctBEOOO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5].Nodup)
    (m1 : B G x1)
    (m2 : D G x2 6) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,⟨a1_6,d6,x7,n1_7,a6_7,d7⟩⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,x9,a2_8,d8,a2_9,d9⟩ := m2
  exact excludeOctBEOOO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (by grind) (small d1 f3) (small d1 f4) (small d1 f5)
    a1_6.ne a1_6 n1_7 (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) d2 (small d2 f3) (small d2 f4)
    (small d2 f5) (unequal_degrees d2 d6 (by decide)) a2_8.ne a2_8
    a2_9.ne a2_9 (by grind) (by grind)
    (separate f3 a1_6 d1) (small d7 f3).symm (separate f3 a2_8 d2) (separate f3 a2_9 d2)
    (by grind) (separate f4 a1_6 d1) (small d7 f4).symm (separate f4 a2_8 d2)
    (separate f4 a2_9 d2) (separate f5 a1_6 d1) (small d7 f5).symm (separate f5 a2_8 d2)
    (separate f5 a2_9 d2) d6 a6_7.ne a6_7
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) d9
    f3.nt f4.nt f5.nt

theorem barOctBEXO {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Free G x0 x4)
    (_nd : [x1,x2,x3].Nodup)
    (m1 : B G x1)
    (m2 : D G x2 6)
    (m3 : L G x3) : False := by
  have f4 := p4
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x5,⟨a1_5,d5,x6,n1_6,a5_6,d6⟩⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x7,x8,a2_7,d7,a2_8,d8⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x9,a3_9,d9⟩ := m3
  exact excludeOctBEXO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1 (by grind)
    (by grind) (small d1 f4) a1_5.ne a1_5
    n1_6 (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    d2 (by grind) (small d2 f4) (unequal_degrees d2 d5 (by decide))
    a2_7.ne a2_7 a2_8.ne a2_8
    (unequal_degrees d2 d9 (by decide)) d3 (small d3 f4) (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) a3_9.ne a3_9
    (separate f4 a1_5 d1) (small d6 f4).symm (separate f4 a2_7 d2) (separate f4 a2_8 d2)
    (separate f4 a3_9 d3) d5 a5_6.ne a5_6
    (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d9 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) d9
    f4.nt

theorem barOctBFFO {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Free G x0 x4)
    (_nd : [x1,x2,x3].Nodup)
    (m1 : B G x1)
    (m2 : D G x2 7)
    (m3 : D G x3 7) : False := by
  have f4 := p4
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x5,⟨a1_5,d5,x6,n1_6,a5_6,d6⟩⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x7,x8,a2_7,d7,a2_8,d8⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x9,x10,a3_9,d9,a3_10,d10⟩ := m3
  exact excludeOctBFFO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide)) d1
    (by grind) (by grind) (small d1 f4) a1_5.ne
    a1_5 n1_6 (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) d2 (by grind)
    (small d2 f4) (unequal_degrees d2 d5 (by decide)) a2_7.ne a2_7
    a2_8.ne a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 (small d3 f4) (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) a3_9.ne a3_9 a3_10.ne
    a3_10 (separate f4 a1_5 d1) (small d6 f4).symm (separate f4 a2_7 d2)
    (separate f4 a2_8 d2) (separate f4 a3_9 d3) (separate f4 a3_10 d3) d5
    a5_6.ne a5_6 (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide))
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d10 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) d10 f4.nt

theorem barOctCCLLLV {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3) (d3 : G.degree x3 = 4)
    (p4 : Free G x0 x4) (d4 : G.degree x4 = 4)
    (p5 : Free G x0 x5) (d5 : G.degree x5 = 4)
    (p6 : Five G x0 x6)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5,x6].Nodup)
    (m1 : C G x1)
    (m2 : C G x2) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  have d6 := p6.degree
  have f6 := p6.toFree
  have a0_6 := f6.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x7,x9,n7_9,⟨a1_7,d7,x8,n1_8,a7_8,d8⟩,⟨a1_9,d9,x10,n1_10,a9_10,d10⟩⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x11,x13,n11_13,⟨a2_11,d11,x12,n2_12,a11_12,d12⟩,⟨a2_13,d13,x14,n2_14,a13_14,d14⟩⟩ := m2
  exact excludeOctCCLLLV hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide))
    (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide))
    (unequal_degrees d0 d14 (by decide)) d1 (by grind) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) a1_7.ne
    a1_7 n1_8 a1_9.ne a1_9
    n1_10 (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d13 (by decide)) d2
    (unequal_degrees d2 d3 (by decide)) (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d9 (by decide)) a2_11.ne a2_11
    n2_12 a2_13.ne a2_13 n2_14
    d3 (by grind) (by grind) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d11 (by decide)) (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d13 (by decide)) (unequal_degrees d3 d14 (by decide))
    d4 (by grind) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide))
    (unequal_degrees d4 d12 (by decide)) (unequal_degrees d4 d13 (by decide)) (unequal_degrees d4 d14 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d11 (by decide)) (unequal_degrees d5 d12 (by decide)) (unequal_degrees d5 d13 (by decide))
    (unequal_degrees d5 d14 (by decide)) d6 (separate f6 a1_7 d1) (unequal_degrees d6 d8 (by decide))
    (separate f6 a1_9 d1) (unequal_degrees d6 d10 (by decide)) (separate f6 a2_11 d2) (unequal_degrees d6 d12 (by decide))
    (separate f6 a2_13 d2) (unequal_degrees d6 d14 (by decide)) d7 a7_8.ne
    a7_8 n7_9 (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide))
    (unequal_degrees d7 d14 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d11 (by decide))
    (unequal_degrees d8 d13 (by decide)) d9 a9_10.ne a9_10
    (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d14 (by decide)) d10 (unequal_degrees d10 d11 (by decide))
    (unequal_degrees d10 d13 (by decide)) d11 a11_12.ne a11_12
    n11_13 (unequal_degrees d11 d14 (by decide)) d12 (unequal_degrees d12 d13 (by decide))
    d13 a13_14.ne a13_14 d14
    f3.nt f4.nt f5.nt f6.nt

theorem barOctCFLLL {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3) (d3 : G.degree x3 = 4)
    (p4 : Free G x0 x4) (d4 : G.degree x4 = 4)
    (p5 : Free G x0 x5) (d5 : G.degree x5 = 4)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5].Nodup)
    (m1 : C G x1)
    (m2 : D G x2 7) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,x8,n6_8,⟨a1_6,d6,x7,n1_7,a6_7,d7⟩,⟨a1_8,d8,x9,n1_9,a8_9,d9⟩⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x10,x11,a2_10,d10,a2_11,d11⟩ := m2
  exact excludeOctCFLLL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 (by grind) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) a1_6.ne a1_6
    n1_7 a1_8.ne a1_8 n1_9
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) d2 (unequal_degrees d2 d3 (by decide))
    (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_10.ne a2_10 a2_11.ne a2_11
    d3 (by grind) (by grind) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) (separate f3 a2_10 d2)
    (unequal_degrees d3 d11 (by decide)) d4 (by grind) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (separate f4 a2_10 d2)
    (unequal_degrees d4 d11 (by decide)) d5 (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d7 (by decide))
    (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d9 (by decide)) (separate f5 a2_10 d2) (unequal_degrees d5 d11 (by decide))
    d6 a6_7.ne a6_7 n6_8
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) d8
    a8_9.ne a8_9 (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) d11 f3.nt f4.nt
    f5.nt

theorem barOctCXA {x0 x1 x2 x3 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (_nd : [x1,x2,x3].Nodup)
    (m1 : C G x1)
    (m2 : L G x2) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x4,x6,n4_6,⟨a1_4,d4,x5,n1_5,a4_5,d5⟩,⟨a1_6,d6,x7,n1_7,a6_7,d7⟩⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,a2_8,d8⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  exact excludeOctCXA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 (unequal_degrees d0 d4 (by decide))
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide))
    d1 (by grind) (by grind) a1_4.ne
    a1_4 n1_5 a1_6.ne a1_6
    n1_7 (unequal_degrees d1 d8 (by decide)) d2 (by grind)
    (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d6 (by decide)) a2_8.ne a2_8
    d3 (unequal_degrees d3 d4 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 a4_5.ne a4_5 n4_6
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    (unequal_degrees d5 d8 (by decide)) d6 a6_7.ne a6_7
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8

theorem barOctDDHV {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Paid G x0 x3)
    (p4 : Five G x0 x4)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4].Nodup)
    (m1 : D G x1 5)
    (m2 : D G x2 5) : False := by
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.degree
  have f4 := p4.toFree
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x5,x6,a1_5,d5,a1_6,d6⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x7,x8,a2_7,d7,a2_8,d8⟩ := m2
  exact excludeOctDDHV hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (by grind) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) a1_5.ne a1_5 a1_6.ne
    a1_6 (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) d2
    (unequal_degrees d2 d3 (by decide)) (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_7.ne a2_7 a2_8.ne a2_8
    d3 (unequal_degrees d3 d4 (by decide)) (separate f3 a1_5 d1) (unequal_degrees d3 d6 (by decide))
    (separate f3 a2_7 d2) (unequal_degrees d3 d8 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (separate f4 a1_6 d1) (unequal_degrees d4 d7 (by decide)) (separate f4 a2_8 d2) d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) d8 (p3.noV p4)
    f3.nt f4.nt (Paid.two hn c h d0 p3)

theorem barOctDDLL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3) (d3 : G.degree x3 = 4)
    (p4 : Free G x0 x4) (d4 : G.degree x4 = 4)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4].Nodup)
    (m1 : D G x1 5)
    (m2 : D G x2 5) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x5,x6,a1_5,d5,a1_6,d6⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x7,x8,a2_7,d7,a2_8,d8⟩ := m2
  exact excludeOctDDLL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (by grind) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) a1_5.ne a1_5 a1_6.ne
    a1_6 (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) d2
    (unequal_degrees d2 d3 (by decide)) (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_7.ne a2_7 a2_8.ne a2_8
    d3 (by grind) (separate f3 a1_5 d1) (unequal_degrees d3 d6 (by decide))
    (separate f3 a2_7 d2) (unequal_degrees d3 d8 (by decide)) d4 (separate f4 a1_5 d1)
    (unequal_degrees d4 d6 (by decide)) (separate f4 a2_7 d2) (unequal_degrees d4 d8 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) d8 f3.nt
    f4.nt

theorem barOctDDOOO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5].Nodup)
    (m1 : D G x1 5)
    (m2 : D G x2 5) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,x7,a1_6,d6,a1_7,d7⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,x9,a2_8,d8,a2_9,d9⟩ := m2
  exact excludeOctDDOOO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (by grind) (small d1 f3) (small d1 f4) (small d1 f5)
    a1_6.ne a1_6 a1_7.ne a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2 (small d2 f3)
    (small d2 f4) (small d2 f5) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    a2_8.ne a2_8 a2_9.ne a2_9
    (by grind) (by grind) (separate f3 a1_6 d1) (separate f3 a1_7 d1)
    (separate f3 a2_8 d2) (separate f3 a2_9 d2) (by grind) (separate f4 a1_6 d1)
    (separate f4 a1_7 d1) (separate f4 a2_8 d2) (separate f4 a2_9 d2) (separate f5 a1_6 d1)
    (separate f5 a1_7 d1) (separate f5 a2_8 d2) (separate f5 a2_9 d2) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) d9 f3.nt
    f4.nt f5.nt

theorem barOctDEHL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Paid G x0 x3)
    (p4 : Free G x0 x4) (d4 : G.degree x4 = 4)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4].Nodup)
    (m1 : D G x1 5)
    (m2 : D G x2 6) : False := by
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x5,x6,a1_5,d5,a1_6,d6⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x7,x8,a2_7,d7,a2_8,d8⟩ := m2
  exact excludeOctDEHL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (by grind) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) a1_5.ne a1_5 a1_6.ne
    a1_6 (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) d2
    (unequal_degrees d2 d3 (by decide)) (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_7.ne a2_7 a2_8.ne a2_8
    d3 (by grind) (separate f3 a1_5 d1) (unequal_degrees d3 d6 (by decide))
    (separate f3 a2_7 d2) (unequal_degrees d3 d8 (by decide)) d4 (separate f4 a1_5 d1)
    (unequal_degrees d4 d6 (by decide)) (separate f4 a2_7 d2) (unequal_degrees d4 d8 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    f3.nt f4.nt (Paid.two hn c h d0 p3)

theorem barOctDEHV {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Paid G x0 x3)
    (p4 : Five G x0 x4)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4].Nodup)
    (m1 : D G x1 5)
    (m2 : D G x2 6) : False := by
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.degree
  have f4 := p4.toFree
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x5,x6,a1_5,d5,a1_6,d6⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x7,x8,a2_7,d7,a2_8,d8⟩ := m2
  exact excludeOctDEHV hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (by grind) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) a1_5.ne a1_5 a1_6.ne
    a1_6 (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) d2
    (unequal_degrees d2 d3 (by decide)) (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_7.ne a2_7 a2_8.ne a2_8
    d3 (unequal_degrees d3 d4 (by decide)) (separate f3 a1_5 d1) (unequal_degrees d3 d6 (by decide))
    (separate f3 a2_7 d2) (unequal_degrees d3 d8 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (separate f4 a1_6 d1) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    (p3.noV p4) f3.nt f4.nt (Paid.two hn c h d0 p3)

theorem barOctDEOOO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5].Nodup)
    (m1 : D G x1 5)
    (m2 : D G x2 6) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,x7,a1_6,d6,a1_7,d7⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,x9,a2_8,d8,a2_9,d9⟩ := m2
  exact excludeOctDEOOO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (by grind) (small d1 f3) (small d1 f4) (small d1 f5)
    a1_6.ne a1_6 a1_7.ne a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2 (small d2 f3)
    (small d2 f4) (small d2 f5) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    a2_8.ne a2_8 a2_9.ne a2_9
    (by grind) (by grind) (separate f3 a1_6 d1) (separate f3 a1_7 d1)
    (separate f3 a2_8 d2) (separate f3 a2_9 d2) (by grind) (separate f4 a1_6 d1)
    (separate f4 a1_7 d1) (separate f4 a2_8 d2) (separate f4 a2_9 d2) (separate f5 a1_6 d1)
    (separate f5 a1_7 d1) (separate f5 a2_8 d2) (separate f5 a2_9 d2) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) d9
    f3.nt f4.nt f5.nt

theorem barOctDFA {x0 x1 x2 x3 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (_nd : [x1,x2,x3].Nodup)
    (m1 : D G x1 5)
    (m2 : D G x2 7) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x4,x5,a1_4,d4,a1_5,d5⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x6,x7,a2_6,d6,a2_7,d7⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  exact excludeOctDFA hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 (unequal_degrees d0 d4 (by decide))
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide)) d1
    (by grind) (by grind) a1_4.ne a1_4
    a1_5.ne a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    d2 (by grind) (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide))
    a2_6.ne a2_6 a2_7.ne a2_7
    d3 (unequal_degrees d3 d4 (by decide)) (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d7 (by decide))
    d5 (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d7 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) d7

theorem barOctDFHH {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Paid G x0 x3)
    (p4 : Paid G x0 x4)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4].Nodup)
    (m1 : D G x1 5)
    (m2 : D G x2 7) : False := by
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x5,x6,a1_5,d5,a1_6,d6⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x7,x8,a2_7,d7,a2_8,d8⟩ := m2
  exact excludeOctDFHH hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (by grind) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) a1_5.ne a1_5 a1_6.ne
    a1_6 (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) d2
    (unequal_degrees d2 d3 (by decide)) (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_7.ne a2_7 a2_8.ne a2_8
    d3 (by grind) (separate f3 a1_5 d1) (unequal_degrees d3 d6 (by decide))
    (separate f3 a2_7 d2) (unequal_degrees d3 d8 (by decide)) d4 (separate f4 a1_5 d1)
    (unequal_degrees d4 d6 (by decide)) (separate f4 a2_7 d2) (unequal_degrees d4 d8 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    (Paid.no7 hn c h p3 d2 a0_2 a2_8 d0 d8) (Paid.no7 hn c h p4 d2 a0_2 a2_8 d0 d8) f3.nt f4.nt
    (Paid.two hn c h d0 p3) (Paid.two hn c h d0 p4)

theorem barOctDFOOO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5].Nodup)
    (m1 : D G x1 5)
    (m2 : D G x2 7) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,x7,a1_6,d6,a1_7,d7⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,x9,a2_8,d8,a2_9,d9⟩ := m2
  exact excludeOctDFOOO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (by grind) (small d1 f3) (small d1 f4) (small d1 f5)
    a1_6.ne a1_6 a1_7.ne a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2 (small d2 f3)
    (small d2 f4) (small d2 f5) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    a2_8.ne a2_8 a2_9.ne a2_9
    (by grind) (by grind) (separate f3 a1_6 d1) (separate f3 a1_7 d1)
    (separate f3 a2_8 d2) (separate f3 a2_9 d2) (by grind) (separate f4 a1_6 d1)
    (separate f4 a1_7 d1) (separate f4 a2_8 d2) (separate f4 a2_9 d2) (separate f5 a1_6 d1)
    (separate f5 a1_7 d1) (separate f5 a2_8 d2) (separate f5 a2_9 d2) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) d9
    f3.nt f4.nt f5.nt

theorem barOctDHHHHV {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (p2 : Paid G x0 x2)
    (p3 : Paid G x0 x3)
    (p4 : Paid G x0 x4)
    (p5 : Paid G x0 x5)
    (p6 : Five G x0 x6)
    (_ns : [x2,x3,x4,x5,x6].Nodup)
    (m1 : D G x1 5) : False := by
  have d2 := p2.ord.1
  have f2 := p2.free
  have a0_2 := f2.edge
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  have d5 := p5.ord.1
  have f5 := p5.free
  have a0_5 := f5.edge
  have d6 := p6.degree
  have f6 := p6.toFree
  have a0_6 := f6.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x7,x8,a1_7,d7,a1_8,d8⟩ := m1
  exact excludeOctDHHHHV hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) a1_7.ne a1_7 a1_8.ne
    a1_8 d2 (by grind) (by grind)
    (by grind) (unequal_degrees d2 d6 (by decide)) (separate f2 a1_7 d1) (unequal_degrees d2 d8 (by decide))
    d3 (by grind) (by grind) (unequal_degrees d3 d6 (by decide))
    (separate f3 a1_7 d1) (unequal_degrees d3 d8 (by decide)) d4 (by grind)
    (unequal_degrees d4 d6 (by decide)) (separate f4 a1_7 d1) (unequal_degrees d4 d8 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) (separate f5 a1_7 d1) (unequal_degrees d5 d8 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (separate f6 a1_8 d1) d7 (unequal_degrees d7 d8 (by decide))
    d8 (p2.noV p6) (p3.noV p6) (p4.noV p6)
    (p5.noV p6) f2.nt f3.nt f4.nt
    f5.nt f6.nt (Paid.two hn c h d0 p2) (Paid.two hn c h d0 p3)
    (Paid.two hn c h d0 p4) (Paid.two hn c h d0 p5)

theorem barOctDLLLLL {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (p2 : Free G x0 x2) (d2 : G.degree x2 = 4)
    (p3 : Free G x0 x3) (d3 : G.degree x3 = 4)
    (p4 : Free G x0 x4) (d4 : G.degree x4 = 4)
    (p5 : Free G x0 x5) (d5 : G.degree x5 = 4)
    (p6 : Free G x0 x6) (d6 : G.degree x6 = 4)
    (_ns : [x2,x3,x4,x5,x6].Nodup)
    (m1 : D G x1 5) : False := by
  have f2 := p2
  have a0_2 := f2.edge
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  have f6 := p6
  have a0_6 := f6.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x7,x8,a1_7,d7,a1_8,d8⟩ := m1
  exact excludeOctDLLLLL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) a1_7.ne a1_7 a1_8.ne
    a1_8 d2 (by grind) (by grind)
    (by grind) (by grind) (separate f2 a1_7 d1) (unequal_degrees d2 d8 (by decide))
    d3 (by grind) (by grind) (by grind)
    (separate f3 a1_7 d1) (unequal_degrees d3 d8 (by decide)) d4 (by grind)
    (by grind) (separate f4 a1_7 d1) (unequal_degrees d4 d8 (by decide)) d5
    (by grind) (separate f5 a1_7 d1) (unequal_degrees d5 d8 (by decide)) d6
    (separate f6 a1_7 d1) (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    d8 f2.nt f3.nt f4.nt
    f5.nt f6.nt

theorem barOctEEOOO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5].Nodup)
    (m1 : D G x1 6)
    (m2 : D G x2 6) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,x7,a1_6,d6,a1_7,d7⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,x9,a2_8,d8,a2_9,d9⟩ := m2
  exact excludeOctEEOOO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (by grind) (small d1 f3) (small d1 f4) (small d1 f5)
    a1_6.ne a1_6 a1_7.ne a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2 (small d2 f3)
    (small d2 f4) (small d2 f5) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    a2_8.ne a2_8 a2_9.ne a2_9
    (by grind) (by grind) (separate f3 a1_6 d1) (separate f3 a1_7 d1)
    (separate f3 a2_8 d2) (separate f3 a2_9 d2) (by grind) (separate f4 a1_6 d1)
    (separate f4 a1_7 d1) (separate f4 a2_8 d2) (separate f4 a2_9 d2) (separate f5 a1_6 d1)
    (separate f5 a1_7 d1) (separate f5 a2_8 d2) (separate f5 a2_9 d2) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) d9 f3.nt
    f4.nt f5.nt

theorem barOctEFHH {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Paid G x0 x3)
    (p4 : Paid G x0 x4)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4].Nodup)
    (m1 : D G x1 6)
    (m2 : D G x2 7) : False := by
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x5,x6,a1_5,d5,a1_6,d6⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x7,x8,a2_7,d7,a2_8,d8⟩ := m2
  exact excludeOctEFHH hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (by grind) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) a1_5.ne a1_5 a1_6.ne
    a1_6 (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) d2
    (unequal_degrees d2 d3 (by decide)) (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_7.ne a2_7 a2_8.ne a2_8
    d3 (by grind) (separate f3 a1_5 d1) (unequal_degrees d3 d6 (by decide))
    (separate f3 a2_7 d2) (unequal_degrees d3 d8 (by decide)) d4 (separate f4 a1_5 d1)
    (unequal_degrees d4 d6 (by decide)) (separate f4 a2_7 d2) (unequal_degrees d4 d8 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    (Paid.no7 hn c h p3 d2 a0_2 a2_8 d0 d8) (Paid.no7 hn c h p4 d2 a0_2 a2_8 d0 d8) f3.nt f4.nt
    (Paid.two hn c h d0 p3) (Paid.two hn c h d0 p4)

theorem barOctEFOOO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5].Nodup)
    (m1 : D G x1 6)
    (m2 : D G x2 7) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,x7,a1_6,d6,a1_7,d7⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,x9,a2_8,d8,a2_9,d9⟩ := m2
  exact excludeOctEFOOO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (by grind) (small d1 f3) (small d1 f4) (small d1 f5)
    a1_6.ne a1_6 a1_7.ne a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2 (small d2 f3)
    (small d2 f4) (small d2 f5) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    a2_8.ne a2_8 a2_9.ne a2_9
    (by grind) (by grind) (separate f3 a1_6 d1) (separate f3 a1_7 d1)
    (separate f3 a2_8 d2) (separate f3 a2_9 d2) (by grind) (separate f4 a1_6 d1)
    (separate f4 a1_7 d1) (separate f4 a2_8 d2) (separate f4 a2_9 d2) (separate f5 a1_6 d1)
    (separate f5 a1_7 d1) (separate f5 a2_8 d2) (separate f5 a2_9 d2) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) d9
    f3.nt f4.nt f5.nt

theorem barOctEHHHHL {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (p2 : Paid G x0 x2)
    (p3 : Paid G x0 x3)
    (p4 : Paid G x0 x4)
    (p5 : Paid G x0 x5)
    (p6 : Free G x0 x6) (d6 : G.degree x6 = 4)
    (_ns : [x2,x3,x4,x5,x6].Nodup)
    (m1 : D G x1 6) : False := by
  have d2 := p2.ord.1
  have f2 := p2.free
  have a0_2 := f2.edge
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  have d5 := p5.ord.1
  have f5 := p5.free
  have a0_5 := f5.edge
  have f6 := p6
  have a0_6 := f6.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x7,x8,a1_7,d7,a1_8,d8⟩ := m1
  exact excludeOctEHHHHL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) a1_7.ne a1_7 a1_8.ne
    a1_8 d2 (by grind) (by grind)
    (by grind) (by grind) (separate f2 a1_7 d1) (unequal_degrees d2 d8 (by decide))
    d3 (by grind) (by grind) (by grind)
    (separate f3 a1_7 d1) (unequal_degrees d3 d8 (by decide)) d4 (by grind)
    (by grind) (separate f4 a1_7 d1) (unequal_degrees d4 d8 (by decide)) d5
    (by grind) (separate f5 a1_7 d1) (unequal_degrees d5 d8 (by decide)) d6
    (separate f6 a1_7 d1) (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    d8 f2.nt f3.nt f4.nt
    f5.nt f6.nt (Paid.two hn c h d0 p2) (Paid.two hn c h d0 p3)
    (Paid.two hn c h d0 p4) (Paid.two hn c h d0 p5)

theorem barOctEHHHHV {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (p2 : Paid G x0 x2)
    (p3 : Paid G x0 x3)
    (p4 : Paid G x0 x4)
    (p5 : Paid G x0 x5)
    (p6 : Five G x0 x6)
    (_ns : [x2,x3,x4,x5,x6].Nodup)
    (m1 : D G x1 6) : False := by
  have d2 := p2.ord.1
  have f2 := p2.free
  have a0_2 := f2.edge
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  have d5 := p5.ord.1
  have f5 := p5.free
  have a0_5 := f5.edge
  have d6 := p6.degree
  have f6 := p6.toFree
  have a0_6 := f6.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x7,x8,a1_7,d7,a1_8,d8⟩ := m1
  exact excludeOctEHHHHV hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) a1_7.ne a1_7 a1_8.ne
    a1_8 d2 (by grind) (by grind)
    (by grind) (unequal_degrees d2 d6 (by decide)) (separate f2 a1_7 d1) (unequal_degrees d2 d8 (by decide))
    d3 (by grind) (by grind) (unequal_degrees d3 d6 (by decide))
    (separate f3 a1_7 d1) (unequal_degrees d3 d8 (by decide)) d4 (by grind)
    (unequal_degrees d4 d6 (by decide)) (separate f4 a1_7 d1) (unequal_degrees d4 d8 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) (separate f5 a1_7 d1) (unequal_degrees d5 d8 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    d8 (p2.noV p6) (p3.noV p6) (p4.noV p6)
    (p5.noV p6) f2.nt f3.nt f4.nt
    f5.nt f6.nt (Paid.two hn c h d0 p2) (Paid.two hn c h d0 p3)
    (Paid.two hn c h d0 p4) (Paid.two hn c h d0 p5)

theorem barOctEXHHV {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Paid G x0 x3)
    (p4 : Paid G x0 x4)
    (p5 : Five G x0 x5)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5].Nodup)
    (m1 : D G x1 6)
    (m2 : L G x2) : False := by
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  have d5 := p5.degree
  have f5 := p5.toFree
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,x7,a1_6,d6,a1_7,d7⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,a2_8,d8⟩ := m2
  exact excludeOctEXHHV hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1 (by grind)
    (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) a1_6.ne
    a1_6 a1_7.ne a1_7 (unequal_degrees d1 d8 (by decide))
    d2 (unequal_degrees d2 d3 (by decide)) (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) a2_8.ne a2_8
    d3 (by grind) (unequal_degrees d3 d5 (by decide)) (separate f3 a1_6 d1)
    (unequal_degrees d3 d7 (by decide)) (separate f3 a2_8 d2) d4 (unequal_degrees d4 d5 (by decide))
    (separate f4 a1_6 d1) (unequal_degrees d4 d7 (by decide)) (separate f4 a2_8 d2) d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    (p3.noV p5) (p4.noV p5) f3.nt f4.nt
    f5.nt (Paid.two hn c h d0 p3) (Paid.two hn c h d0 p4)

theorem barOctEXLLL {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3) (d3 : G.degree x3 = 4)
    (p4 : Free G x0 x4) (d4 : G.degree x4 = 4)
    (p5 : Free G x0 x5) (d5 : G.degree x5 = 4)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5].Nodup)
    (m1 : D G x1 6)
    (m2 : L G x2) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,x7,a1_6,d6,a1_7,d7⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,a2_8,d8⟩ := m2
  exact excludeOctEXLLL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1 (by grind)
    (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) a1_6.ne
    a1_6 a1_7.ne a1_7 (unequal_degrees d1 d8 (by decide))
    d2 (unequal_degrees d2 d3 (by decide)) (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) a2_8.ne a2_8
    d3 (by grind) (by grind) (separate f3 a1_6 d1)
    (unequal_degrees d3 d7 (by decide)) (separate f3 a2_8 d2) d4 (by grind)
    (separate f4 a1_6 d1) (unequal_degrees d4 d7 (by decide)) (separate f4 a2_8 d2) d5
    (separate f5 a1_6 d1) (unequal_degrees d5 d7 (by decide)) (separate f5 a2_8 d2) d6
    (unequal_degrees d6 d7 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    f3.nt f4.nt f5.nt

theorem barOctFFHHL {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Paid G x0 x3)
    (p4 : Paid G x0 x4)
    (p5 : Free G x0 x5) (d5 : G.degree x5 = 4)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5].Nodup)
    (m1 : D G x1 7)
    (m2 : D G x2 7) : False := by
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,x7,a1_6,d6,a1_7,d7⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,x9,a2_8,d8,a2_9,d9⟩ := m2
  exact excludeOctFFHHL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (by grind) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    a1_6.ne a1_6 a1_7.ne a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2 (unequal_degrees d2 d3 (by decide))
    (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    a2_8.ne a2_8 a2_9.ne a2_9
    d3 (by grind) (by grind) (separate f3 a1_6 d1)
    (unequal_degrees d3 d7 (by decide)) (separate f3 a2_8 d2) (unequal_degrees d3 d9 (by decide)) d4
    (by grind) (separate f4 a1_6 d1) (unequal_degrees d4 d7 (by decide)) (separate f4 a2_8 d2)
    (unequal_degrees d4 d9 (by decide)) d5 (separate f5 a1_6 d1) (unequal_degrees d5 d7 (by decide))
    (separate f5 a2_8 d2) (unequal_degrees d5 d9 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) d9 (Paid.no7 hn c h p3 d1 a0_1 a1_7 d0 d7) (Paid.no7 hn c h p3 d2 a0_2 a2_9 d0 d9)
    (Paid.no7 hn c h p4 d1 a0_1 a1_7 d0 d7) (Paid.no7 hn c h p4 d2 a0_2 a2_9 d0 d9) f3.nt f4.nt
    f5.nt (Paid.two hn c h d0 p3) (Paid.two hn c h d0 p4)

theorem barOctFFHHV {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Paid G x0 x3)
    (p4 : Paid G x0 x4)
    (p5 : Five G x0 x5)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5].Nodup)
    (m1 : D G x1 7)
    (m2 : D G x2 7) : False := by
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  have d5 := p5.degree
  have f5 := p5.toFree
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,x7,a1_6,d6,a1_7,d7⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,x9,a2_8,d8,a2_9,d9⟩ := m2
  exact excludeOctFFHHV hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (by grind) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    a1_6.ne a1_6 a1_7.ne a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2 (unequal_degrees d2 d3 (by decide))
    (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    a2_8.ne a2_8 a2_9.ne a2_9
    d3 (by grind) (unequal_degrees d3 d5 (by decide)) (separate f3 a1_6 d1)
    (unequal_degrees d3 d7 (by decide)) (separate f3 a2_8 d2) (unequal_degrees d3 d9 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (separate f4 a1_6 d1) (unequal_degrees d4 d7 (by decide)) (separate f4 a2_8 d2)
    (unequal_degrees d4 d9 (by decide)) d5 (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d7 (by decide))
    (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d9 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) d9 (p3.noV p5) (Paid.no7 hn c h p3 d1 a0_1 a1_7 d0 d7)
    (Paid.no7 hn c h p3 d2 a0_2 a2_9 d0 d9) (p4.noV p5) (Paid.no7 hn c h p4 d1 a0_1 a1_7 d0 d7) (Paid.no7 hn c h p4 d2 a0_2 a2_9 d0 d9)
    f3.nt f4.nt f5.nt (Paid.two hn c h d0 p3)
    (Paid.two hn c h d0 p4)

theorem barOctFHHHHH {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (p2 : Paid G x0 x2)
    (p3 : Paid G x0 x3)
    (p4 : Paid G x0 x4)
    (p5 : Paid G x0 x5)
    (p6 : Paid G x0 x6)
    (_ns : [x2,x3,x4,x5,x6].Nodup)
    (m1 : D G x1 7) : False := by
  have d2 := p2.ord.1
  have f2 := p2.free
  have a0_2 := f2.edge
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  have d5 := p5.ord.1
  have f5 := p5.free
  have a0_5 := f5.edge
  have d6 := p6.ord.1
  have f6 := p6.free
  have a0_6 := f6.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x7,x8,a1_7,d7,a1_8,d8⟩ := m1
  exact excludeOctFHHHHH hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) a1_7.ne a1_7 a1_8.ne
    a1_8 d2 (by grind) (by grind)
    (by grind) (by grind) (separate f2 a1_7 d1) (unequal_degrees d2 d8 (by decide))
    d3 (by grind) (by grind) (by grind)
    (separate f3 a1_7 d1) (unequal_degrees d3 d8 (by decide)) d4 (by grind)
    (by grind) (separate f4 a1_7 d1) (unequal_degrees d4 d8 (by decide)) d5
    (by grind) (separate f5 a1_7 d1) (unequal_degrees d5 d8 (by decide)) d6
    (separate f6 a1_7 d1) (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    d8 (Paid.no7 hn c h p2 d1 a0_1 a1_8 d0 d8) (Paid.no7 hn c h p3 d1 a0_1 a1_8 d0 d8) (Paid.no7 hn c h p4 d1 a0_1 a1_8 d0 d8)
    (Paid.no7 hn c h p5 d1 a0_1 a1_8 d0 d8) (Paid.no7 hn c h p6 d1 a0_1 a1_8 d0 d8) f2.nt f3.nt
    f4.nt f5.nt f6.nt (Paid.two hn c h d0 p2)
    (Paid.two hn c h d0 p3) (Paid.two hn c h d0 p4) (Paid.two hn c h d0 p5) (Paid.two hn c h d0 p6)
    (Paid.cap hn c h p2 p3 p4 p5 p6 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind))

theorem barOctFXHHH {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Paid G x0 x3)
    (p4 : Paid G x0 x4)
    (p5 : Paid G x0 x5)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4,x5].Nodup)
    (m1 : D G x1 7)
    (m2 : L G x2) : False := by
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  have d5 := p5.ord.1
  have f5 := p5.free
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,x7,a1_6,d6,a1_7,d7⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x8,a2_8,d8⟩ := m2
  exact excludeOctFXHHH hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1 (by grind)
    (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) a1_6.ne
    a1_6 a1_7.ne a1_7 (unequal_degrees d1 d8 (by decide))
    d2 (unequal_degrees d2 d3 (by decide)) (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) a2_8.ne a2_8
    d3 (by grind) (by grind) (separate f3 a1_6 d1)
    (unequal_degrees d3 d7 (by decide)) (separate f3 a2_8 d2) d4 (by grind)
    (separate f4 a1_6 d1) (unequal_degrees d4 d7 (by decide)) (separate f4 a2_8 d2) d5
    (separate f5 a1_6 d1) (unequal_degrees d5 d7 (by decide)) (separate f5 a2_8 d2) d6
    (unequal_degrees d6 d7 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    (Paid.no7 hn c h p3 d1 a0_1 a1_7 d0 d7) (Paid.no7 hn c h p4 d1 a0_1 a1_7 d0 d7) (Paid.no7 hn c h p5 d1 a0_1 a1_7 d0 d7) f3.nt
    f4.nt f5.nt (Paid.two hn c h d0 p3) (Paid.two hn c h d0 p4)
    (Paid.two hn c h d0 p5)

theorem barOctHHHHHHHL {x0 x1 x2 x3 x4 x5 x6 x7 x8 : Fin n}
    (d0 : G.degree x0 = 8)
    (p1 : Paid G x0 x1)
    (p2 : Paid G x0 x2)
    (p3 : Paid G x0 x3)
    (p4 : Paid G x0 x4)
    (p5 : Paid G x0 x5)
    (p6 : Paid G x0 x6)
    (p7 : Paid G x0 x7)
    (p8 : Free G x0 x8) (d8 : G.degree x8 = 4)
    (_ns : [x1,x2,x3,x4,x5,x6,x7,x8].Nodup)
    (a1_2 : G.Adj x1 x2) (a1_3 : G.Adj x1 x3) : False := by
  have d1 := p1.ord.1
  have f1 := p1.free
  have a0_1 := f1.edge
  have d2 := p2.ord.1
  have f2 := p2.free
  have a0_2 := f2.edge
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  have d5 := p5.ord.1
  have f5 := p5.free
  have a0_5 := f5.edge
  have d6 := p6.ord.1
  have f6 := p6.free
  have a0_6 := f6.edge
  have d7 := p7.ord.1
  have f7 := p7.free
  have a0_7 := f7.edge
  have f8 := p8
  have a0_8 := f8.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  exact excludeOctHHHHHHHL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 a0_7.ne a0_7 a0_8.ne
    a0_8 d1 a1_2.ne a1_2
    a1_3.ne a1_3 (by grind) (by grind)
    (by grind) (by grind) (by grind) d2
    (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) d3 (by grind)
    (by grind) (by grind) (by grind) (by grind)
    d4 (by grind) (by grind) (by grind)
    (by grind) d5 (by grind) (by grind)
    (by grind) d6 (by grind) (by grind)
    d7 (by grind) d8 f1.nt
    f2.nt f3.nt f4.nt f5.nt
    f6.nt f7.nt f8.nt (Paid.two hn c h d0 p1)
    (Paid.two hn c h d0 p2) (Paid.two hn c h d0 p3) (Paid.two hn c h d0 p4) (Paid.two hn c h d0 p5)
    (Paid.two hn c h d0 p6) (Paid.two hn c h d0 p7) (Paid.cap hn c h p1 p2 p3 p4 p5 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind))

theorem barOctHHHHHHHV {x0 x1 x2 x3 x4 x5 x6 x7 x8 : Fin n}
    (d0 : G.degree x0 = 8)
    (p1 : Paid G x0 x1)
    (p2 : Paid G x0 x2)
    (p3 : Paid G x0 x3)
    (p4 : Paid G x0 x4)
    (p5 : Paid G x0 x5)
    (p6 : Paid G x0 x6)
    (p7 : Paid G x0 x7)
    (p8 : Five G x0 x8)
    (_ns : [x1,x2,x3,x4,x5,x6,x7,x8].Nodup)
    (a1_2 : G.Adj x1 x2) (a1_3 : G.Adj x1 x3) : False := by
  have d1 := p1.ord.1
  have f1 := p1.free
  have a0_1 := f1.edge
  have d2 := p2.ord.1
  have f2 := p2.free
  have a0_2 := f2.edge
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have d4 := p4.ord.1
  have f4 := p4.free
  have a0_4 := f4.edge
  have d5 := p5.ord.1
  have f5 := p5.free
  have a0_5 := f5.edge
  have d6 := p6.ord.1
  have f6 := p6.free
  have a0_6 := f6.edge
  have d7 := p7.ord.1
  have f7 := p7.free
  have a0_7 := f7.edge
  have d8 := p8.degree
  have f8 := p8.toFree
  have a0_8 := f8.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  exact excludeOctHHHHHHHV hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 a0_7.ne a0_7 a0_8.ne
    a0_8 d1 a1_2.ne a1_2
    a1_3.ne a1_3 (by grind) (by grind)
    (by grind) (by grind) (unequal_degrees d1 d8 (by decide)) d2
    (by grind) (by grind) (by grind) (by grind)
    (by grind) (unequal_degrees d2 d8 (by decide)) d3 (by grind)
    (by grind) (by grind) (by grind) (unequal_degrees d3 d8 (by decide))
    d4 (by grind) (by grind) (by grind)
    (unequal_degrees d4 d8 (by decide)) d5 (by grind) (by grind)
    (unequal_degrees d5 d8 (by decide)) d6 (by grind) (unequal_degrees d6 d8 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) d8 (p1.noV p8)
    (p2.noV p8) (p3.noV p8) (p4.noV p8) (p5.noV p8)
    (p6.noV p8) (p7.noV p8) f1.nt f2.nt
    f3.nt f4.nt f5.nt f6.nt
    f7.nt f8.nt (Paid.two hn c h d0 p1) (Paid.two hn c h d0 p2)
    (Paid.two hn c h d0 p3) (Paid.two hn c h d0 p4) (Paid.two hn c h d0 p5) (Paid.two hn c h d0 p6)
    (Paid.two hn c h d0 p7) (Paid.cap hn c h p1 p2 p3 p4 p5 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind))

theorem barOctXXAOO {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (p4 : Free G x0 x4)
    (p5 : Free G x0 x5)
    (_nd : [x1,x2,x3].Nodup)
    (_ns : [x4,x5].Nodup)
    (m1 : L G x1)
    (m2 : L G x2) : False := by
  have f4 := p4
  have a0_4 := f4.edge
  have f5 := p5
  have a0_5 := f5.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x6,a1_6,d6⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x7,a2_7,d7⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  exact excludeOctXXAOO hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) d1 (by grind) (by grind)
    (small d1 f4) (small d1 f5) a1_6.ne a1_6
    (unequal_degrees d1 d7 (by decide)) d2 (by grind) (small d2 f4)
    (small d2 f5) (unequal_degrees d2 d6 (by decide)) a2_7.ne a2_7
    d3 (small d3 f4) (small d3 f5) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (by grind) (separate f4 a1_6 d1) (separate f4 a2_7 d2)
    (separate f5 a1_6 d1) (separate f5 a2_7 d2) d6 d7
    f4.nt f5.nt

theorem barOctXXX {x0 x1 x2 x3 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (_nd : [x1,x2,x3].Nodup)
    (m1 : L G x1)
    (m2 : L G x2)
    (m3 : L G x3) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x4,a1_4,d4⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x5,a2_5,d5⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x6,a3_6,d6⟩ := m3
  exact excludeOctXXX hn c h x0 x1 x2 x3 x4 x5 x6
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 (unequal_degrees d0 d4 (by decide))
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) d1 (by grind)
    (by grind) a1_4.ne a1_4 (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) d2 (by grind) (unequal_degrees d2 d4 (by decide))
    a2_5.ne a2_5 (unequal_degrees d2 d6 (by decide)) d3
    (unequal_degrees d3 d4 (by decide)) (unequal_degrees d3 d5 (by decide)) a3_6.ne a3_6
    d4 d5 d6

theorem barOctYEE {x0 x1 x2 x3 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (_nd : [x1,x2,x3].Nodup)
    (m1 : B G x1)
    (m2 : D G x2 6)
    (m3 : D G x3 6) : False := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x4,a1_4,d4,_⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x5,x6,a2_5,d5,a2_6,d6⟩ := m2
  obtain ⟨a0_3,d3⟩ := ts_edge hx3
  obtain ⟨x7,x8,a3_7,d7,a3_8,d8⟩ := m3
  exact excludeOctYEE hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 (unequal_degrees d0 d4 (by decide))
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide))
    d1 (by grind) (by grind) a1_4.ne
    a1_4 (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (unequal_degrees d2 d4 (by decide))
    a2_5.ne a2_5 a2_6.ne a2_6
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3 (unequal_degrees d3 d4 (by decide))
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) a3_7.ne a3_7
    a3_8.ne a3_8 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) d8

theorem barOctEGOO {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Free G x0 x3)
    (p4 : Free G x0 x4)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4].Nodup)
    (m1 : D G x1 6)
    (m2 : Double G x2) : False := by
  have f3 := p3
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x5,x6,a1_5,d5,a1_6,d6⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x7,x8,a2_7,d7,a2_8,d8,x9,n2_9,a8_9,d9⟩ := m2
  exact excludeOctEGOO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1 (by grind)
    (small d1 f3) (small d1 f4) a1_5.ne a1_5
    a1_6.ne a1_6 (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    d2 (small d2 f3) (small d2 f4) (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) a2_7.ne a2_7 a2_8.ne
    a2_8 n2_9 (by grind) (separate f3 a1_5 d1)
    (separate f3 a1_6 d1) (separate f3 a2_7 d2) (separate f3 a2_8 d2) (small d9 f3).symm
    (separate f4 a1_5 d1) (separate f4 a1_6 d1) (separate f4 a2_7 d2) (separate f4 a2_8 d2)
    (small d9 f4).symm d5 (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide))
    (unequal_degrees d5 d9 (by decide)) d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) d8
    a8_9.ne a8_9 d9 f3.nt
    f4.nt

theorem barOctIIHO {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8)
    (hx1 : x1 ∈ ts G x0)
    (hx2 : x2 ∈ ts G x0)
    (p3 : Paid G x0 x3)
    (p4 : Free G x0 x4)
    (_nd : [x1,x2].Nodup)
    (_ns : [x3,x4].Nodup)
    (m1 : Lone G x1)
    (m2 : Lone G x2) : False := by
  have d3 := p3.ord.1
  have f3 := p3.free
  have a0_3 := f3.edge
  have f4 := p4
  have a0_4 := f4.edge
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at _ns
  obtain ⟨a0_1,d1⟩ := ts_edge hx1
  obtain ⟨x5,x6,a1_5,d5,a1_6,d6,k1⟩ := m1
  obtain ⟨a0_2,d2⟩ := ts_edge hx2
  obtain ⟨x7,x8,a2_7,d7,a2_8,d8,k2⟩ := m2
  exact excludeOctIIHO hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (by grind) (unequal_degrees d1 d3 (by decide))
    (small d1 f4) a1_5.ne a1_5 a1_6.ne
    a1_6 (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) d2
    (unequal_degrees d2 d3 (by decide)) (small d2 f4) (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_7.ne a2_7 a2_8.ne a2_8
    d3 (by grind) (separate f3 a1_5 d1) (unequal_degrees d3 d6 (by decide))
    (separate f3 a2_7 d2) (unequal_degrees d3 d8 (by decide)) (separate f4 a1_5 d1) (separate f4 a1_6 d1)
    (separate f4 a2_7 d2) (separate f4 a2_8 d2) d5 (unequal_degrees d5 d6 (by decide))
    (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) d8 (Paid.no6 hn c h p3 d1 a0_1 a1_6 d0 d6 k1) (Paid.no6 hn c h p3 d2 a0_2 a2_8 d0 d8 k2)
    f3.nt f4.nt (Paid.two hn c h d0 p3)

end NineQuarters.Rule.Eight
