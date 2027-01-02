import problems.nine_quarters.Rate
import problems.nine_quarters.cases.CaseSpent6AC
import problems.nine_quarters.cases.CaseSpent6JJ
import problems.nine_quarters.cases.CaseSpent7CD
import problems.nine_quarters.cases.CaseSpent7LD
import problems.nine_quarters.cases.CaseSpent7AAD
import problems.nine_quarters.cases.CaseSpent7AAE
import problems.nine_quarters.cases.CaseSpent7ACC
import problems.nine_quarters.cases.CaseSpent7ACL
import problems.nine_quarters.cases.CaseSpent7ALL
import problems.nine_quarters.cases.CaseSpent7BBC
import problems.nine_quarters.cases.CaseSpent7JJL
import problems.nine_quarters.cases.CaseSpent7JKL
import problems.nine_quarters.cases.CaseSpent7KKL
import problems.nine_quarters.cases.CaseSpent7AAAC
import problems.nine_quarters.cases.CaseSpent7AAAL
import problems.nine_quarters.cases.CaseSpent7AABB
import problems.nine_quarters.cases.CaseSpent8ADD
import problems.nine_quarters.cases.CaseSpent8ADE
import problems.nine_quarters.cases.CaseSpent8ADF
import problems.nine_quarters.cases.CaseSpent8AEE
import problems.nine_quarters.cases.CaseSpent8AEF
import problems.nine_quarters.cases.CaseSpent8CCD
import problems.nine_quarters.cases.CaseSpent8CCE
import problems.nine_quarters.cases.CaseSpent8CCF
import problems.nine_quarters.cases.CaseSpent8CLD
import problems.nine_quarters.cases.CaseSpent8CLE
import problems.nine_quarters.cases.CaseSpent8CLF
import problems.nine_quarters.cases.CaseSpent8LLD
import problems.nine_quarters.cases.CaseSpent8LLE
import problems.nine_quarters.cases.CaseSpent8LLF
import problems.nine_quarters.cases.CaseSpent8AACD
import problems.nine_quarters.cases.CaseSpent8AACE
import problems.nine_quarters.cases.CaseSpent8AACF
import problems.nine_quarters.cases.CaseSpent8AALD
import problems.nine_quarters.cases.CaseSpent8AALE
import problems.nine_quarters.cases.CaseSpent8AALF
import problems.nine_quarters.cases.CaseSpent8ABBD
import problems.nine_quarters.cases.CaseSpent8ABBE
import problems.nine_quarters.cases.CaseSpent8ABBF
import problems.nine_quarters.cases.CaseSpent8ACCC
import problems.nine_quarters.cases.CaseSpent8ACCL
import problems.nine_quarters.cases.CaseSpent8ACLL
import problems.nine_quarters.cases.CaseSpent8ALLL
import problems.nine_quarters.cases.CaseSpent8BBCC
import problems.nine_quarters.cases.CaseSpent8BBCL
import problems.nine_quarters.cases.CaseSpent8BBLL
import problems.nine_quarters.cases.CaseSpent8AAAAD
import problems.nine_quarters.cases.CaseSpent8AAAAE
import problems.nine_quarters.cases.CaseSpent8AAAAF
import problems.nine_quarters.cases.CaseSpent8AAACC
import problems.nine_quarters.cases.CaseSpent8AAACL
import problems.nine_quarters.cases.CaseSpent8AAALL
import problems.nine_quarters.cases.CaseSpent8AABBC
import problems.nine_quarters.cases.CaseSpent8AABBL
import problems.nine_quarters.cases.CaseSpent8ABBBB

open SimpleGraph Finset
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem barSpent6AC {x0 x1 x2 x3 : Fin n}
    (d0 : G.degree x0 = 6) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (nd : [x2,x3].Nodup)
    (m3 : C G x3) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x4,x6,n4_6,⟨a3_4,d4,x5,n3_5,a4_5,d5⟩,⟨a3_6,d6,x7,n3_7,a6_7,d7⟩⟩ := m3
  exact excludeSpent6AC hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 (unequal_degrees d0 d4 (by decide))
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) d2 (by grind)
    (unequal_degrees d2 d4 (by decide)) (unequal_degrees d2 d6 (by decide)) d3 a3_4.ne
    a3_4 n3_5 a3_6.ne a3_6
    n3_7 d4 a4_5.ne a4_5
    n4_6 (unequal_degrees d4 d7 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    d6 a6_7.ne a6_7 d7
    nt1

theorem barSpent6JJ {x0 x1 x2 x3 : Fin n}
    (d0 : G.degree x0 = 6) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (nd : [x2,x3].Nodup)
    (m2 : J G x2 5)
    (m3 : J G x3 5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x4,x6,n4_6,⟨a2_4,d4,x5,n2_5,a4_5,d5⟩,a2_6,d6⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x7,x9,n7_9,⟨a3_7,d7,x8,n3_8,a7_8,d8⟩,a3_9,d9⟩ := m3
  exact excludeSpent6JJ hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 (unequal_degrees d0 d4 (by decide))
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide))
    (unequal_degrees d0 d9 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2 (by grind)
    a2_4.ne a2_4 n2_5 a2_6.ne
    a2_6 (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d9 (by decide)) d3
    (unequal_degrees d3 d4 (by decide)) (unequal_degrees d3 d6 (by decide)) a3_7.ne a3_7
    n3_8 a3_9.ne a3_9 d4
    a4_5.ne a4_5 n4_6 (unequal_degrees d4 d8 (by decide))
    d5 (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d9 (by decide))
    d6 (unequal_degrees d6 d8 (by decide)) d7 a7_8.ne
    a7_8 n7_9 d8 (unequal_degrees d8 d9 (by decide))
    d9 nt1

theorem barSpent7CD {x0 x1 x2 x3 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (nd : [x2,x3].Nodup)
    (m2 : C G x2)
    (m3 : D G x3 5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x4,x6,n4_6,⟨a2_4,d4,x5,n2_5,a4_5,d5⟩,⟨a2_6,d6,x7,n2_7,a6_7,d7⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x8,x9,a3_8,d8,a3_9,d9⟩ := m3
  exact excludeSpent7CD hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 (unequal_degrees d0 d4 (by decide))
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide))
    (unequal_degrees d0 d9 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (outside_low nt1 a3_8 d3) (unequal_degrees d1 d9 (by decide)) d2 (by grind)
    a2_4.ne a2_4 n2_5 a2_6.ne
    a2_6 n2_7 (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    d3 (unequal_degrees d3 d4 (by decide)) (unequal_degrees d3 d6 (by decide)) a3_8.ne
    a3_8 a3_9.ne a3_9 d4
    a4_5.ne a4_5 n4_6 (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) d5 (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide))
    (unequal_degrees d5 d9 (by decide)) d6 a6_7.ne a6_7
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) d9 nt1

theorem barSpent7LD {x0 x1 x2 x3 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (nd : [x2,x3].Nodup)
    (m2 : L G x2)
    (m3 : D G x3 5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x4,a2_4,d4⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x5,x6,a3_5,d5,a3_6,d6⟩ := m3
  exact excludeSpent7LD hn c h x0 x1 x2 x3 x4 x5 x6
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 (unequal_degrees d0 d4 (by decide))
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) d1 (unequal_degrees d1 d2 (by decide))
    (unequal_degrees d1 d3 (by decide)) (outside_low nt1 a2_4 d2) (outside_low nt1 a3_5 d3) (unequal_degrees d1 d6 (by decide))
    d2 (by grind) a2_4.ne a2_4
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) d3 (unequal_degrees d3 d4 (by decide))
    a3_5.ne a3_5 a3_6.ne a3_6
    d4 (unequal_degrees d4 d6 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    d6 nt1

theorem barSpent7AAD {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m4 : D G x4 5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x5,x6,a4_5,d5,a4_6,d6⟩ := m4
  exact excludeSpent7AAD hn c h x0 x1 x2 x3 x4 x5 x6
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (outside_low nt1 a4_5 d4)
    (unequal_degrees d1 d6 (by decide)) d2 (by grind) (by grind)
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) d3 (by grind)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) d4 a4_5.ne
    a4_5 a4_6.ne a4_6 d5
    (unequal_degrees d5 d6 (by decide)) d6 nt1

theorem barSpent7AAE {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m4 : D G x4 6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x5,x6,a4_5,d5,a4_6,d6⟩ := m4
  exact excludeSpent7AAE hn c h x0 x1 x2 x3 x4 x5 x6
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (outside_low nt1 a4_5 d4)
    (unequal_degrees d1 d6 (by decide)) d2 (by grind) (by grind)
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) d3 (by grind)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) d4 a4_5.ne
    a4_5 a4_6.ne a4_6 d5
    (unequal_degrees d5 d6 (by decide)) d6 nt1

theorem barSpent7ACC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m3 : C G x3)
    (m4 : C G x4) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x5,x7,n5_7,⟨a3_5,d5,x6,n3_6,a5_6,d6⟩,⟨a3_7,d7,x8,n3_8,a7_8,d8⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x9,x11,n9_11,⟨a4_9,d9,x10,n4_10,a9_10,d10⟩,⟨a4_11,d11,x12,n4_12,a11_12,d12⟩⟩ := m4
  exact excludeSpent7ACC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide))
    (unequal_degrees d0 d12 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    (unequal_degrees d1 d12 (by decide)) d2 (by grind) (by grind)
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d11 (by decide))
    d3 (by grind) a3_5.ne a3_5
    n3_6 a3_7.ne a3_7 n3_8
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d11 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d7 (by decide)) a4_9.ne a4_9 n4_10
    a4_11.ne a4_11 n4_12 d5
    a5_6.ne a5_6 n5_7 (unequal_degrees d5 d8 (by decide))
    (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide)) d7 a7_8.ne
    a7_8 (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d11 (by decide)) d9 a9_10.ne
    a9_10 n9_11 (unequal_degrees d9 d12 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) d11 a11_12.ne a11_12
    d12 nt1

theorem barSpent7ACL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m3 : C G x3)
    (m4 : L G x4) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x5,x7,n5_7,⟨a3_5,d5,x6,n3_6,a5_6,d6⟩,⟨a3_7,d7,x8,n3_8,a7_8,d8⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x9,a4_9,d9⟩ := m4
  exact excludeSpent7ACL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1 (unequal_degrees d1 d2 (by decide))
    (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (outside_low nt1 a4_9 d4) d2
    (by grind) (by grind) (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d9 (by decide)) d3 (by grind) a3_5.ne
    a3_5 n3_6 a3_7.ne a3_7
    n3_8 (unequal_degrees d3 d9 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d7 (by decide)) a4_9.ne a4_9 d5
    a5_6.ne a5_6 n5_7 (unequal_degrees d5 d8 (by decide))
    (unequal_degrees d5 d9 (by decide)) d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide))
    d7 a7_8.ne a7_8 (unequal_degrees d7 d9 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) d9 nt1

theorem barSpent7ALL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m3 : L G x3)
    (m4 : L G x4) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x5,a3_5,d5⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x6,a4_6,d6⟩ := m4
  exact excludeSpent7ALL hn c h x0 x1 x2 x3 x4 x5 x6
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (outside_low nt1 a3_5 d3)
    (outside_low nt1 a4_6 d4) d2 (by grind) (by grind)
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) d3 (by grind)
    a3_5.ne a3_5 (unequal_degrees d3 d6 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) a4_6.ne a4_6 d5
    d6 nt1

theorem barSpent7BBC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m2 : B G x2)
    (m3 : B G x3)
    (m4 : C G x4) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x5,⟨a2_5,d5,x6,n2_6,a5_6,d6⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x7,⟨a3_7,d7,x8,n3_8,a7_8,d8⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x9,x11,n9_11,⟨a4_9,d9,x10,n4_10,a9_10,d10⟩,⟨a4_11,d11,x12,n4_12,a11_12,d12⟩⟩ := m4
  exact excludeSpent7BBC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide))
    (unequal_degrees d0 d12 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    (unequal_degrees d1 d12 (by decide)) d2 (by grind) (by grind)
    a2_5.ne a2_5 n2_6 (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d11 (by decide)) d3 (by grind)
    (unequal_degrees d3 d5 (by decide)) a3_7.ne a3_7 n3_8
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d11 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d7 (by decide)) a4_9.ne a4_9 n4_10
    a4_11.ne a4_11 n4_12 d5
    a5_6.ne a5_6 (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d10 (by decide))
    (unequal_degrees d5 d12 (by decide)) d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d11 (by decide)) d7 a7_8.ne a7_8
    (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    (unequal_degrees d8 d11 (by decide)) d9 a9_10.ne a9_10
    n9_11 (unequal_degrees d9 d12 (by decide)) d10 (unequal_degrees d10 d11 (by decide))
    d11 a11_12.ne a11_12 d12
    nt1

theorem barSpent7JJL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m2 : J G x2 5)
    (m3 : J G x3 5)
    (m4 : L G x4) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x5,x7,n5_7,⟨a2_5,d5,x6,n2_6,a5_6,d6⟩,a2_7,d7⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x8,x10,n8_10,⟨a3_8,d8,x9,n3_9,a8_9,d9⟩,a3_10,d10⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x11,a4_11,d11⟩ := m4
  exact excludeSpent7JJL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide))
    d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide))
    (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (outside_low nt1 a4_11 d4) d2
    (by grind) (by grind) a2_5.ne a2_5
    n2_6 a2_7.ne a2_7 (unequal_degrees d2 d8 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3 (by grind)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_8.ne a3_8
    n3_9 a3_10.ne a3_10 (unequal_degrees d3 d11 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d10 (by decide)) a4_11.ne a4_11 d5
    a5_6.ne a5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d11 (by decide)) d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d11 (by decide)) d8 a8_9.ne a8_9
    n8_10 (unequal_degrees d8 d11 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d11 (by decide)) d10 (unequal_degrees d10 d11 (by decide)) d11
    nt1

theorem barSpent7JKL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m2 : J G x2 5)
    (m3 : J G x3 6)
    (m4 : L G x4) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x5,x7,n5_7,⟨a2_5,d5,x6,n2_6,a5_6,d6⟩,a2_7,d7⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x8,x10,n8_10,⟨a3_8,d8,x9,n3_9,a8_9,d9⟩,a3_10,d10⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x11,a4_11,d11⟩ := m4
  exact excludeSpent7JKL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide))
    d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide))
    (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (outside_low nt1 a4_11 d4) d2
    (by grind) (by grind) a2_5.ne a2_5
    n2_6 a2_7.ne a2_7 (unequal_degrees d2 d8 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3 (by grind)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_8.ne a3_8
    n3_9 a3_10.ne a3_10 (unequal_degrees d3 d11 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d10 (by decide)) a4_11.ne a4_11 d5
    a5_6.ne a5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d11 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) d8
    a8_9.ne a8_9 (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) d11 nt1

theorem barSpent7KKL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m2 : J G x2 6)
    (m3 : J G x3 6)
    (m4 : L G x4) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x5,x7,n5_7,⟨a2_5,d5,x6,n2_6,a5_6,d6⟩,a2_7,d7⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x8,x10,n8_10,⟨a3_8,d8,x9,n3_9,a8_9,d9⟩,a3_10,d10⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x11,a4_11,d11⟩ := m4
  exact excludeSpent7KKL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide))
    d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide))
    (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (outside_low nt1 a4_11 d4) d2
    (by grind) (by grind) a2_5.ne a2_5
    n2_6 a2_7.ne a2_7 (unequal_degrees d2 d8 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3 (by grind)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_8.ne a3_8
    n3_9 a3_10.ne a3_10 (unequal_degrees d3 d11 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d10 (by decide)) a4_11.ne a4_11 d5
    a5_6.ne a5_6 (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d11 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d11 (by decide)) d8
    a8_9.ne a8_9 (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) d11 nt1

theorem barSpent7AAAC {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m5 : C G x5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x6,x8,n6_8,⟨a5_6,d6,x7,n5_7,a6_7,d7⟩,⟨a5_8,d8,x9,n5_9,a8_9,d9⟩⟩ := m5
  exact excludeSpent7AAAC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    d2 (by grind) (by grind) (by grind)
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide)) d3 (by grind)
    (by grind) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d8 (by decide)) d4
    (by grind) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d8 (by decide)) d5
    a5_6.ne a5_6 n5_7 a5_8.ne
    a5_8 n5_9 d6 a6_7.ne
    a6_7 n6_8 (unequal_degrees d6 d9 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) d8 a8_9.ne a8_9
    d9 nt1

theorem barSpent7AAAL {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m5 : L G x5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x6,a5_6,d6⟩ := m5
  exact excludeSpent7AAAL hn c h x0 x1 x2 x3 x4 x5 x6
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide))
    (unequal_degrees d1 d5 (by decide)) (outside_low nt1 a5_6 d5) d2 (by grind)
    (by grind) (by grind) (unequal_degrees d2 d6 (by decide)) d3
    (by grind) (by grind) (unequal_degrees d3 d6 (by decide)) d4
    (by grind) (unequal_degrees d4 d6 (by decide)) d5 a5_6.ne
    a5_6 d6 nt1

theorem barSpent7AABB {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 7) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m4 : B G x4)
    (m5 : B G x5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x6,⟨a4_6,d6,x7,n4_7,a6_7,d7⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x8,⟨a5_8,d8,x9,n5_9,a8_9,d9⟩⟩ := m5
  exact excludeSpent7AABB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    d2 (by grind) (by grind) (by grind)
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide)) d3 (by grind)
    (by grind) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d8 (by decide)) d4
    (by grind) a4_6.ne a4_6 n4_7
    (unequal_degrees d4 d8 (by decide)) d5 (unequal_degrees d5 d6 (by decide)) a5_8.ne
    a5_8 n5_9 d6 a6_7.ne
    a6_7 (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    d8 a8_9.ne a8_9 d9
    nt1

theorem barSpent8ADD {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m3 : D G x3 5)
    (m4 : D G x4 5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x5,x6,a3_5,d5,a3_6,d6⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x7,x8,a4_7,d7,a4_8,d8⟩ := m4
  exact excludeSpent8ADD hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (outside_low nt1 a3_5 d3) (unequal_degrees d1 d6 (by decide)) (outside_low nt1 a4_7 d4)
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (by grind)
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    d3 (by grind) a3_5.ne a3_5
    a3_6.ne a3_6 (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) a4_7.ne
    a4_7 a4_8.ne a4_8 d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) d8 nt1

theorem barSpent8ADE {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m3 : D G x3 5)
    (m4 : D G x4 6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x5,x6,a3_5,d5,a3_6,d6⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x7,x8,a4_7,d7,a4_8,d8⟩ := m4
  exact excludeSpent8ADE hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (outside_low nt1 a3_5 d3) (unequal_degrees d1 d6 (by decide)) (outside_low nt1 a4_7 d4)
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (by grind)
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    d3 (by grind) a3_5.ne a3_5
    a3_6.ne a3_6 (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) a4_7.ne
    a4_7 a4_8.ne a4_8 d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    nt1

theorem barSpent8ADF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m3 : D G x3 5)
    (m4 : D G x4 7) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x5,x6,a3_5,d5,a3_6,d6⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x7,x8,a4_7,d7,a4_8,d8⟩ := m4
  exact excludeSpent8ADF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (outside_low nt1 a3_5 d3) (unequal_degrees d1 d6 (by decide)) (outside_low nt1 a4_7 d4)
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (by grind)
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    d3 (by grind) a3_5.ne a3_5
    a3_6.ne a3_6 (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) a4_7.ne
    a4_7 a4_8.ne a4_8 d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    nt1

theorem barSpent8AEE {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m3 : D G x3 6)
    (m4 : D G x4 6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x5,x6,a3_5,d5,a3_6,d6⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x7,x8,a4_7,d7,a4_8,d8⟩ := m4
  exact excludeSpent8AEE hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (outside_low nt1 a3_5 d3) (unequal_degrees d1 d6 (by decide)) (outside_low nt1 a4_7 d4)
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (by grind)
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    d3 (by grind) a3_5.ne a3_5
    a3_6.ne a3_6 (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) a4_7.ne
    a4_7 a4_8.ne a4_8 d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) d8 nt1

theorem barSpent8AEF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m3 : D G x3 6)
    (m4 : D G x4 7) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x5,x6,a3_5,d5,a3_6,d6⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x7,x8,a4_7,d7,a4_8,d8⟩ := m4
  exact excludeSpent8AEF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (outside_low nt1 a3_5 d3) (unequal_degrees d1 d6 (by decide)) (outside_low nt1 a4_7 d4)
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (by grind)
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    d3 (by grind) a3_5.ne a3_5
    a3_6.ne a3_6 (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) a4_7.ne
    a4_7 a4_8.ne a4_8 d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    nt1

theorem barSpent8CCD {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m2 : C G x2)
    (m3 : C G x3)
    (m4 : D G x4 5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x5,x7,n5_7,⟨a2_5,d5,x6,n2_6,a5_6,d6⟩,⟨a2_7,d7,x8,n2_8,a7_8,d8⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x9,x11,n9_11,⟨a3_9,d9,x10,n3_10,a9_10,d10⟩,⟨a3_11,d11,x12,n3_12,a11_12,d12⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x13,x14,a4_13,d13,a4_14,d14⟩ := m4
  exact excludeSpent8CCD hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide))
    (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide)) (unequal_degrees d0 d14 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide)) (outside_low nt1 a4_13 d4)
    (unequal_degrees d1 d14 (by decide)) d2 (by grind) (by grind)
    a2_5.ne a2_5 n2_6 a2_7.ne
    a2_7 n2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d11 (by decide))
    (unequal_degrees d2 d13 (by decide)) (unequal_degrees d2 d14 (by decide)) d3 (by grind)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_9.ne a3_9
    n3_10 a3_11.ne a3_11 n3_12
    (unequal_degrees d3 d13 (by decide)) (unequal_degrees d3 d14 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d11 (by decide)) a4_13.ne
    a4_13 a4_14.ne a4_14 d5
    a5_6.ne a5_6 n5_7 (unequal_degrees d5 d8 (by decide))
    (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide)) (unequal_degrees d5 d13 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d13 (by decide))
    (unequal_degrees d6 d14 (by decide)) d7 a7_8.ne a7_8
    (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d13 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d11 (by decide)) (unequal_degrees d8 d13 (by decide)) (unequal_degrees d8 d14 (by decide))
    d9 a9_10.ne a9_10 n9_11
    (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d13 (by decide)) d10 (unequal_degrees d10 d11 (by decide))
    (unequal_degrees d10 d13 (by decide)) (unequal_degrees d10 d14 (by decide)) d11 a11_12.ne
    a11_12 (unequal_degrees d11 d13 (by decide)) d12 (unequal_degrees d12 d13 (by decide))
    (unequal_degrees d12 d14 (by decide)) d13 (unequal_degrees d13 d14 (by decide)) d14
    nt1

theorem barSpent8CCE {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m2 : C G x2)
    (m3 : C G x3)
    (m4 : D G x4 6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x5,x7,n5_7,⟨a2_5,d5,x6,n2_6,a5_6,d6⟩,⟨a2_7,d7,x8,n2_8,a7_8,d8⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x9,x11,n9_11,⟨a3_9,d9,x10,n3_10,a9_10,d10⟩,⟨a3_11,d11,x12,n3_12,a11_12,d12⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x13,x14,a4_13,d13,a4_14,d14⟩ := m4
  exact excludeSpent8CCE hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide))
    (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide)) (unequal_degrees d0 d14 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide)) (outside_low nt1 a4_13 d4)
    (unequal_degrees d1 d14 (by decide)) d2 (by grind) (by grind)
    a2_5.ne a2_5 n2_6 a2_7.ne
    a2_7 n2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d11 (by decide))
    (unequal_degrees d2 d13 (by decide)) (unequal_degrees d2 d14 (by decide)) d3 (by grind)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_9.ne a3_9
    n3_10 a3_11.ne a3_11 n3_12
    (unequal_degrees d3 d13 (by decide)) (unequal_degrees d3 d14 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d11 (by decide)) a4_13.ne
    a4_13 a4_14.ne a4_14 d5
    a5_6.ne a5_6 n5_7 (unequal_degrees d5 d8 (by decide))
    (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide)) (unequal_degrees d5 d13 (by decide)) (unequal_degrees d5 d14 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide))
    (unequal_degrees d6 d13 (by decide)) (unequal_degrees d6 d14 (by decide)) d7 a7_8.ne
    a7_8 (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d13 (by decide))
    (unequal_degrees d7 d14 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d11 (by decide))
    (unequal_degrees d8 d13 (by decide)) (unequal_degrees d8 d14 (by decide)) d9 a9_10.ne
    a9_10 n9_11 (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d13 (by decide))
    (unequal_degrees d9 d14 (by decide)) d10 (unequal_degrees d10 d11 (by decide)) (unequal_degrees d10 d13 (by decide))
    (unequal_degrees d10 d14 (by decide)) d11 a11_12.ne a11_12
    (unequal_degrees d11 d13 (by decide)) (unequal_degrees d11 d14 (by decide)) d12 (unequal_degrees d12 d13 (by decide))
    (unequal_degrees d12 d14 (by decide)) d13 (unequal_degrees d13 d14 (by decide)) d14
    nt1

theorem barSpent8CCF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m2 : C G x2)
    (m3 : C G x3)
    (m4 : D G x4 7) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x5,x7,n5_7,⟨a2_5,d5,x6,n2_6,a5_6,d6⟩,⟨a2_7,d7,x8,n2_8,a7_8,d8⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x9,x11,n9_11,⟨a3_9,d9,x10,n3_10,a9_10,d10⟩,⟨a3_11,d11,x12,n3_12,a11_12,d12⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x13,x14,a4_13,d13,a4_14,d14⟩ := m4
  exact excludeSpent8CCF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide))
    (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide)) (unequal_degrees d0 d14 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide)) (outside_low nt1 a4_13 d4)
    (unequal_degrees d1 d14 (by decide)) d2 (by grind) (by grind)
    a2_5.ne a2_5 n2_6 a2_7.ne
    a2_7 n2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d11 (by decide))
    (unequal_degrees d2 d13 (by decide)) (unequal_degrees d2 d14 (by decide)) d3 (by grind)
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_9.ne a3_9
    n3_10 a3_11.ne a3_11 n3_12
    (unequal_degrees d3 d13 (by decide)) (unequal_degrees d3 d14 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d11 (by decide)) a4_13.ne
    a4_13 a4_14.ne a4_14 d5
    a5_6.ne a5_6 n5_7 (unequal_degrees d5 d8 (by decide))
    (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide)) (unequal_degrees d5 d13 (by decide)) (unequal_degrees d5 d14 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide))
    (unequal_degrees d6 d13 (by decide)) (unequal_degrees d6 d14 (by decide)) d7 a7_8.ne
    a7_8 (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d13 (by decide))
    (unequal_degrees d7 d14 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d11 (by decide))
    (unequal_degrees d8 d13 (by decide)) (unequal_degrees d8 d14 (by decide)) d9 a9_10.ne
    a9_10 n9_11 (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d13 (by decide))
    (unequal_degrees d9 d14 (by decide)) d10 (unequal_degrees d10 d11 (by decide)) (unequal_degrees d10 d13 (by decide))
    (unequal_degrees d10 d14 (by decide)) d11 a11_12.ne a11_12
    (unequal_degrees d11 d13 (by decide)) (unequal_degrees d11 d14 (by decide)) d12 (unequal_degrees d12 d13 (by decide))
    (unequal_degrees d12 d14 (by decide)) d13 (unequal_degrees d13 d14 (by decide)) d14
    nt1

theorem barSpent8CLD {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m2 : C G x2)
    (m3 : L G x3)
    (m4 : D G x4 5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x5,x7,n5_7,⟨a2_5,d5,x6,n2_6,a5_6,d6⟩,⟨a2_7,d7,x8,n2_8,a7_8,d8⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x9,a3_9,d9⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x10,x11,a4_10,d10,a4_11,d11⟩ := m4
  exact excludeSpent8CLD hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide))
    d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide))
    (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (outside_low nt1 a3_9 d3) (outside_low nt1 a4_10 d4) (unequal_degrees d1 d11 (by decide)) d2
    (by grind) (by grind) a2_5.ne a2_5
    n2_6 a2_7.ne a2_7 n2_8
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    (by grind) (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_9.ne
    a3_9 (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d9 (by decide)) a4_10.ne
    a4_10 a4_11.ne a4_11 d5
    a5_6.ne a5_6 n5_7 (unequal_degrees d5 d8 (by decide))
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7
    a7_8.ne a7_8 (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide))
    d9 (unequal_degrees d9 d11 (by decide)) d10 (unequal_degrees d10 d11 (by decide))
    d11 nt1

theorem barSpent8CLE {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m2 : C G x2)
    (m3 : L G x3)
    (m4 : D G x4 6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x5,x7,n5_7,⟨a2_5,d5,x6,n2_6,a5_6,d6⟩,⟨a2_7,d7,x8,n2_8,a7_8,d8⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x9,a3_9,d9⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x10,x11,a4_10,d10,a4_11,d11⟩ := m4
  exact excludeSpent8CLE hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide))
    d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide))
    (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (outside_low nt1 a3_9 d3) (outside_low nt1 a4_10 d4) (unequal_degrees d1 d11 (by decide)) d2
    (by grind) (by grind) a2_5.ne a2_5
    n2_6 a2_7.ne a2_7 n2_8
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    (by grind) (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_9.ne
    a3_9 (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d9 (by decide)) a4_10.ne
    a4_10 a4_11.ne a4_11 d5
    a5_6.ne a5_6 n5_7 (unequal_degrees d5 d8 (by decide))
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d11 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide))
    d7 a7_8.ne a7_8 (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide)) d9 (unequal_degrees d9 d11 (by decide))
    d10 (unequal_degrees d10 d11 (by decide)) d11 nt1

theorem barSpent8CLF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m2 : C G x2)
    (m3 : L G x3)
    (m4 : D G x4 7) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x5,x7,n5_7,⟨a2_5,d5,x6,n2_6,a5_6,d6⟩,⟨a2_7,d7,x8,n2_8,a7_8,d8⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x9,a3_9,d9⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x10,x11,a4_10,d10,a4_11,d11⟩ := m4
  exact excludeSpent8CLF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide))
    d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide))
    (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (outside_low nt1 a3_9 d3) (outside_low nt1 a4_10 d4) (unequal_degrees d1 d11 (by decide)) d2
    (by grind) (by grind) a2_5.ne a2_5
    n2_6 a2_7.ne a2_7 n2_8
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    (by grind) (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_9.ne
    a3_9 (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d9 (by decide)) a4_10.ne
    a4_10 a4_11.ne a4_11 d5
    a5_6.ne a5_6 n5_7 (unequal_degrees d5 d8 (by decide))
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d11 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide))
    d7 a7_8.ne a7_8 (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide)) d9 (unequal_degrees d9 d11 (by decide))
    d10 (unequal_degrees d10 d11 (by decide)) d11 nt1

theorem barSpent8LLD {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m2 : L G x2)
    (m3 : L G x3)
    (m4 : D G x4 5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x5,a2_5,d5⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x6,a3_6,d6⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x7,x8,a4_7,d7,a4_8,d8⟩ := m4
  exact excludeSpent8LLD hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (outside_low nt1 a2_5 d2) (outside_low nt1 a3_6 d3) (outside_low nt1 a4_7 d4)
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (by grind)
    a2_5.ne a2_5 (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) d3 (by grind) (unequal_degrees d3 d5 (by decide))
    a3_6.ne a3_6 (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) a4_7.ne
    a4_7 a4_8.ne a4_8 d5
    (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d8 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) d8 nt1

theorem barSpent8LLE {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m2 : L G x2)
    (m3 : L G x3)
    (m4 : D G x4 6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x5,a2_5,d5⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x6,a3_6,d6⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x7,x8,a4_7,d7,a4_8,d8⟩ := m4
  exact excludeSpent8LLE hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (outside_low nt1 a2_5 d2) (outside_low nt1 a3_6 d3) (outside_low nt1 a4_7 d4)
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (by grind)
    a2_5.ne a2_5 (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) d3 (by grind) (unequal_degrees d3 d5 (by decide))
    a3_6.ne a3_6 (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) a4_7.ne
    a4_7 a4_8.ne a4_8 d5
    (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d8 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) d8 nt1

theorem barSpent8LLF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (nd : [x2,x3,x4].Nodup)
    (m2 : L G x2)
    (m3 : L G x3)
    (m4 : D G x4 7) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x5,a2_5,d5⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x6,a3_6,d6⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x7,x8,a4_7,d7,a4_8,d8⟩ := m4
  exact excludeSpent8LLF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (outside_low nt1 a2_5 d2) (outside_low nt1 a3_6 d3) (outside_low nt1 a4_7 d4)
    (unequal_degrees d1 d8 (by decide)) d2 (by grind) (by grind)
    a2_5.ne a2_5 (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) d3 (by grind) (unequal_degrees d3 d5 (by decide))
    a3_6.ne a3_6 (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) a4_7.ne
    a4_7 a4_8.ne a4_8 d5
    (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d8 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) d8 nt1

theorem barSpent8AACD {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m4 : C G x4)
    (m5 : D G x5 5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x6,x8,n6_8,⟨a4_6,d6,x7,n4_7,a6_7,d7⟩,⟨a4_8,d8,x9,n4_9,a8_9,d9⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x10,x11,a5_10,d10,a5_11,d11⟩ := m5
  exact excludeSpent8AACD hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (outside_low nt1 a5_10 d5) (unequal_degrees d1 d11 (by decide))
    d2 (by grind) (by grind) (by grind)
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide))
    d3 (by grind) (by grind) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) d4
    (by grind) a4_6.ne a4_6 n4_7
    a4_8.ne a4_8 n4_9 (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) d5 (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide))
    a5_10.ne a5_10 a5_11.ne a5_11
    d6 a6_7.ne a6_7 n6_8
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) d8 a8_9.ne
    a8_9 (unequal_degrees d8 d10 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d11 (by decide)) d10 (unequal_degrees d10 d11 (by decide)) d11
    nt1

theorem barSpent8AACE {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m4 : C G x4)
    (m5 : D G x5 6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x6,x8,n6_8,⟨a4_6,d6,x7,n4_7,a6_7,d7⟩,⟨a4_8,d8,x9,n4_9,a8_9,d9⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x10,x11,a5_10,d10,a5_11,d11⟩ := m5
  exact excludeSpent8AACE hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (outside_low nt1 a5_10 d5) (unequal_degrees d1 d11 (by decide))
    d2 (by grind) (by grind) (by grind)
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide))
    d3 (by grind) (by grind) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) d4
    (by grind) a4_6.ne a4_6 n4_7
    a4_8.ne a4_8 n4_9 (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) d5 (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide))
    a5_10.ne a5_10 a5_11.ne a5_11
    d6 a6_7.ne a6_7 n6_8
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) d8
    a8_9.ne a8_9 (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) d11 nt1

theorem barSpent8AACF {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m4 : C G x4)
    (m5 : D G x5 7) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x6,x8,n6_8,⟨a4_6,d6,x7,n4_7,a6_7,d7⟩,⟨a4_8,d8,x9,n4_9,a8_9,d9⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x10,x11,a5_10,d10,a5_11,d11⟩ := m5
  exact excludeSpent8AACF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (outside_low nt1 a5_10 d5) (unequal_degrees d1 d11 (by decide))
    d2 (by grind) (by grind) (by grind)
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide))
    d3 (by grind) (by grind) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) d4
    (by grind) a4_6.ne a4_6 n4_7
    a4_8.ne a4_8 n4_9 (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) d5 (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide))
    a5_10.ne a5_10 a5_11.ne a5_11
    d6 a6_7.ne a6_7 n6_8
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) d8
    a8_9.ne a8_9 (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) d11 nt1

theorem barSpent8AALD {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m4 : L G x4)
    (m5 : D G x5 5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x6,a4_6,d6⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x7,x8,a5_7,d7,a5_8,d8⟩ := m5
  exact excludeSpent8AALD hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1 (unequal_degrees d1 d2 (by decide))
    (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (outside_low nt1 a4_6 d4)
    (outside_low nt1 a5_7 d5) (unequal_degrees d1 d8 (by decide)) d2 (by grind)
    (by grind) (by grind) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) d3 (by grind) (by grind)
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) d4
    (by grind) a4_6.ne a4_6 (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) d5 (unequal_degrees d5 d6 (by decide)) a5_7.ne
    a5_7 a5_8.ne a5_8 d6
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    nt1

theorem barSpent8AALE {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m4 : L G x4)
    (m5 : D G x5 6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x6,a4_6,d6⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x7,x8,a5_7,d7,a5_8,d8⟩ := m5
  exact excludeSpent8AALE hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1 (unequal_degrees d1 d2 (by decide))
    (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (outside_low nt1 a4_6 d4)
    (outside_low nt1 a5_7 d5) (unequal_degrees d1 d8 (by decide)) d2 (by grind)
    (by grind) (by grind) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) d3 (by grind) (by grind)
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) d4
    (by grind) a4_6.ne a4_6 (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) d5 (unequal_degrees d5 d6 (by decide)) a5_7.ne
    a5_7 a5_8.ne a5_8 d6
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    nt1

theorem barSpent8AALF {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m4 : L G x4)
    (m5 : D G x5 7) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x6,a4_6,d6⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x7,x8,a5_7,d7,a5_8,d8⟩ := m5
  exact excludeSpent8AALF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1 (unequal_degrees d1 d2 (by decide))
    (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (outside_low nt1 a4_6 d4)
    (outside_low nt1 a5_7 d5) (unequal_degrees d1 d8 (by decide)) d2 (by grind)
    (by grind) (by grind) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) d3 (by grind) (by grind)
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) d4
    (by grind) a4_6.ne a4_6 (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) d5 (unequal_degrees d5 d6 (by decide)) a5_7.ne
    a5_7 a5_8.ne a5_8 d6
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) d8
    nt1

theorem barSpent8ABBD {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m3 : B G x3)
    (m4 : B G x4)
    (m5 : D G x5 5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x6,⟨a3_6,d6,x7,n3_7,a6_7,d7⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x8,⟨a4_8,d8,x9,n4_9,a8_9,d9⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x10,x11,a5_10,d10,a5_11,d11⟩ := m5
  exact excludeSpent8ABBD hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (outside_low nt1 a5_10 d5) (unequal_degrees d1 d11 (by decide))
    d2 (by grind) (by grind) (by grind)
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide))
    d3 (by grind) (by grind) a3_6.ne
    a3_6 n3_7 (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d11 (by decide)) d4 (by grind) (unequal_degrees d4 d6 (by decide))
    a4_8.ne a4_8 n4_9 (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) d5 (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide))
    a5_10.ne a5_10 a5_11.ne a5_11
    d6 a6_7.ne a6_7 (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d10 (by decide))
    (unequal_degrees d7 d11 (by decide)) d8 a8_9.ne a8_9
    (unequal_degrees d8 d10 (by decide)) d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    d10 (unequal_degrees d10 d11 (by decide)) d11 nt1

theorem barSpent8ABBE {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m3 : B G x3)
    (m4 : B G x4)
    (m5 : D G x5 6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x6,⟨a3_6,d6,x7,n3_7,a6_7,d7⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x8,⟨a4_8,d8,x9,n4_9,a8_9,d9⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x10,x11,a5_10,d10,a5_11,d11⟩ := m5
  exact excludeSpent8ABBE hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (outside_low nt1 a5_10 d5) (unequal_degrees d1 d11 (by decide))
    d2 (by grind) (by grind) (by grind)
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide))
    d3 (by grind) (by grind) a3_6.ne
    a3_6 n3_7 (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d11 (by decide)) d4 (by grind) (unequal_degrees d4 d6 (by decide))
    a4_8.ne a4_8 n4_9 (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) d5 (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide))
    a5_10.ne a5_10 a5_11.ne a5_11
    d6 a6_7.ne a6_7 (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) d8 a8_9.ne
    a8_9 (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide)) d9
    (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) d10 (unequal_degrees d10 d11 (by decide))
    d11 nt1

theorem barSpent8ABBF {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m3 : B G x3)
    (m4 : B G x4)
    (m5 : D G x5 7) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x6,⟨a3_6,d6,x7,n3_7,a6_7,d7⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x8,⟨a4_8,d8,x9,n4_9,a8_9,d9⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x10,x11,a5_10,d10,a5_11,d11⟩ := m5
  exact excludeSpent8ABBF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (outside_low nt1 a5_10 d5) (unequal_degrees d1 d11 (by decide))
    d2 (by grind) (by grind) (by grind)
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide))
    d3 (by grind) (by grind) a3_6.ne
    a3_6 n3_7 (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d11 (by decide)) d4 (by grind) (unequal_degrees d4 d6 (by decide))
    a4_8.ne a4_8 n4_9 (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) d5 (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide))
    a5_10.ne a5_10 a5_11.ne a5_11
    d6 a6_7.ne a6_7 (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) d8 a8_9.ne
    a8_9 (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide)) d9
    (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) d10 (unequal_degrees d10 d11 (by decide))
    d11 nt1

theorem barSpent8ACCC {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m3 : C G x3)
    (m4 : C G x4)
    (m5 : C G x5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x6,x8,n6_8,⟨a3_6,d6,x7,n3_7,a6_7,d7⟩,⟨a3_8,d8,x9,n3_9,a8_9,d9⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x10,x12,n10_12,⟨a4_10,d10,x11,n4_11,a10_11,d11⟩,⟨a4_12,d12,x13,n4_13,a12_13,d13⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x14,x16,n14_16,⟨a5_14,d14,x15,n5_15,a14_15,d15⟩,⟨a5_16,d16,x17,n5_17,a16_17,d17⟩⟩ := m5
  exact excludeSpent8ACCC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide)) (unequal_degrees d0 d14 (by decide))
    (unequal_degrees d0 d15 (by decide)) (unequal_degrees d0 d16 (by decide)) (unequal_degrees d0 d17 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide))
    (unequal_degrees d1 d14 (by decide)) (unequal_degrees d1 d15 (by decide)) (unequal_degrees d1 d16 (by decide)) (unequal_degrees d1 d17 (by decide))
    d2 (by grind) (by grind) (by grind)
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d12 (by decide))
    (unequal_degrees d2 d14 (by decide)) (unequal_degrees d2 d16 (by decide)) d3 (by grind)
    (by grind) a3_6.ne a3_6 n3_7
    a3_8.ne a3_8 n3_9 (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d14 (by decide)) (unequal_degrees d3 d16 (by decide)) d4
    (by grind) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d8 (by decide)) a4_10.ne
    a4_10 n4_11 a4_12.ne a4_12
    n4_13 (unequal_degrees d4 d14 (by decide)) (unequal_degrees d4 d16 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide))
    a5_14.ne a5_14 n5_15 a5_16.ne
    a5_16 n5_17 d6 a6_7.ne
    a6_7 n6_8 (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide))
    (unequal_degrees d6 d13 (by decide)) (unequal_degrees d6 d15 (by decide)) (unequal_degrees d6 d17 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d14 (by decide))
    (unequal_degrees d7 d16 (by decide)) d8 a8_9.ne a8_9
    (unequal_degrees d8 d11 (by decide)) (unequal_degrees d8 d13 (by decide)) (unequal_degrees d8 d15 (by decide)) (unequal_degrees d8 d17 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d14 (by decide))
    (unequal_degrees d9 d16 (by decide)) d10 a10_11.ne a10_11
    n10_12 (unequal_degrees d10 d13 (by decide)) (unequal_degrees d10 d15 (by decide)) (unequal_degrees d10 d17 (by decide))
    d11 (unequal_degrees d11 d12 (by decide)) (unequal_degrees d11 d14 (by decide)) (unequal_degrees d11 d16 (by decide))
    d12 a12_13.ne a12_13 (unequal_degrees d12 d15 (by decide))
    (unequal_degrees d12 d17 (by decide)) d13 (unequal_degrees d13 d14 (by decide)) (unequal_degrees d13 d16 (by decide))
    d14 a14_15.ne a14_15 n14_16
    (unequal_degrees d14 d17 (by decide)) d15 (unequal_degrees d15 d16 (by decide)) d16
    a16_17.ne a16_17 d17 nt1

theorem barSpent8ACCL {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m3 : C G x3)
    (m4 : C G x4)
    (m5 : L G x5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x6,x8,n6_8,⟨a3_6,d6,x7,n3_7,a6_7,d7⟩,⟨a3_8,d8,x9,n3_9,a8_9,d9⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x10,x12,n10_12,⟨a4_10,d10,x11,n4_11,a10_11,d11⟩,⟨a4_12,d12,x13,n4_13,a12_13,d13⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x14,a5_14,d14⟩ := m5
  exact excludeSpent8ACCL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide)) (unequal_degrees d0 d14 (by decide))
    d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide))
    (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide))
    (unequal_degrees d1 d13 (by decide)) (outside_low nt1 a5_14 d5) d2 (by grind)
    (by grind) (by grind) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d14 (by decide)) d3
    (by grind) (by grind) a3_6.ne a3_6
    n3_7 a3_8.ne a3_8 n3_9
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d14 (by decide)) d4
    (by grind) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d8 (by decide)) a4_10.ne
    a4_10 n4_11 a4_12.ne a4_12
    n4_13 (unequal_degrees d4 d14 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide)) a5_14.ne
    a5_14 d6 a6_7.ne a6_7
    n6_8 (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d13 (by decide))
    (unequal_degrees d6 d14 (by decide)) d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d10 (by decide))
    (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d14 (by decide)) d8 a8_9.ne
    a8_9 (unequal_degrees d8 d11 (by decide)) (unequal_degrees d8 d13 (by decide)) (unequal_degrees d8 d14 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d14 (by decide))
    d10 a10_11.ne a10_11 n10_12
    (unequal_degrees d10 d13 (by decide)) (unequal_degrees d10 d14 (by decide)) d11 (unequal_degrees d11 d12 (by decide))
    (unequal_degrees d11 d14 (by decide)) d12 a12_13.ne a12_13
    (unequal_degrees d12 d14 (by decide)) d13 (unequal_degrees d13 d14 (by decide)) d14
    nt1

theorem barSpent8ACLL {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m3 : C G x3)
    (m4 : L G x4)
    (m5 : L G x5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x6,x8,n6_8,⟨a3_6,d6,x7,n3_7,a6_7,d7⟩,⟨a3_8,d8,x9,n3_9,a8_9,d9⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x10,a4_10,d10⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x11,a5_11,d11⟩ := m5
  exact excludeSpent8ACLL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (outside_low nt1 a4_10 d4) (outside_low nt1 a5_11 d5)
    d2 (by grind) (by grind) (by grind)
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide))
    d3 (by grind) (by grind) a3_6.ne
    a3_6 n3_7 a3_8.ne a3_8
    n3_9 (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) d4
    (by grind) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d8 (by decide)) a4_10.ne
    a4_10 (unequal_degrees d4 d11 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d10 (by decide)) a5_11.ne a5_11
    d6 a6_7.ne a6_7 n6_8
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) d8
    a8_9.ne a8_9 (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) d10
    d11 nt1

theorem barSpent8ALLL {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m3 : L G x3)
    (m4 : L G x4)
    (m5 : L G x5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x6,a3_6,d6⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x7,a4_7,d7⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x8,a5_8,d8⟩ := m5
  exact excludeSpent8ALLL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1 (unequal_degrees d1 d2 (by decide))
    (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (outside_low nt1 a3_6 d3)
    (outside_low nt1 a4_7 d4) (outside_low nt1 a5_8 d5) d2 (by grind)
    (by grind) (by grind) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) d3 (by grind) (by grind)
    a3_6.ne a3_6 (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (by grind) (unequal_degrees d4 d6 (by decide)) a4_7.ne
    a4_7 (unequal_degrees d4 d8 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    (unequal_degrees d5 d7 (by decide)) a5_8.ne a5_8 d6
    d7 d8 nt1

theorem barSpent8BBCC {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m2 : B G x2)
    (m3 : B G x3)
    (m4 : C G x4)
    (m5 : C G x5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x6,⟨a2_6,d6,x7,n2_7,a6_7,d7⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x8,⟨a3_8,d8,x9,n3_9,a8_9,d9⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x10,x12,n10_12,⟨a4_10,d10,x11,n4_11,a10_11,d11⟩,⟨a4_12,d12,x13,n4_13,a12_13,d13⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x14,x16,n14_16,⟨a5_14,d14,x15,n5_15,a14_15,d15⟩,⟨a5_16,d16,x17,n5_17,a16_17,d17⟩⟩ := m5
  exact excludeSpent8BBCC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide)) (unequal_degrees d0 d14 (by decide))
    (unequal_degrees d0 d15 (by decide)) (unequal_degrees d0 d16 (by decide)) (unequal_degrees d0 d17 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide))
    (unequal_degrees d1 d14 (by decide)) (unequal_degrees d1 d15 (by decide)) (unequal_degrees d1 d16 (by decide)) (unequal_degrees d1 d17 (by decide))
    d2 (by grind) (by grind) (by grind)
    a2_6.ne a2_6 n2_7 (unequal_degrees d2 d8 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d14 (by decide)) (unequal_degrees d2 d16 (by decide))
    d3 (by grind) (by grind) (unequal_degrees d3 d6 (by decide))
    a3_8.ne a3_8 n3_9 (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d14 (by decide)) (unequal_degrees d3 d16 (by decide)) d4
    (by grind) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d8 (by decide)) a4_10.ne
    a4_10 n4_11 a4_12.ne a4_12
    n4_13 (unequal_degrees d4 d14 (by decide)) (unequal_degrees d4 d16 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide))
    a5_14.ne a5_14 n5_15 a5_16.ne
    a5_16 n5_17 d6 a6_7.ne
    a6_7 (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d13 (by decide))
    (unequal_degrees d6 d15 (by decide)) (unequal_degrees d6 d17 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d14 (by decide)) (unequal_degrees d7 d16 (by decide))
    d8 a8_9.ne a8_9 (unequal_degrees d8 d11 (by decide))
    (unequal_degrees d8 d13 (by decide)) (unequal_degrees d8 d15 (by decide)) (unequal_degrees d8 d17 (by decide)) d9
    (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d14 (by decide)) (unequal_degrees d9 d16 (by decide))
    d10 a10_11.ne a10_11 n10_12
    (unequal_degrees d10 d13 (by decide)) (unequal_degrees d10 d15 (by decide)) (unequal_degrees d10 d17 (by decide)) d11
    (unequal_degrees d11 d12 (by decide)) (unequal_degrees d11 d14 (by decide)) (unequal_degrees d11 d16 (by decide)) d12
    a12_13.ne a12_13 (unequal_degrees d12 d15 (by decide)) (unequal_degrees d12 d17 (by decide))
    d13 (unequal_degrees d13 d14 (by decide)) (unequal_degrees d13 d16 (by decide)) d14
    a14_15.ne a14_15 n14_16 (unequal_degrees d14 d17 (by decide))
    d15 (unequal_degrees d15 d16 (by decide)) d16 a16_17.ne
    a16_17 d17 nt1

theorem barSpent8BBCL {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m2 : B G x2)
    (m3 : B G x3)
    (m4 : C G x4)
    (m5 : L G x5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x6,⟨a2_6,d6,x7,n2_7,a6_7,d7⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x8,⟨a3_8,d8,x9,n3_9,a8_9,d9⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x10,x12,n10_12,⟨a4_10,d10,x11,n4_11,a10_11,d11⟩,⟨a4_12,d12,x13,n4_13,a12_13,d13⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x14,a5_14,d14⟩ := m5
  exact excludeSpent8BBCL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide)) (unequal_degrees d0 d14 (by decide))
    d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide))
    (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide))
    (unequal_degrees d1 d13 (by decide)) (outside_low nt1 a5_14 d5) d2 (by grind)
    (by grind) (by grind) a2_6.ne a2_6
    n2_7 (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d12 (by decide))
    (unequal_degrees d2 d14 (by decide)) d3 (by grind) (by grind)
    (unequal_degrees d3 d6 (by decide)) a3_8.ne a3_8 n3_9
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d14 (by decide)) d4
    (by grind) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d8 (by decide)) a4_10.ne
    a4_10 n4_11 a4_12.ne a4_12
    n4_13 (unequal_degrees d4 d14 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide)) a5_14.ne
    a5_14 d6 a6_7.ne a6_7
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d13 (by decide)) (unequal_degrees d6 d14 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide))
    (unequal_degrees d7 d14 (by decide)) d8 a8_9.ne a8_9
    (unequal_degrees d8 d11 (by decide)) (unequal_degrees d8 d13 (by decide)) (unequal_degrees d8 d14 (by decide)) d9
    (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d14 (by decide)) d10
    a10_11.ne a10_11 n10_12 (unequal_degrees d10 d13 (by decide))
    (unequal_degrees d10 d14 (by decide)) d11 (unequal_degrees d11 d12 (by decide)) (unequal_degrees d11 d14 (by decide))
    d12 a12_13.ne a12_13 (unequal_degrees d12 d14 (by decide))
    d13 (unequal_degrees d13 d14 (by decide)) d14 nt1

theorem barSpent8BBLL {x0 x1 x2 x3 x4 x5 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (nd : [x2,x3,x4,x5].Nodup)
    (m2 : B G x2)
    (m3 : B G x3)
    (m4 : L G x4)
    (m5 : L G x5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨x6,⟨a2_6,d6,x7,n2_7,a6_7,d7⟩⟩ := m2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x8,⟨a3_8,d8,x9,n3_9,a8_9,d9⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x10,a4_10,d10⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x11,a5_11,d11⟩ := m5
  exact excludeSpent8BBLL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 (unequal_degrees d0 d6 (by decide))
    (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (outside_low nt1 a4_10 d4) (outside_low nt1 a5_11 d5)
    d2 (by grind) (by grind) (by grind)
    a2_6.ne a2_6 n2_7 (unequal_degrees d2 d8 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3 (by grind)
    (by grind) (unequal_degrees d3 d6 (by decide)) a3_8.ne a3_8
    n3_9 (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) d4
    (by grind) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d8 (by decide)) a4_10.ne
    a4_10 (unequal_degrees d4 d11 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d10 (by decide)) a5_11.ne a5_11
    d6 a6_7.ne a6_7 (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) d8 a8_9.ne
    a8_9 (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide)) d9
    (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) d10 d11
    nt1

theorem barSpent8AAAAD {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (hx6 : x6 ∈ ts G x0)
    (nd : [x2,x3,x4,x5,x6].Nodup)
    (m6 : D G x6 5) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨a0_6,d6⟩ := mem_filter.mp hx6
  rw [mem_neighborFinset] at a0_6
  obtain ⟨x7,x8,a6_7,d7,a6_8,d8⟩ := m6
  exact excludeSpent8AAAAD hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (outside_low nt1 a6_7 d6) (unequal_degrees d1 d8 (by decide)) d2
    (by grind) (by grind) (by grind) (by grind)
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3 (by grind)
    (by grind) (by grind) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (by grind) (by grind) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) d5 (by grind) (unequal_degrees d5 d7 (by decide))
    (unequal_degrees d5 d8 (by decide)) d6 a6_7.ne a6_7
    a6_8.ne a6_8 d7 (unequal_degrees d7 d8 (by decide))
    d8 nt1

theorem barSpent8AAAAE {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (hx6 : x6 ∈ ts G x0)
    (nd : [x2,x3,x4,x5,x6].Nodup)
    (m6 : D G x6 6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨a0_6,d6⟩ := mem_filter.mp hx6
  rw [mem_neighborFinset] at a0_6
  obtain ⟨x7,x8,a6_7,d7,a6_8,d8⟩ := m6
  exact excludeSpent8AAAAE hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (outside_low nt1 a6_7 d6) (unequal_degrees d1 d8 (by decide)) d2
    (by grind) (by grind) (by grind) (by grind)
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3 (by grind)
    (by grind) (by grind) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (by grind) (by grind) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) d5 (by grind) (unequal_degrees d5 d7 (by decide))
    (unequal_degrees d5 d8 (by decide)) d6 a6_7.ne a6_7
    a6_8.ne a6_8 d7 (unequal_degrees d7 d8 (by decide))
    d8 nt1

theorem barSpent8AAAAF {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (hx6 : x6 ∈ ts G x0)
    (nd : [x2,x3,x4,x5,x6].Nodup)
    (m6 : D G x6 7) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨a0_6,d6⟩ := mem_filter.mp hx6
  rw [mem_neighborFinset] at a0_6
  obtain ⟨x7,x8,a6_7,d7,a6_8,d8⟩ := m6
  exact excludeSpent8AAAAF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (outside_low nt1 a6_7 d6) (unequal_degrees d1 d8 (by decide)) d2
    (by grind) (by grind) (by grind) (by grind)
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3 (by grind)
    (by grind) (by grind) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (by grind) (by grind) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) d5 (by grind) (unequal_degrees d5 d7 (by decide))
    (unequal_degrees d5 d8 (by decide)) d6 a6_7.ne a6_7
    a6_8.ne a6_8 d7 (unequal_degrees d7 d8 (by decide))
    d8 nt1

theorem barSpent8AAACC {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (hx6 : x6 ∈ ts G x0)
    (nd : [x2,x3,x4,x5,x6].Nodup)
    (m5 : C G x5)
    (m6 : C G x6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x7,x9,n7_9,⟨a5_7,d7,x8,n5_8,a7_8,d8⟩,⟨a5_9,d9,x10,n5_10,a9_10,d10⟩⟩ := m5
  obtain ⟨a0_6,d6⟩ := mem_filter.mp hx6
  rw [mem_neighborFinset] at a0_6
  obtain ⟨x11,x13,n11_13,⟨a6_11,d11,x12,n6_12,a11_12,d12⟩,⟨a6_13,d13,x14,n6_14,a13_14,d14⟩⟩ := m6
  exact excludeSpent8AAACC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide))
    (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide))
    (unequal_degrees d0 d14 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide)) (unequal_degrees d1 d14 (by decide)) d2
    (by grind) (by grind) (by grind) (by grind)
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d13 (by decide))
    d3 (by grind) (by grind) (by grind)
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d11 (by decide)) (unequal_degrees d3 d13 (by decide))
    d4 (by grind) (by grind) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d13 (by decide)) d5
    (by grind) a5_7.ne a5_7 n5_8
    a5_9.ne a5_9 n5_10 (unequal_degrees d5 d11 (by decide))
    (unequal_degrees d5 d13 (by decide)) d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide))
    a6_11.ne a6_11 n6_12 a6_13.ne
    a6_13 n6_14 d7 a7_8.ne
    a7_8 n7_9 (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide))
    (unequal_degrees d7 d14 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d11 (by decide))
    (unequal_degrees d8 d13 (by decide)) d9 a9_10.ne a9_10
    (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d14 (by decide)) d10 (unequal_degrees d10 d11 (by decide))
    (unequal_degrees d10 d13 (by decide)) d11 a11_12.ne a11_12
    n11_13 (unequal_degrees d11 d14 (by decide)) d12 (unequal_degrees d12 d13 (by decide))
    d13 a13_14.ne a13_14 d14
    nt1

theorem barSpent8AAACL {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (hx6 : x6 ∈ ts G x0)
    (nd : [x2,x3,x4,x5,x6].Nodup)
    (m5 : C G x5)
    (m6 : L G x6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x7,x9,n7_9,⟨a5_7,d7,x8,n5_8,a7_8,d8⟩,⟨a5_9,d9,x10,n5_10,a9_10,d10⟩⟩ := m5
  obtain ⟨a0_6,d6⟩ := mem_filter.mp hx6
  rw [mem_neighborFinset] at a0_6
  obtain ⟨x11,a6_11,d11⟩ := m6
  exact excludeSpent8AAACL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide))
    (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide)) d1 (unequal_degrees d1 d2 (by decide))
    (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (outside_low nt1 a6_11 d6) d2 (by grind) (by grind)
    (by grind) (by grind) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d11 (by decide)) d3 (by grind) (by grind)
    (by grind) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d11 (by decide))
    d4 (by grind) (by grind) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d11 (by decide)) d5 (by grind)
    a5_7.ne a5_7 n5_8 a5_9.ne
    a5_9 n5_10 (unequal_degrees d5 d11 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide)) a6_11.ne a6_11
    d7 a7_8.ne a7_8 n7_9
    (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    (unequal_degrees d8 d11 (by decide)) d9 a9_10.ne a9_10
    (unequal_degrees d9 d11 (by decide)) d10 (unequal_degrees d10 d11 (by decide)) d11
    nt1

theorem barSpent8AAALL {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (hx6 : x6 ∈ ts G x0)
    (nd : [x2,x3,x4,x5,x6].Nodup)
    (m5 : L G x5)
    (m6 : L G x6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x7,a5_7,d7⟩ := m5
  obtain ⟨a0_6,d6⟩ := mem_filter.mp hx6
  rw [mem_neighborFinset] at a0_6
  obtain ⟨x8,a6_8,d8⟩ := m6
  exact excludeSpent8AAALL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) d1
    (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (outside_low nt1 a5_7 d5) (outside_low nt1 a6_8 d6) d2
    (by grind) (by grind) (by grind) (by grind)
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3 (by grind)
    (by grind) (by grind) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    d4 (by grind) (by grind) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) d5 (by grind) a5_7.ne
    a5_7 (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    a6_8.ne a6_8 d7 d8
    nt1

theorem barSpent8AABBC {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (hx6 : x6 ∈ ts G x0)
    (nd : [x2,x3,x4,x5,x6].Nodup)
    (m4 : B G x4)
    (m5 : B G x5)
    (m6 : C G x6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x7,⟨a4_7,d7,x8,n4_8,a7_8,d8⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x9,⟨a5_9,d9,x10,n5_10,a9_10,d10⟩⟩ := m5
  obtain ⟨a0_6,d6⟩ := mem_filter.mp hx6
  rw [mem_neighborFinset] at a0_6
  obtain ⟨x11,x13,n11_13,⟨a6_11,d11,x12,n6_12,a11_12,d12⟩,⟨a6_13,d13,x14,n6_14,a13_14,d14⟩⟩ := m6
  exact excludeSpent8AABBC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide))
    (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide))
    (unequal_degrees d0 d14 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide)) (unequal_degrees d1 d14 (by decide)) d2
    (by grind) (by grind) (by grind) (by grind)
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d13 (by decide))
    d3 (by grind) (by grind) (by grind)
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d11 (by decide)) (unequal_degrees d3 d13 (by decide))
    d4 (by grind) (by grind) a4_7.ne
    a4_7 n4_8 (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d11 (by decide))
    (unequal_degrees d4 d13 (by decide)) d5 (by grind) (unequal_degrees d5 d7 (by decide))
    a5_9.ne a5_9 n5_10 (unequal_degrees d5 d11 (by decide))
    (unequal_degrees d5 d13 (by decide)) d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide))
    a6_11.ne a6_11 n6_12 a6_13.ne
    a6_13 n6_14 d7 a7_8.ne
    a7_8 (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d14 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d11 (by decide)) (unequal_degrees d8 d13 (by decide))
    d9 a9_10.ne a9_10 (unequal_degrees d9 d12 (by decide))
    (unequal_degrees d9 d14 (by decide)) d10 (unequal_degrees d10 d11 (by decide)) (unequal_degrees d10 d13 (by decide))
    d11 a11_12.ne a11_12 n11_13
    (unequal_degrees d11 d14 (by decide)) d12 (unequal_degrees d12 d13 (by decide)) d13
    a13_14.ne a13_14 d14 nt1

theorem barSpent8AABBL {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (hx6 : x6 ∈ ts G x0)
    (nd : [x2,x3,x4,x5,x6].Nodup)
    (m4 : B G x4)
    (m5 : B G x5)
    (m6 : L G x6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x7,⟨a4_7,d7,x8,n4_8,a7_8,d8⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x9,⟨a5_9,d9,x10,n5_10,a9_10,d10⟩⟩ := m5
  obtain ⟨a0_6,d6⟩ := mem_filter.mp hx6
  rw [mem_neighborFinset] at a0_6
  obtain ⟨x11,a6_11,d11⟩ := m6
  exact excludeSpent8AABBL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide))
    (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide)) d1 (unequal_degrees d1 d2 (by decide))
    (unequal_degrees d1 d3 (by decide)) (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (outside_low nt1 a6_11 d6) d2 (by grind) (by grind)
    (by grind) (by grind) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d11 (by decide)) d3 (by grind) (by grind)
    (by grind) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d11 (by decide))
    d4 (by grind) (by grind) a4_7.ne
    a4_7 n4_8 (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d11 (by decide))
    d5 (by grind) (unequal_degrees d5 d7 (by decide)) a5_9.ne
    a5_9 n5_10 (unequal_degrees d5 d11 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide)) a6_11.ne a6_11
    d7 a7_8.ne a7_8 (unequal_degrees d7 d10 (by decide))
    (unequal_degrees d7 d11 (by decide)) d8 (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d11 (by decide))
    d9 a9_10.ne a9_10 (unequal_degrees d9 d11 (by decide))
    d10 (unequal_degrees d10 d11 (by decide)) d11 nt1

theorem barSpent8ABBBB {x0 x1 x2 x3 x4 x5 x6 : Fin n}
    (d0 : G.degree x0 = 8) (o : ordinary G x1) (a0_1 : G.Adj x0 x1)
    (hx2 : x2 ∈ ts G x0)
    (hx3 : x3 ∈ ts G x0)
    (hx4 : x4 ∈ ts G x0)
    (hx5 : x5 ∈ ts G x0)
    (hx6 : x6 ∈ ts G x0)
    (nd : [x2,x3,x4,x5,x6].Nodup)
    (m3 : B G x3)
    (m4 : B G x4)
    (m5 : B G x5)
    (m6 : B G x6) : False := by
  have d1 := o.1
  have nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3 := by
    intro t e dt
    have := in_ts e dt
    simp [o.2.2.1] at this
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  obtain ⟨a0_2,d2⟩ := mem_filter.mp hx2
  rw [mem_neighborFinset] at a0_2
  obtain ⟨a0_3,d3⟩ := mem_filter.mp hx3
  rw [mem_neighborFinset] at a0_3
  obtain ⟨x7,⟨a3_7,d7,x8,n3_8,a7_8,d8⟩⟩ := m3
  obtain ⟨a0_4,d4⟩ := mem_filter.mp hx4
  rw [mem_neighborFinset] at a0_4
  obtain ⟨x9,⟨a4_9,d9,x10,n4_10,a9_10,d10⟩⟩ := m4
  obtain ⟨a0_5,d5⟩ := mem_filter.mp hx5
  rw [mem_neighborFinset] at a0_5
  obtain ⟨x11,⟨a5_11,d11,x12,n5_12,a11_12,d12⟩⟩ := m5
  obtain ⟨a0_6,d6⟩ := mem_filter.mp hx6
  rw [mem_neighborFinset] at a0_6
  obtain ⟨x13,⟨a6_13,d13,x14,n6_14,a13_14,d14⟩⟩ := m6
  exact excludeSpent8ABBBB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    d0 a0_1.ne a0_1 a0_2.ne
    a0_2 a0_3.ne a0_3 a0_4.ne
    a0_4 a0_5.ne a0_5 a0_6.ne
    a0_6 (unequal_degrees d0 d7 (by decide)) (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide))
    (unequal_degrees d0 d10 (by decide)) (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide))
    (unequal_degrees d0 d14 (by decide)) d1 (unequal_degrees d1 d2 (by decide)) (unequal_degrees d1 d3 (by decide))
    (unequal_degrees d1 d4 (by decide)) (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide)) (unequal_degrees d1 d14 (by decide)) d2
    (by grind) (by grind) (by grind) (by grind)
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d13 (by decide))
    d3 (by grind) (by grind) (by grind)
    a3_7.ne a3_7 n3_8 (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d11 (by decide)) (unequal_degrees d3 d13 (by decide)) d4 (by grind)
    (by grind) (unequal_degrees d4 d7 (by decide)) a4_9.ne a4_9
    n4_10 (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d13 (by decide)) d5
    (by grind) (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d9 (by decide)) a5_11.ne
    a5_11 n5_12 (unequal_degrees d5 d13 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide)) a6_13.ne
    a6_13 n6_14 d7 a7_8.ne
    a7_8 (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d14 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d11 (by decide)) (unequal_degrees d8 d13 (by decide))
    d9 a9_10.ne a9_10 (unequal_degrees d9 d12 (by decide))
    (unequal_degrees d9 d14 (by decide)) d10 (unequal_degrees d10 d11 (by decide)) (unequal_degrees d10 d13 (by decide))
    d11 a11_12.ne a11_12 (unequal_degrees d11 d14 (by decide))
    d12 (unequal_degrees d12 d13 (by decide)) d13 a13_14.ne
    a13_14 d14 nt1

end NineQuarters.Rule
