import problems.nine_quarters.Three
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {v : Fin n}
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

namespace Seven

theorem none_full (cov : Covered G) (dv : G.degree v = 7) :
    (live G v).card + (fulls G v).card ≤ 10 := by
  have fl := fulls_le (G := G) (v := v)
  have l7 := count (G := G) (v := v) (L := []) dv (by simp) (by simp)
  simp only [List.length_nil] at l7
  have off : ∀ p ∈ [v], p ∉ live G v := by
    intro p m
    rw [List.mem_singleton.mp m]
    exact self_off
  by_contra! many
  by_cases all : (live G v).card = 7
  · obtain ⟨F,B,C,hF,hm,nd,kF,kB,kC,-⟩ :=
      pick (v := v) hn c h cov (by omega) 4 3 (by omega) (by omega) (List.nodup_singleton v) off
    obtain ⟨f,g,i,j,rfl⟩ := len4 hF
    rcases (show B.length = 0 ∨ B.length = 1 ∨ B.length = 2 ∨ B.length = 3 by omega) with e|e|e|e
    · obtain rfl := List.length_eq_zero_iff.mp e
      obtain ⟨x,y,z,rfl⟩ := len3 (l := C) (by simpa using hm)
      apply lineSevNone3 hn c h dv nd <;> lists kF kB kC
    · obtain ⟨x,rfl⟩ := len1 e
      obtain ⟨y,z,rfl⟩ := len2 (l := C)
        (by simp only [List.length_cons,List.length_nil] at hm; omega)
      apply lineSevNone2 hn c h dv nd <;> lists kF kB kC
    · obtain ⟨x,y,rfl⟩ := len2 e
      obtain ⟨z,rfl⟩ := len1 (l := C)
        (by simp only [List.length_cons,List.length_nil] at hm; omega)
      apply lineSevNone1 hn c h dv nd <;> lists kF kB kC
    · obtain ⟨x,y,z,rfl⟩ := len3 e
      obtain rfl := List.length_eq_zero_iff.mp
        (show C.length = 0 by simp only [List.length_cons,List.length_nil] at hm; omega)
      apply lineSevNone0 hn c h dv nd <;> lists kF kB kC
  · obtain ⟨F,B,C,hF,hm,nd,kF,kB,kC,-⟩ :=
      pick (v := v) hn c h cov (by omega) 5 1 (by omega) (by omega) (List.nodup_singleton v) off
    obtain ⟨f,g,i,j,k,rfl⟩ := len5 hF
    rcases (show B.length = 0 ∨ B.length = 1 by omega) with e|e
    · obtain rfl := List.length_eq_zero_iff.mp e
      obtain ⟨z,rfl⟩ := len1 (l := C) (by simpa using hm)
      obtain ⟨x,vx,nd⟩ := rest (G := G) (L := [f,g,i,j,k,z]) (by simp [dv]) nd
      rcases kinds kF vx with no|dx|⟨dx,s,xs,ds⟩|⟨dx,s,xs,ds,⟨u,su,xu,du⟩|⟨l,m,sl,sm,dl,dm⟩⟩
      · apply lineSevNoneX5n hn c h dv nd <;>
          first | lists kF kB kC | (refine no _ ?_; simp)
      · apply lineSevNoneX5l hn c h dv nd <;> lists kF kB kC
      · apply lineSevNoneX5f hn c h dv nd (s8 := s) <;> lists kF kB kC
      · apply lineSevNoneX5s hn c h dv nd (s8 := s) (s9 := u) <;> lists kF kB kC
      · have xl := tri hn h ds xs.symm sl (by rintro rfl; omega)
        have xm := tri hn h ds xs.symm sm (by rintro rfl; omega)
        apply lineSevNoneX5b hn c h dv nd (s8 := s) (l := l) (m := m) <;> lists kF kB kC
    · obtain ⟨z,rfl⟩ := len1 e
      obtain rfl := List.length_eq_zero_iff.mp
        (show C.length = 0 by simp only [List.length_cons,List.length_nil] at hm; omega)
      obtain ⟨x,vx,nd⟩ := rest (G := G) (L := [f,g,i,j,k,z]) (by simp [dv]) nd
      rcases kinds kF vx with no|dx|⟨dx,s,xs,ds⟩|⟨dx,s,xs,ds,⟨u,su,xu,du⟩|⟨l,m,sl,sm,dl,dm⟩⟩
      · apply lineSevNoneX4n hn c h dv nd <;>
          first | lists kF kB kC | (refine no _ ?_; simp)
      · apply lineSevNoneX4l hn c h dv nd <;> lists kF kB kC
      · apply lineSevNoneX4f hn c h dv nd (s8 := s) <;> lists kF kB kC
      · apply lineSevNoneX4s hn c h dv nd (s8 := s) (s9 := u) <;> lists kF kB kC
      · have xl := tri hn h ds xs.symm sl (by rintro rfl; omega)
        have xm := tri hn h ds xs.symm sm (by rintro rfl; omega)
        apply lineSevNoneX4b hn c h dv nd (s8 := s) (l := l) (m := m) <;> lists kF kB kC

theorem no_t (cov : Covered G) (dv : G.degree v = 7) (no : ts G v = ∅) :
    (∑ u ∈ G.neighborFinset v, act G v u) ≤ 5 := by
  by_cases some : fullAt G v
  · have g : gift G v = 1/2 := by simp [gift,dv,some]
    by_cases bad : ∃ q, 1/2 < four G v q
    · obtain ⟨q,bad⟩ := bad
      exact heavy_sum hn c h cov dv g bad
    push Not at bad
    have le : ((live G v).card : ℚ) + (fulls G v).card ≤ 10 := by
      exact_mod_cast none_full hn c h cov dv
    linarith [act_sum hn c h cov (by omega) g bad]
  · have g : gift G v = 2/3 := by simp [gift,dv,some,no]
    have le := sum_le_card_nsmul (G.neighborFinset v) (act G v) (2/3) fun u m => by
      refine low_act hn c h cov (by omega) ((mem_neighborFinset ..).mp m).ne' _ (by norm_num)
        g.le ((no_heavy hn c h cov dv g).trans (by norm_num)) fun k => some ?_
      obtain ⟨-,o,f⟩ := mem_filter.mp k
      exact ⟨u,o,f⟩
    rw [card_neighborFinset_eq_degree,dv] at le
    exact le.trans (by norm_num)

end Seven
open Seven

theorem seven_nonneg (cov : Covered G) (dv : G.degree v = 7) : 0 ≤ finalCharge G v := by
  have d6 : 6 ≤ G.degree v := by omega
  have i := fun u => large_in (G := G) (u := u) (v := v) d6
  have out : (∑ u, three G v u) + (∑ u, four G v u) = ∑ u ∈ G.neighborFinset v, asks G v u := by
    rw [three_sum,four_sum,← sum_add_distrib]
    rfl
  have b : balance1 G v = 5 - (∑ u, zero G v u) - ∑ t ∈ ts G v, cost G v t := by
    simp only [balance1,after,(i _).1,(i _).2.1,sum_const_zero,one_ts d6,initial,dv]
    norm_num
  have f : finalCharge G v = balance1 G v - ∑ u ∈ G.neighborFinset v, asks G v u := by
    rw [← out]
    simp only [finalCharge,balance3,after,(i _).2.2.1,(i _).2.2.2,sum_const_zero]
    ring
  have z := zero_pay hn c h (v := v) d6
  have split : (∑ u ∈ G.neighborFinset v, act G v u) =
      (∑ u ∈ G.neighborFinset v, inBlock G v u) + ∑ u ∈ G.neighborFinset v, asks G v u :=
    sum_add_distrib
  by_cases no : ts G v = ∅
  · have := Seven.no_t hn c h cov dv no
    rw [f,b,no,sum_empty]
    linarith
  obtain ⟨t,mt⟩ := ne_empty_iff_nonempty.mp no
  have g : gift G v = 1/2 := by
    simp [gift,dv,show (ts G v).Nonempty from ⟨t,mt⟩]
  have sum := act_sum hn c h cov d6 g fun _ => light_t hn c h cov dv mt
  rcases Seven.enough hn c h cov dv ⟨t,mt⟩ with e|⟨e,l⟩
  · rw [f,b]
    linarith
  · have b0 : (∑ u ∈ G.neighborFinset v, inBlock G v u) = 0 := sum_eq_zero fun u _ => by
      by_contra k
      have := block_four hn c h k
      omega
    have z0 : 0 ≤ ∑ u, zero G v u := sum_nonneg fun u _ => by
      refine sum_nonneg fun S _ => ?_
      split_ifs <;> first | exact share_nonneg (by norm_num) | exact le_rfl
    have le : balance1 G v ≤ 0 := by
      rw [b,e]
      linarith
    rw [f,sum_eq_zero fun u _ => asks_spent d6 le,b,e]
    linarith

end NineQuarters.Rule
