import problems.nine_quarters.Count
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v a : Fin n}

def spare (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v a : Fin n) :=
  (G.neighborFinset v).filter fun u => u ≠ a ∧ 4 ≤ G.degree u ∧ ts G u = ∅

theorem spare_room (va : G.Adj v a) :
    (spare G v a).card < G.degree v := by
  have sub : spare G v a ⊆ (G.neighborFinset v).erase a := by
    intro u h
    exact mem_erase.mpr ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).1⟩
  have := card_le_card sub
  have pos := card_pos.mpr ⟨_,(mem_neighborFinset ..).mpr va⟩
  rw [card_erase_of_mem ((mem_neighborFinset ..).mpr va),card_neighborFinset_eq_degree] at this
  rw [card_neighborFinset_eq_degree] at pos
  omega

theorem balance_eq (d : 6 ≤ G.degree v) :
    balance1 G v = initial G v - (∑ u, zero G v u) - ∑ t ∈ ts G v, price G v t := by
  have i := fun u => large_in (G := G) (u := u) d
  simp only [balance1,after,(i _).1,(i _).2.1,sum_const_zero,add_zero,bill_sum d]

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem seats (o : ordinary G a) (va : G.Adj v a) (ne : (ts G v).Nonempty) :
    (ts G v).card + (spare G v a).card + 3 ≤ G.degree v := by
  obtain ⟨t,mt⟩ := ne
  have tv := ((mem_neighborFinset ..).mp (mem_filter.mp mt).1).symm
  have dt := (mem_filter.mp mt).2
  obtain ⟨x,y,vx,vy,xy,row⟩ := other_two dt tv
  have tx : G.Adj t x := by rw [← mem_neighborFinset,row]; simp
  have ty : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
  have na (u) (tu : G.Adj t u) : a ≠ u := by
    rintro rfl
    have := in_ts tu.symm dt
    simp [o.2.2.1] at this
  have ct : ({a,x,y} : Finset _).card = 3 := card_eq_three.mpr ⟨_,_,_,na x tx,na y ty,xy,rfl⟩
  have ds : Disjoint (ts G v) (spare G v a) := by
    refine disjoint_left.mpr fun u h k => ?_
    have := (mem_filter.mp h).2
    have := (mem_filter.mp k).2.2.1
    omega
  have de : Disjoint (ts G v ∪ spare G v a) ({a,x,y} : Finset _) := by
    have dx := no_adjacent_three (by omega) c h.one dt tx
    have dy := no_adjacent_three (by omega) c h.one dt ty
    have da := o.1
    refine disjoint_left.mpr fun u hu he => ?_
    simp only [mem_insert,mem_singleton] at he
    rcases mem_union.mp hu with m|m
    · have := (mem_filter.mp m).2
      grind
    obtain ⟨ua,_,nt⟩ := (mem_filter.mp m).2
    rcases he.resolve_left ua with rfl|rfl
    · have := in_ts tx.symm dt
      simp [nt] at this
    · have := in_ts ty.symm dt
      simp [nt] at this
  have sub : ts G v ∪ spare G v a ∪ {a,x,y} ⊆ G.neighborFinset v := by
    intro u hu
    rcases mem_union.mp hu with e|e
    · rcases mem_union.mp e with k|k <;> exact (mem_filter.mp k).1
    simp only [mem_insert,mem_singleton] at e
    rw [mem_neighborFinset]
    rcases e with rfl|rfl|rfl
    · exact va
    · exact degree_three_triangle (by omega) h.one dt tv tx vx
    · exact degree_three_triangle (by omega) h.one dt tv ty vy
  have := card_le_card sub
  rwa [card_union_of_disjoint de,card_union_of_disjoint ds,ct,card_neighborFinset_eq_degree] at this

theorem block_foot {S : Finset (Fin n)} (d : 6 ≤ G.degree v) (o : ordinary G a)
    (b : Block G S) (m : v ∈ boundary G S) :
    G.neighborFinset v ∩ (S ∪ boundary G S) ⊆ spare G v a := by
  intro u hu
  obtain ⟨e,k⟩ := mem_inter.mp hu
  have du := block_large b d m k ((mem_neighborFinset ..).mp e).ne'
  obtain ⟨l,nt⟩ := block_no_t hn c h b k du
  refine mem_filter.mpr ⟨e,?_,by omega,nt⟩
  rintro rfl
  rcases mem_union.mp k with i|i
  · exact o.2.2.2 _ b i
  · have := Region.high (.inr b) i
    have := o.1
    omega

theorem block_clear (d : 6 ≤ G.degree v) (up : G.degree v ≤ 8) (o : ordinary G a)
    (va : G.Adj v a) {S : Finset (Fin n)} (b : Block G S) (m : v ∈ boundary G S) :
    0 < balance1 G v := by
  have room := spare_room va
  have size := region_four hn c h (.inr b) (mem_union_right _ m)
  have le := card_le_card (block_foot hn c h d o b m)
  have unique (T) (p : Block G T) (k : v ∈ boundary G T) : T = S := by
    by_contra ne
    have ds : Disjoint (G.neighborFinset v ∩ (T ∪ boundary G T))
        (G.neighborFinset v ∩ (S ∪ boundary G S)) := by
      refine disjoint_left.mpr fun u t s => ?_
      have := regions_disjoint hn c h (.inr p) (.inr b) ne (mem_inter.mp t).2 (mem_inter.mp s).2
      have := block_large b d m (mem_inter.mp s).2
        ((mem_neighborFinset ..).mp (mem_inter.mp s).1).ne'
      omega
    have nT := region_four hn c h (.inr p) (mem_union_right _ k)
    have both := card_le_card (union_subset (block_foot hn c h d o p k) (block_foot hn c h d o b m))
    rw [card_union_of_disjoint ds] at both
    omega
  have pay : (∑ u, zero G v u) = 2 := by
    unfold zero
    rw [sum_comm,sum_eq_single S]
    · have no : ¬ Octa G S := fun w => by have := w.2.2.2 v m; omega
      simp only [m,no,b,show G.degree v ≠ 5 by omega,ite_true,ite_false]
      exact share_total (card_pos.mp (by rw [b.1]; decide)) _
    · intro T _ ne
      by_cases k : v ∈ boundary G T
      · have no : ¬ Octa G T := fun w => by have := w.2.2.2 v k; omega
        have j : ¬ Block G T := fun p => ne (unique T p k)
        simp [no,j]
      simp [k]
    · simp
  rw [balance_eq d,pay,initial]
  by_cases ne : (ts G v).Nonempty
  · have := seats hn c h o va ne
    have pos := ne.card_pos
    have eq : G.degree v = 8 := by omega
    obtain ⟨t,et⟩ := card_eq_one.mp (show (ts G v).card = 1 by omega)
    have max := (rate hn c h d up (show t ∈ ts G v by simp [et])).max
    rw [eq,et,sum_singleton]
    norm_num
    linarith
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    have : (6:ℚ) ≤ G.degree v := by exact_mod_cast d
    linarith

end NineQuarters.Rule
