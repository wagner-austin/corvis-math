import problems.nine_quarters.Exclusions
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule.Eight
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v x y z t u a b d e f : Fin n}
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem splitSix (dv : G.degree v = 8) (ht : t ∈ ts G v) (hu : u ∈ ts G v)
    (p : Paid G v a) (r : Free G v b) (tu : [t,u].Nodup) (ab : [a,b].Nodup)
    (mt : D G t 6) (mu : D G u 6) : False := by
  rcases dichotomy mu with m|m
  · exact barOctEGOO hn c h dv ht hu p.free r tu ab mt m
  rcases dichotomy mt with k|k
  · exact barOctEGOO hn c h dv hu ht p.free r (by simpa [ne_comm] using tu) ab mu k
  · exact barOctIIHO hn c h dv ht hu p r tu ab k m

theorem sevenPaid (dv : G.degree v = 8) {s : Finset (Fin n)} (len : s.card = 7)
    (ps : ∀ u ∈ s, Paid G v u) (hx : x ∉ s) (vx : Free G v x)
    (dx : G.degree x = 4 ∨ Five G v x) : False := by
  have small : G.degree x ≤ 5 := by
    rcases dx with k|k
    · omega
    · exact k.degree.le
  have row : insert x s = G.neighborFinset v := by
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff]
      exact ⟨(mem_neighborFinset ..).mpr vx.edge,fun u i => (mem_neighborFinset ..).mpr (ps u i).free.edge⟩
    · rw [card_neighborFinset_eq_degree,dv,card_insert_of_notMem hx,len]
  obtain ⟨a,ha,ax⟩ : ∃ a ∈ s, ¬ G.Adj x a := by
    by_contra! bad
    have sub : s ⊆ G.neighborFinset x := fun u m => (mem_neighborFinset ..).mpr (bad u m)
    have := card_le_card sub
    rw [card_neighborFinset_eq_degree] at this
    omega
  have p := ps a ha
  have sub : G.neighborFinset a ∩ G.neighborFinset v ⊆ s.erase a := by
    intro y i
    rw [← row,mem_inter,mem_insert,mem_neighborFinset] at i
    exact mem_erase.mpr ⟨i.1.ne',i.2.resolve_left (fun e => ax (e ▸ i.1.symm))⟩
  obtain ⟨b,mb,d,md,bd⟩ := one_lt_card.mp
    (full_link hn c h (covered hn c h) (by omega) p.ord p.full).1
  obtain ⟨ba,hb⟩ := mem_erase.mp (sub mb)
  obtain ⟨da,hd⟩ := mem_erase.mp (sub md)
  have ab := (mem_neighborFinset ..).mp (mem_inter.mp mb).1
  have ad := (mem_neighborFinset ..).mp (mem_inter.mp md).1
  have rem : (((s.erase a).erase b).erase d).card = 4 := by
    rw [card_erase_of_mem (by simp [hd,da,bd.symm]),card_erase_of_mem (by simp [hb,ba]),
      card_erase_of_mem ha,len]
  obtain ⟨e,f,g,k,ef,eg,ek,fg,fk,gk,eq⟩ := card_eq_four.mp rem
  have rest (y) (m : y ∈ ({e,f,g,k} : Finset _)) : y ≠ d ∧ y ≠ b ∧ y ≠ a ∧ y ∈ s := by
    rw [← eq] at m
    simpa only [mem_erase] using m
  have he := rest e (by simp)
  have hf := rest f (by simp)
  have hg := rest g (by simp)
  have hk := rest k (by simp)
  have ns : [a,b,d,e,f,g,k,x].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  have low := barOctHHHHHHHL (x8 := x) hn c h dv p (ps b hb) (ps d hd) (ps e he.2.2.2)
    (ps f hf.2.2.2) (ps g hg.2.2.2) (ps k hk.2.2.2)
  rcases dx with l|j
  · exact low vx l ns ab ad
  · exact barOctHHHHHHHV hn c h dv p (ps b hb) (ps d hd) (ps e he.2.2.2)
      (ps f hf.2.2.2) (ps g hg.2.2.2) (ps k hk.2.2.2) j ns ab ad

end NineQuarters.Rule.Eight
