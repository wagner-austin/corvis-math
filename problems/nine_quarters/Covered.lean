import problems.nine_quarters.Clear
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v a x y t : Fin n}

theorem absent_block (dv : 6 ≤ G.degree v)
    (no : ¬ ∃ S, Block G S ∧ v ∈ boundary G S) (u) : zero G v u = 0 := by
  refine sum_eq_zero fun S _ => ?_
  by_cases k : v ∈ boundary G S
  · have r : ¬ Octa G S := fun b => by have := b.2.2.2 v k; omega
    have b : ¬ Block G S := fun b => no ⟨S,b,k⟩
    simp [r,b]
  · simp [k]

theorem ts_edge (e : t ∈ ts G v) : G.Adj v t ∧ G.degree t = 3 :=
  ⟨(mem_neighborFinset ..).mp (mem_filter.mp e).1,(mem_filter.mp e).2⟩

theorem two_no_low (dv : G.degree v = 6) (neg : ¬ Nonpayer G v)
    (e : x ∈ ts G v) (f : y ∈ ts G v) (xy : x ≠ y) : ¬ L G x := by
  rintro ⟨a,xa,da⟩
  obtain ⟨vx,dx⟩ := ts_edge e
  obtain ⟨vy,dy⟩ := ts_edge f
  exact neg (.inr (.inr (.inr (.inr (.inl ⟨dv,x,a,y,vx,dx,xa,da,vy,dy,xy⟩)))))

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem middle_left (d : 6 ≤ G.degree v) (up : G.degree v ≤ 8)
    (o : ordinary G a) (va : G.Adj v a) (safe : G.degree v = 6 → ¬ Nonpayer G v) :
    0 < balance1 G v := by
  by_cases block : ∃ S, Block G S ∧ v ∈ boundary G S
  · obtain ⟨S,b,m⟩ := block
    exact block_clear hn c h d up o va b m
  rw [balance_eq d]
  simp only [absent_block d block,sum_const_zero,sub_zero,sub_pos]
  obtain ⟨l,nd,mem,len,bill,cmp⟩ := ordered_prices G v
  rw [← bill,initial]
  have bound : l.length + 3 ≤ G.degree v := by
    by_cases ne : (ts G v).Nonempty
    · have := seats hn c h o va ne
      omega
    · rw [len,not_nonempty_iff_eq_empty.mp ne,card_empty]
      omega
  have six (e : G.degree v = 6) : l.length ≤ 2 := by
    by_contra! gt
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp
      (show 2 < (ts G v).card by omega)
    exact safe e (.inr (.inr (.inl ⟨e,x,y,z,xy,xz,yz,(ts_edge hx).1,
      (ts_edge hy).1,(ts_edge hz).1,(ts_edge hx).2,(ts_edge hy).2,(ts_edge hz).2⟩)))
  rcases l with _|⟨t,l⟩
  · have : (6:ℚ) ≤ G.degree v := by exact_mod_cast d
    simp only [List.map_nil,List.sum_nil]
    linarith
  have ht := mem t (by simp)
  rcases l with _|⟨u,l⟩
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have r := rate hn c h d up ht
    by_cases e : G.degree v = 6
    · rw [e]
      norm_num
      by_contra! ge
      obtain ⟨a,y,ta,da,ty,dy⟩ := (r.high (by linarith)).resolve_right
        (by rintro ⟨f,_⟩; omega)
      exact safe e (.inr (.inr (.inr (.inl ⟨e,t,a,y,(ts_edge ht).1,
        (ts_edge ht).2,ta,da,ty,dy⟩))))
    · have : (7:ℚ) ≤ G.degree v := by exact_mod_cast (show 7 ≤ G.degree v by omega)
      linarith [r.max]
  have hu := mem u (by simp)
  obtain ⟨p0,cmp⟩ := List.pairwise_cons.mp cmp
  have tu := p0 u (by simp)
  rcases l with _|⟨w,l⟩
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    by_cases e : G.degree v = 6
    · have ne : t ≠ u := by simpa using nd
      have k := cap62 hn c h e o va ht hu nd tu
        (two_no_low e (safe e) ht hu ne) (two_no_low e (safe e) hu ht ne.symm)
      rw [e]; norm_num; exact k
    by_cases f : G.degree v = 7
    · rw [f]; norm_num; exact cap72 hn c h f o va ht hu nd tu
    rw [show G.degree v = 8 by omega]
    norm_num
    linarith [(rate hn c h d up ht).max,(rate hn c h d up hu).max]
  have hw := mem w (by simp)
  obtain ⟨p1,cmp⟩ := List.pairwise_cons.mp cmp
  have uw := p1 w (by simp)
  have ne : G.degree v ≠ 6 := fun e => by simpa using six e
  rcases l with _|⟨x,l⟩
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← add_assoc]
    rcases (show G.degree v = 7 ∨ G.degree v = 8 by omega) with e|e
    · rw [e]; norm_num; exact cap73 hn c h e o va ht hu hw nd tu uw
    · rw [e]; norm_num; exact cap83 hn c h e o va ht hu hw nd tu uw
  have hx := mem x (by simp)
  obtain ⟨p2,cmp⟩ := List.pairwise_cons.mp cmp
  have wx := p2 x (by simp)
  rcases l with _|⟨y,l⟩
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← add_assoc]
    rcases (show G.degree v = 7 ∨ G.degree v = 8 by omega) with e|e
    · rw [e]; norm_num; exact cap74 hn c h e o va ht hu hw hx nd tu uw wx
    · rw [e]; norm_num; exact cap84 hn c h e o va ht hu hw hx nd tu uw wx
  have hy := mem y (by simp)
  have xy := (List.pairwise_cons.mp cmp).1 y (by simp)
  simp only [List.length_cons] at bound
  have e : G.degree v = 8 := by omega
  have el : l = [] := List.length_eq_zero_iff.mp (by omega)
  subst l
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← add_assoc]
  rw [e]; norm_num; exact cap85 hn c h e o va ht hu hw hx hy nd tu uw wx xy

theorem spent_high (dv : 7 ≤ G.degree v) (o : ordinary G a) (va : G.Adj v a) :
    0 < balance1 G v := by
  by_cases k : 9 ≤ G.degree v
  · exact big_left hn c h k ⟨a,o,va⟩
  exact middle_left hn c h (by omega) (by omega) o va (by intro; omega)

theorem covered : Covered G := by
  intro a o v av no
  by_contra neg
  have nt : G.degree v ≠ 3 := by
    intro d
    have := in_ts av d
    simp [o.2.2.1] at this
  have d := at_least_three (by omega) h.one v
  have nv : G.degree v ≠ 4 := fun e => neg (.inl e)
  apply no
  refine mem_filter.mpr ⟨(mem_neighborFinset ..).mpr av,?_,?_⟩
  · intro S b m
    rcases mem_union.mp m with f|f
    · exact nv (b.2.1 _ f)
    · exact neg (.inr (.inr (.inr (.inr (.inr ⟨S,b,f⟩)))))
  · by_cases k : G.degree v = 5
    · refine .inl ⟨k,eq_empty_of_forall_notMem fun t e => ?_⟩
      exact neg (.inr (.inl ⟨k,t,(ts_edge e).1,(ts_edge e).2⟩))
    right
    refine ⟨by omega,?_⟩
    by_cases big : 7 ≤ G.degree v
    · exact spent_high hn c h big o av.symm
    · exact middle_left hn c h (by omega) (by omega) o av.symm (fun _ => neg)

end NineQuarters.Rule
