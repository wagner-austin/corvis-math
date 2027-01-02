import problems.nine_quarters.Parts
import problems.nine_quarters.Structure
open Finset SimpleGraph
namespace NineQuarters
open Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {S T : Finset (Fin n)}

theorem Region.size (r : Region G S) : (boundary G S).card = 3 := by
  obtain ⟨u,v,z,uv,uz,vz,eq,_⟩ := r.ports
  exact card_eq_three.mpr ⟨u,v,z,uv,uz,vz,eq⟩

theorem Region.six (r : Region G S) : (S ∪ boundary G S).card = 6 := by
  rw [card_union_of_disjoint (disjoint_left.mpr (fun _ ha hb => (mem_filter.mp hb).2.1 ha)),
    r.lows.1,r.size]

set_option maxHeartbeats 800000 in
private theorem Matched.four {a b d e f g v : Fin n} (m : Matched G a b d e f g)
    (eq : S = {a,b,d,e,f,g}) (sz : S.card = 6) (hv : v ∈ S) :
    (G.neighborFinset v ∩ S).card = 4 := by
  subst S
  have nd : [a,b,d,e,f,g].Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (↑[a,b,d,e,f,g] : Multiset (Fin n)))).mp
    change [a,b,d,e,f,g].toFinset.card = 6
    simpa using sz
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  unfold Matched at m
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with hv|hv|hv|hv|hv|hv <;> subst v
  all_goals apply card_eq_four.mpr
  refine ⟨d,e,f,g,?_⟩
  rotate_left
  refine ⟨d,e,f,g,?_⟩
  rotate_left
  refine ⟨a,b,f,g,?_⟩
  rotate_left
  refine ⟨a,b,f,g,?_⟩
  rotate_left
  refine ⟨a,b,d,e,?_⟩
  rotate_left
  refine ⟨a,b,d,e,?_⟩
  rotate_left
  all_goals
    refine ⟨by grind,by grind,by grind,by grind,by grind,by grind,?_⟩
    ext w
    simp only [mem_inter,mem_neighborFinset,mem_insert,mem_singleton]
    grind [SimpleGraph.Adj.symm,SimpleGraph.loopless]

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem region_four {S : Finset (Fin n)} (r : Region G S)
    {v : Fin n} (hv : v ∈ S ∪ boundary G S) :
    (G.neighborFinset v ∩ (S ∪ boundary G S)).card = 4 := by
  obtain ⟨a,b,d,u,w,z,A,B,_,_,_,m⟩ := region_shape hn c h r
  rcases m with m|m|m
  all_goals
    refine m.four ?_ r.six hv
    rw [B,A]
    ext
    simp [or_comm,or_left_comm]

private theorem outside_one (r : Region G S) {q} (hq : q ∈ boundary G S)
    (dq : G.degree q = 5) :
    (G.neighborFinset q \ (S ∪ boundary G S)).card = 1 := by
  have := card_sdiff_add_card_inter (G.neighborFinset q) (S ∪ boundary G S)
  rw [region_four hn c h r (mem_union.mpr (.inr hq)),card_neighborFinset_eq_degree,dq] at this
  omega

omit hn c h in
private theorem next_to_low {x y} (xs : x ∈ S) (xy : G.Adj x y) :
    y ∈ S ∪ boundary G S := by
  by_cases ys : y ∈ S
  · exact mem_union.mpr (.inl ys)
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,ys,x,xs,xy⟩))

private theorem octa_no_t (o : Octa G S) {q} (hq : q ∈ boundary G S) :
    ts G q = ∅ := by
  have r : Region G S := .inl o
  let U := S ∪ boundary G S
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨qt,dt⟩ := (show G.Adj q t ∧ G.degree t = 3 by simpa [ts] using ht)
  have out : t ∉ U := by
    intro mem
    rcases mem_union.mp mem with l|p
    · have := r.lows.2 t l
      omega
    · have := r.high p
      omega
  have unique {u} (p : u ∈ boundary G S) (ut : G.Adj u t) {v}
      (uv : G.Adj u v) (vo : v ∉ U) : v = t :=
    card_le_one.mp (outside_one hn c h r p (o.2.2.2 _ p)).le
      v (mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr uv,vo⟩)
      t (mem_sdiff.mpr ⟨(mem_neighborFinset ..).mpr ut,out⟩)
  have sub : G.neighborFinset t ⊆ boundary G S := by
    intro v vt
    have tv := (mem_neighborFinset ..).mp vt
    by_cases e : q = v
    · exact e ▸ hq
    have qv := degree_three_triangle (by omega) h.one dt qt.symm tv e
    have mem : v ∈ U := by
      by_contra vo
      exact tv.ne' (unique hq qt qv vo)
    exact (mem_union.mp mem).resolve_left (fun l => out (next_to_low l tv.symm))
  have eq := eq_of_subset_of_card_le sub (by rw [card_neighborFinset_eq_degree,dt,r.size])
  have reach := propagate c (D := {t}) (by simp) (P := fun v => v ∈ U) (v := q)
    (by simpa using qt.ne) (mem_union.mpr (.inr hq)) (by
      intro u v _ vn hu uv
      rcases mem_union.mp hu with l|p
      · exact next_to_low l uv
      by_contra vo
      have tu := (mem_neighborFinset ..).mp (eq.symm ▸ p : u ∈ G.neighborFinset t)
      exact vn (mem_singleton.mpr (unique p tu.symm uv vo)))
  have size := cover_size reach
  change n ≤ ({t} : Finset _).card + (S ∪ boundary G S).card at size
  rw [card_singleton,r.six] at size
  omega

theorem region_five {S : Finset (Fin n)} (r : Region G S)
    {q : Fin n} (hq : q ∈ boundary G S) (dq : G.degree q = 5) :
    ts G q = ∅ ∧ (lows G q \ S).card ≤ 1 := by
  constructor
  · rcases r with o|⟨_,_,a,b,z,_,eq,_,_,dz,ta,tb⟩
    · exact octa_no_t hn c h o hq
    simp only [eq,mem_insert,mem_singleton] at hq
    grind
  · rw [← outside_one hn c h r hq dq]
    apply card_le_card
    intro x hx
    obtain ⟨hx,xs⟩ := mem_sdiff.mp hx
    obtain ⟨e,d⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨e,fun m => ?_⟩
    have := r.high ((mem_union.mp m).resolve_left xs)
    omega

omit hn c h in
private theorem friend (r : Region G S) {x} (hx : x ∈ S) :
    ∃ y ∈ S, G.Adj x y := by
  by_contra! no
  have sub : G.neighborFinset x ⊆ boundary G S := by
    intro y hy
    have xy := (mem_neighborFinset ..).mp hy
    exact (mem_union.mp (next_to_low hx xy)).resolve_left (fun a => no y a xy)
  have := card_le_card sub
  rw [card_neighborFinset_eq_degree,r.lows.2 x hx,r.size] at this
  omega

omit hn c h in
private theorem same_region (r : Region G S) (s : Region G T) {x} (xs : x ∈ S)
    (xt : x ∈ T) : S = T := by
  obtain ⟨y,ys,xy⟩ := friend r xs
  have yt := s.closed xt xy (r.lows.2 y ys)
  apply eq_of_subset_of_card_le _ (by rw [r.lows.1,s.lows.1])
  intro z zs
  by_cases zx : z = x
  · exact zx.symm ▸ xt
  by_cases zy : z = y
  · exact zy.symm ▸ yt
  have eq : ({x,y,z} : Finset _) = S := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,xs,ys,zs]
    rw [r.lows.1,card_eq_three.mpr ⟨x,y,z,xy.ne,Ne.symm zx,Ne.symm zy,rfl⟩]
  obtain ⟨w,ws,zw⟩ := friend r zs
  rw [← eq] at ws
  simp only [mem_insert,mem_singleton] at ws
  have wt : w ∈ T := by have := zw.ne'; grind
  exact s.closed wt zw.symm (r.lows.2 z zs)

theorem regions_disjoint {S T : Finset (Fin n)} (r : Region G S) (s : Region G T)
    (ne : S ≠ T) {v : Fin n} (vs : v ∈ S ∪ boundary G S) (vt : v ∈ T ∪ boundary G T) :
    6 ≤ G.degree v := by
  by_contra! small
  have low (x) (xs : x ∈ S) (xt : x ∈ T) := ne (same_region r s xs xt)
  have both : v ∈ boundary G S ∧ v ∈ boundary G T := by
    rcases mem_union.mp vs with a|a <;> rcases mem_union.mp vt with b|b
    · exact (low v a b).elim
    · have := r.lows.2 v a
      have := s.high b
      omega
    · have := s.lows.2 v b
      have := r.high a
      omega
    · exact ⟨a,b⟩
  obtain ⟨a,b⟩ := both
  have := r.high a
  have few := (region_five hn c h r a (by omega)).2
  have sub : G.neighborFinset v ∩ (T ∪ boundary G T) ⊆
      (lows G v \ S) ∪ (boundary G T).erase v := by
    intro x hx
    obtain ⟨e,m⟩ := mem_inter.mp hx
    rcases mem_union.mp m with l|p
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨e,s.lows.2 _ l⟩,fun xs => low x xs l⟩))
    · exact mem_union.mpr (.inr (mem_erase.mpr ⟨((mem_neighborFinset ..).mp e).ne',p⟩))
  have ub := (card_le_card sub).trans (card_union_le ..)
  rw [region_four hn c h s vt,card_erase_of_mem b,s.size] at ub
  omega

end NineQuarters
