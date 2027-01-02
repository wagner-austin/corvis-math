import problems.nine_quarters.Definitions
import problems.nine_quarters.cases.CasePort
open SimpleGraph Finset
namespace NineQuarters
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

private theorem boundary_size (hn : 10 ≤ n) (c : ThreeConnected G)
    (S : Finset (Fin n)) (ne : S.Nonempty) (small : S.card ≤ 7) :
    3 ≤ (boundary G S).card := by
  by_contra! lt
  obtain ⟨x,xs⟩ := ne
  have reach := propagate c (D := boundary G S) (by omega) (P := fun t => t ∈ S)
    (v := x) (fun hx => (mem_filter.mp hx).2.1 xs) xs (by
      intro a b _ hb ha ab
      by_contra out
      exact hb (mem_filter.mpr ⟨mem_univ _,out,a,ha,ab⟩))
  have := cover_size reach
  omega

private theorem inside_or_boundary {S : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ S) (ab : G.Adj a b) : b ∈ S ∪ boundary G S := by
  by_cases hb : b ∈ S
  · exact mem_union.mpr (.inl hb)
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hb,a,ha,ab⟩))

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem port_unique {S : Finset (Fin n)} (o : Octa G S)
    {x v w : Fin n} (hx : x ∈ boundary G S)
    (hv : v ∉ S ∪ boundary G S) (hw : w ∉ S ∪ boundary G S)
    (xv : G.Adj x v) (xw : G.Adj x w) : v = w := by
  by_contra vw
  obtain ⟨sn,sd,bn,bd⟩ := o
  obtain ⟨a,b,d,ab,ad,bd',s⟩ := card_eq_three.mp sn
  obtain ⟨y,z,yz,rest⟩ := card_eq_two.mp (show ((boundary G S).erase x).card = 2 by
    rw [card_erase_of_mem hx,bn])
  have B : boundary G S = {x,y,z} := by rw [← rest,insert_erase hx]
  have xx := notMem_erase x (boundary G S)
  rw [rest] at xx
  simp only [mem_insert,mem_singleton,not_or] at xx
  have hy : y ∈ boundary G S := by rw [B]; simp
  have hz : z ∈ boundary G S := by rw [B]; simp
  have ha : a ∈ S := by rw [s]; simp
  have hb : b ∈ S := by rw [s]; simp
  have hd : d ∈ S := by rw [s]; simp
  have diff {u t} (uS : u ∈ S) (tB : t ∈ boundary G S) : u ≠ t := by
    rintro rfl
    exact (mem_filter.mp tB).2.1 uS
  have lowout {u t} (uS : u ∈ S) (tO : t ∉ S ∪ boundary G S) : u ≠ t :=
    fun e => tO (mem_union.mpr (.inl (e ▸ uS)))
  have portout {u t} (uB : u ∈ boundary G S) (tO : t ∉ S ∪ boundary G S) : u ≠ t :=
    fun e => tO (mem_union.mpr (.inr (e ▸ uB)))
  have row {u} (uS : u ∈ S) (r) (e : G.Adj u r) : r ∈ [a,b,d,x,y,z] := by
    have mem := inside_or_boundary uS e
    rw [B,s] at mem
    simp only [mem_union,mem_insert,mem_singleton] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    tauto
  exact excludePort hn c h a b d x y z v w
    (sd a ha) ab ad (diff ha hx) (diff ha hy) (diff ha hz) (lowout ha hv) (lowout ha hw)
    (sd b hb) bd' (diff hb hx) (diff hb hy) (diff hb hz) (lowout hb hv) (lowout hb hw)
    (sd d hd) (diff hd hx) (diff hd hy) (diff hd hz) (lowout hd hv) (lowout hd hw)
    (bd x hx) xx.1 xx.2 xv.ne xv xw.ne xw
    (bd y hy) yz (portout hy hv) (portout hy hw)
    (bd z hz) (portout hz hv) (portout hz hw) vw (row ha) (row hb) (row hd)

theorem port_exit_injective {S : Finset (Fin n)} (o : Octa G S)
    {v x w : Fin n} (out : v ∉ S ∪ boundary G S)
    (hx : x ∈ boundary G S) (hw : w ∈ boundary G S)
    (vx : G.Adj v x) (vw : G.Adj v w) : x = w := by
  by_contra xw
  let U := insert x (insert w S)
  have sz : U.card ≤ 7 := by
    have := o.1
    have := card_insert_le w S
    have iu : U.card ≤ (insert w S).card + 1 := card_insert_le ..
    omega
  have lower := boundary_size hn c U ⟨x,by simp [U]⟩ sz
  have sub : boundary G U ⊆ insert v (((boundary G S).erase x).erase w) := by
    intro t ht
    obtain ⟨_,tu,a,au,e⟩ := mem_filter.mp ht
    simp only [U,mem_insert,not_or] at tu au
    rw [mem_insert,mem_erase,mem_erase]
    by_cases inside : t ∈ S ∪ boundary G S
    · exact .inr ⟨tu.2.1,tu.1,(mem_union.mp inside).resolve_left tu.2.2⟩
    left
    rcases au with rfl|rfl|s
    · exact port_unique hn c h o hx inside out e vx.symm
    · exact port_unique hn c h o hw inside out e vw.symm
    · exact False.elim (inside (inside_or_boundary s e))
  have upper := (card_le_card sub).trans (card_insert_le ..)
  rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xw,hw⟩ : w ∈ (boundary G S).erase x),
    card_erase_of_mem hx,o.2.2.1] at upper
  omega

theorem port_isolation {S : Finset (Fin n)} (o : Octa G S)
    {v x : Fin n} (out : v ∉ S ∪ boundary G S) (port : x ∈ boundary G S)
    (vx : G.Adj v x) {w : Fin n} (vw : G.Adj v w) : ¬ G.Adj x w := by
  intro xw
  by_cases inside : w ∈ S ∪ boundary G S
  · rcases mem_union.mp inside with low|b
    · exact out (inside_or_boundary low vw.symm)
    · exact xw.ne (port_exit_injective hn c h o out port b vx vw)
  · exact vw.ne (port_unique hn c h o port out inside vx.symm xw)
end NineQuarters
