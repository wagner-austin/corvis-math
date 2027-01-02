import problems.nine_quarters.cases.CaseShape

open Finset SimpleGraph
namespace NineQuarters
open Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {S T : Finset (Fin n)}

theorem Region.lows (r : Region G S) :
    S.card = 3 ∧ ∀ x ∈ S, G.degree x = 4 := by
  rcases r with o|b
  · exact ⟨o.1,o.2.1⟩
  · exact ⟨b.1,b.2.1⟩

theorem Region.ports (r : Region G S) :
    ∃ u v z, u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ boundary G S = {u,v,z} ∧
      G.degree u = 5 ∧ G.degree v = 5 ∧ 5 ≤ G.degree z := by
  rcases r with o|b
  · obtain ⟨u,v,z,uv,uz,vz,eq⟩ := card_eq_three.mp o.2.2.1
    have d := o.2.2.2
    rw [eq] at d
    exact ⟨u,v,z,uv,uz,vz,eq,d u (by simp),d v (by simp),(d z (by simp)).ge⟩
  · obtain ⟨_,_,u,v,z,uv,eq,du,dv,dz,_⟩ := b
    exact ⟨u,v,z,uv,by grind,by grind,eq,du,dv,by omega⟩

theorem Region.high (r : Region G S) {x} (hx : x ∈ boundary G S) : 5 ≤ G.degree x := by
  obtain ⟨u,v,z,_,_,_,eq,du,dv,dz⟩ := r.ports
  simp only [eq,mem_insert,mem_singleton] at hx
  grind

theorem Region.closed (r : Region G S) {x y} (hx : x ∈ S) (xy : G.Adj x y)
    (dy : G.degree y = 4) : y ∈ S := by
  by_contra out
  have := r.high (x := y) (mem_filter.mpr ⟨mem_univ _,out,x,hx,xy⟩)
  omega

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem region_shape {S : Finset (Fin n)} (r : Region G S) :
    Classified G S := by
  obtain ⟨u,v,z,uv,uz,vz,B,du,dv,dz⟩ := r.ports
  obtain ⟨a,b,d,ab,ad,bd,A⟩ := card_eq_three.mp r.lows.1
  have da := r.lows.2 a (by simp [A])
  have db := r.lows.2 b (by simp [A])
  have dd := r.lows.2 d (by simp [A])
  have row {x} (xs : x ∈ S) (y) (xy : G.Adj x y) : y ∈ [a,b,d,u,v,z] := by
    have mem : y ∈ S ∨ y ∈ boundary G S := by
      by_cases ys : y ∈ S
      · exact .inl ys
      exact .inr (mem_filter.mpr ⟨mem_univ _,ys,x,xs,xy⟩)
    rw [B,A] at mem
    simpa [or_assoc] using mem
  have A1 : S = {b,d,a} := by ext; simp only [A,mem_insert,mem_singleton]; tauto
  have A2 : S = {a,d,b} := by ext; simp only [A,mem_insert,mem_singleton]; tauto
  have B1 : boundary G S = {v,u,z} := by rw [B,insert_comm]
  by_contra bad
  refine excludeShape hn c h a b d u v z da ab ad (by grind) (by grind) (by grind)
    db bd (by grind) (by grind) (by grind) dd (by grind) (by grind) (by grind)
    du uv uz dv vz (row (by simp [A])) (row (by simp [A])) (row (by simp [A]))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro m; apply bad
  · exact ⟨b,d,a,u,v,z,A1,B,du,dv,dz,.inr (.inl m)⟩
  · exact ⟨b,d,a,u,v,z,A1,B,du,dv,dz,.inl m⟩
  · exact ⟨b,d,a,u,v,z,A1,B,du,dv,dz,.inr (.inr m)⟩
  · exact ⟨b,d,a,v,u,z,A1,B1,dv,du,dz,.inl m⟩
  · exact ⟨b,d,a,v,u,z,A1,B1,dv,du,dz,.inr (.inr m)⟩
  · exact ⟨a,d,b,u,v,z,A2,B,du,dv,dz,.inr (.inl m)⟩
  · exact ⟨a,d,b,u,v,z,A2,B,du,dv,dz,.inl m⟩
  · exact ⟨a,d,b,u,v,z,A2,B,du,dv,dz,.inr (.inr m)⟩
  · exact ⟨a,d,b,v,u,z,A2,B1,dv,du,dz,.inl m⟩
  · exact ⟨a,d,b,v,u,z,A2,B1,dv,du,dz,.inr (.inr m)⟩
  · exact ⟨a,b,d,u,v,z,A,B,du,dv,dz,.inr (.inl m)⟩
  · exact ⟨a,b,d,u,v,z,A,B,du,dv,dz,.inl m⟩
  · exact ⟨a,b,d,u,v,z,A,B,du,dv,dz,.inr (.inr m)⟩
  · exact ⟨a,b,d,v,u,z,A,B1,dv,du,dz,.inl m⟩
  · exact ⟨a,b,d,v,u,z,A,B1,dv,du,dz,.inr (.inr m)⟩

end NineQuarters
