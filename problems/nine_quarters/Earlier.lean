import problems.nine_quarters.cases.Case3455
import problems.nine_quarters.cases.Case5333
import problems.nine_quarters.cases.Case3555s1
import problems.nine_quarters.cases.Case3456s2
import problems.nine_quarters.cases.Case53444
import problems.nine_quarters.cases.Case544444
import problems.nine_quarters.cases.Case44444
import problems.nine_quarters.cases.Case44445
import problems.nine_quarters.cases.Case44446
import problems.nine_quarters.cases.Case44455s3
import problems.nine_quarters.cases.Case44456s3
import problems.nine_quarters.cases.Case44555s23
import problems.nine_quarters.cases.Case44556s23
import problems.nine_quarters.cases.Case44555s2s3
import problems.nine_quarters.cases.Case44556s2s3
import problems.nine_quarters.cases.Case45555s123
import problems.nine_quarters.cases.Case45556s123
import problems.nine_quarters.cases.Case45555s12s3
import problems.nine_quarters.cases.Case45556s12s3
import problems.nine_quarters.cases.Case45555s1s2s3
import problems.nine_quarters.cases.Case45556s1s2s3

open SimpleGraph Finset
namespace NineQuarters
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

set_option linter.unusedSectionVars false in
theorem t_low_count {t : Fin n} (dt : G.degree t = 3) :
    ((G.neighborFinset t).filter (fun w => G.degree w = 4)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  simp only [mem_filter,mem_neighborFinset] at hx hy
  by_contra ne
  exact no_two_four (by omega) h dt hx.1 hy.1 ne hx.2 hy.2

theorem t_low_five {t x y z : Fin n} (dt : G.degree t = 3)
    (a : G.Adj t x) (b : G.Adj t y) (f : G.Adj t z)
    (dx : G.degree x = 4) (dy : G.degree y = 5) (zx : z ≠ x) (zy : z ≠ y) :
    6 ≤ G.degree z := by
  by_contra! bad
  have ge := no_adjacent_three (by omega) c h.one dt f
  have ne : G.degree z ≠ 4 := no_two_four (by omega) h dt a f zx.symm dx
  have xy : x ≠ y := by intro e; rw [e] at dx; omega
  exact exclude3455 hn c h t x y z dt a.ne a b.ne b f.ne f dx xy zx.symm dy zy.symm (by omega)

theorem five_t_count {v : Fin n} (dv : G.degree v = 5) :
    ((G.neighborFinset v).filter (fun w => G.degree w = 3)).card ≤ 2 := by
  by_contra! bad
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp bad
  simp only [mem_filter,mem_neighborFinset] at hx hy hz
  exact exclude5333 hn c h v x y z dv hx.1.ne hx.1 hy.1.ne hy.1 hz.1.ne hz.1
    hx.2 xy xz hy.2 yz hz.2

omit hn c h in
private theorem degrees_ne {x y : Fin n} {i j : ℕ}
    (a : G.degree x = i) (b : G.degree y = j) (d : i ≠ j) : x ≠ y :=
  by rintro rfl; exact d (a.symm.trans b)

theorem five_two_t {v t s x y : Fin n} (dv : G.degree v = 5)
    (a : G.Adj v t) (b : G.Adj v s) (dt : G.degree t = 3) (ds : G.degree s = 3)
    (ts : t ≠ s) (f : G.Adj t x) (g : G.Adj t y)
    (xv : x ≠ v) (yv : y ≠ v) (xy : x ≠ y) :
    ¬ ((G.degree x = 5 ∧ G.degree y = 5) ∨ (G.degree x = 4 ∧ G.degree y = 6)) := by
  rintro (⟨dx,dy⟩|⟨dx,dy⟩)
  · exact exclude3555s1 hn c h t v x y s dt a.ne' a.symm f.ne f g.ne g ts
      dv xv.symm yv.symm b.ne b dx xy (degrees_ne dx ds (by decide)) dy
      (degrees_ne dy ds (by decide)) ds
  · exact exclude3456s2 hn c h t x v y s dt f.ne f a.ne' a.symm g.ne g ts
      dx xv xy (degrees_ne dx ds (by decide)) dv yv.symm b.ne b dy
      (degrees_ne dy ds (by decide)) ds

theorem five_t_lows {v t : Fin n} (dv : G.degree v = 5) (a : G.Adj v t)
    (dt : G.degree t = 3) :
    ((G.neighborFinset v).filter (fun w => G.degree w = 4)).card ≤ 2 := by
  by_contra! bad
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp bad
  simp only [mem_filter,mem_neighborFinset] at hx hy hz
  exact exclude53444 hn c h v t x y z dv a.ne a hx.1.ne hx.1 hy.1.ne hy.1 hz.1.ne hz.1
    dt (degrees_ne dt hx.2 (by decide)) (degrees_ne dt hy.2 (by decide))
    (degrees_ne dt hz.2 (by decide)) hx.2 xy xz hy.2 yz hz.2

theorem five_lows {v : Fin n} (dv : G.degree v = 5) :
    ((G.neighborFinset v).filter (fun w => G.degree w = 4)).card ≤ 4 := by
  by_contra! bad
  have size : (G.neighborFinset v).card = 5 := by simpa using dv
  have all := eq_of_subset_of_card_le (filter_subset (fun w => G.degree w = 4)
    (G.neighborFinset v)) (by omega)
  have low (w) (hw : w ∈ G.neighborFinset v) : G.Adj v w ∧ G.degree w = 4 :=
    ⟨(mem_neighborFinset ..).mp hw,(mem_filter.mp (all.symm ▸ hw :
      w ∈ (G.neighborFinset v).filter (fun u => G.degree u = 4))).2⟩
  obtain ⟨a,S,an,e,sz⟩ := card_eq_succ.mp size
  obtain ⟨b,d,f,g,bd,bf,bg,df,dg,fg,rfl⟩ := card_eq_four.mp sz
  simp only [mem_insert,mem_singleton,not_or] at an
  rw [← e] at low
  obtain ⟨ab,ad,af,ag⟩ := an
  obtain ⟨va,da⟩ := low a (by simp)
  obtain ⟨vb,db⟩ := low b (by simp)
  obtain ⟨vd,dd⟩ := low d (by simp)
  obtain ⟨vf,df'⟩ := low f (by simp)
  obtain ⟨vg,dg'⟩ := low g (by simp)
  exact exclude544444 hn c h v a b d f g dv va.ne va vb.ne vb vd.ne vd vf.ne vf vg.ne vg
    da ab ad af ag db bd bf bg dd df dg df' fg dg'

theorem low_lows {v : Fin n} (dv : G.degree v = 4) :
    ((G.neighborFinset v).filter (fun w => G.degree w = 4)).card ≤ 3 := by
  by_contra! bad
  let S := (G.neighborFinset v).filter (fun w => G.degree w = 4)
  have up : S.card ≤ 4 := (card_filter_le ..).trans (by simpa using dv.le)
  obtain ⟨x,y,z,p,xy,xz,xp,yz,yp,zp,e⟩ := card_eq_four.mp (le_antisymm up bad)
  have row (a) (ha : a ∈ ({x,y,z,p} : Finset _)) : G.Adj v a ∧ G.degree a = 4 := by
    rw [← e] at ha
    simpa [S] using ha
  obtain ⟨vx,dx⟩ := row x (by simp)
  obtain ⟨vy,dy⟩ := row y (by simp)
  obtain ⟨vz,dz⟩ := row z (by simp)
  obtain ⟨vp,dp⟩ := row p (by simp)
  exact exclude44444 hn c h v x y z p dv vx.ne vx vy.ne vy vz.ne vz vp.ne vp
    dx xy xz xp dy yz yp dz zp dp

omit hn c h in
private theorem all_other {v y : Fin n} (dv : G.degree v = 4) (a : G.Adj v y)
    (P : Fin n → Prop) [DecidablePred P]
    (hs : 3 ≤ (((G.neighborFinset v).erase y).filter P).card) :
    ∀ w, G.Adj v w → w ≠ y → P w := by
  have eq := eq_of_subset_of_card_le (filter_subset P ((G.neighborFinset v).erase y))
    (by rw [card_erase_of_mem ((mem_neighborFinset ..).mpr a),
        card_neighborFinset_eq_degree,dv]; exact hs)
  intro w e f
  have mem := mem_erase.mpr ⟨f,(mem_neighborFinset ..).mpr e⟩
  rw [← eq] at mem
  exact (mem_filter.mp mem).2

private theorem fourth_ge_four {v y : Fin n} (dv : G.degree v = 4) (a : G.Adj v y)
    (small : ∀ w, G.Adj v w → w ≠ y → G.degree w ≤ 5) : 4 ≤ G.degree y := by
  by_contra! lo
  have lo' := at_least_three (by omega) h.one y
  have dy : G.degree y = 3 := by omega
  obtain ⟨x,z,vx,vz,xz,N⟩ := other_two dy a.symm
  have b : G.Adj y x := by rw [← mem_neighborFinset,N]; simp
  have f : G.Adj y z := by rw [← mem_neighborFinset,N]; simp
  have up := small x (degree_three_triangle (by omega) h.one dy a.symm b vx) b.ne'
  have ge := no_adjacent_three (by omega) c h.one dy b
  have neq : G.degree x ≠ 4 := no_two_four (by omega) h dy a.symm b vx dv
  have six := t_low_five hn c h dy a.symm b f dv (by omega) vz.symm xz.symm
  have := small z (degree_three_triangle (by omega) h.one dy a.symm f vz) f.ne'
  omega

theorem low_three {v y : Fin n} (dv : G.degree v = 4) (a : G.Adj v y)
    (hs : 3 ≤ (((G.neighborFinset v).erase y).filter (fun w => G.degree w = 4)).card) :
    7 ≤ G.degree y := by
  by_contra! bad
  have oth := all_other dv a _ hs
  have ge := fourth_ge_four hn c h dv a (fun w e f => (oth w e f).le.trans (by decide))
  obtain ⟨x,hx,z,hz,p,hp,xz,xp,zp⟩ := two_lt_card.mp hs
  simp only [mem_filter,mem_erase,mem_neighborFinset] at hx hz hp
  rcases (by omega : G.degree y = 4 ∨ G.degree y = 5 ∨ G.degree y = 6) with dy|dy|dy
  · exact exclude44444 hn c h v x z p y dv hx.1.2.ne hx.1.2 hz.1.2.ne hz.1.2 hp.1.2.ne hp.1.2
      a.ne a hx.2 xz xp hx.1.1 hz.2 zp hz.1.1 hp.2 hp.1.1 dy
  · exact exclude44445 hn c h v x z p y dv hx.1.2.ne hx.1.2 hz.1.2.ne hz.1.2 hp.1.2.ne hp.1.2
      a.ne a hx.2 xz xp hx.1.1 hz.2 zp hz.1.1 hp.2 hp.1.1 dy
  · exact exclude44446 hn c h v x z p y dv hx.1.2.ne hx.1.2 hz.1.2.ne hz.1.2 hp.1.2.ne hp.1.2
      a.ne a hx.2 xz xp hx.1.1 hz.2 zp hz.1.1 hp.2 hp.1.1 dy

private def Fan (G : SimpleGraph (Fin n)) (v x y z p : Fin n) : Prop :=
  G.Adj v x ∧ G.Adj v y ∧ G.Adj v z ∧ G.Adj v p ∧
    x ≠ y ∧ x ≠ z ∧ x ≠ p ∧ y ≠ z ∧ y ≠ p ∧ z ≠ p

omit hn c h [DecidableRel G.Adj] in
private theorem Fan.rot {v x y z p : Fin n} (e : Fan G v x y z p) : Fan G v y z x p := by
  obtain ⟨a,b,f,g,xy,xz,xp,yz,yp,zp⟩ := e
  exact ⟨b,f,a,g,yz,xy.symm,yp,xz.symm,zp,xp⟩

private def Touch (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) :=
  G.degree x = 5 ∧ ∃ t, G.Adj x t ∧ G.degree t = 3

private def Weak (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) :=
  G.degree x = 4 ∨ Touch G x

section
variable {v x y z p : Fin n} (dv : G.degree v = 4)
    (dp : G.degree p = 5 ∨ G.degree p = 6)
include dv dp

private theorem one_touch (e : Fan G v x y z p) (dx : G.degree x = 4)
    (dy : G.degree y = 4) (dz : Touch G z) : False := by
  obtain ⟨a,b,f,g,xy,xz,xp,yz,yp,zp⟩ := e
  obtain ⟨dz,t,zt,dt⟩ := dz
  have vx := a.ne
  have vy := b.ne
  rcases dp with dp|dp
  · apply exclude44455s3 hn c h v x y z p t <;> first | assumption | (rintro rfl; omega)
  · apply exclude44456s3 hn c h v x y z p t <;> first | assumption | (rintro rfl; omega)

private theorem two_touch (e : Fan G v x y z p) (dx : G.degree x = 4)
    (dy : Touch G y) (dz : Touch G z) : False := by
  obtain ⟨a,b,f,g,xy,xz,xp,yz,yp,zp⟩ := e
  obtain ⟨dy,t,yt,dt⟩ := dy
  obtain ⟨dz,s,zs,ds⟩ := dz
  have vx := a.ne
  by_cases ts : t = s
  · subst s
    rcases dp with dp|dp
    · apply exclude44555s23 hn c h v x y z p t <;> first | assumption | (rintro rfl; omega)
    · apply exclude44556s23 hn c h v x y z p t <;> first | assumption | (rintro rfl; omega)
  · rcases dp with dp|dp
    · apply exclude44555s2s3 hn c h v x y z p t s <;> first | assumption | (rintro rfl; omega)
    · apply exclude44556s2s3 hn c h v x y z p t s <;> first | assumption | (rintro rfl; omega)

private theorem shared (e : Fan G v x y z p) (dx : G.degree x = 5)
    (dy : G.degree y = 5) (dz : Touch G z) {t : Fin n}
    (dt : G.degree t = 3) (xt : G.Adj x t) (yt : G.Adj y t) : False := by
  obtain ⟨a,b,f,g,xy,xz,xp,yz,yp,zp⟩ := e
  obtain ⟨dz,s,zs,ds⟩ := dz
  by_cases ts : t = s
  · subst s
    rcases dp with dp|dp
    · apply exclude45555s123 hn c h v x y z p t <;> first | assumption | (rintro rfl; omega)
    · apply exclude45556s123 hn c h v x y z p t <;> first | assumption | (rintro rfl; omega)
  · rcases dp with dp|dp
    · apply exclude45555s12s3 hn c h v x y z p t s <;> first | assumption | (rintro rfl; omega)
    · apply exclude45556s12s3 hn c h v x y z p t s <;> first | assumption | (rintro rfl; omega)

private theorem three_touch (e : Fan G v x y z p)
    (hx : Touch G x) (hy : Touch G y) (hz : Touch G z) : False := by
  obtain ⟨dx,t,xt,dt⟩ := hx
  obtain ⟨dy,s,ys,ds⟩ := hy
  obtain ⟨dz,r,zr,dr⟩ := hz
  by_cases ts : t = s
  · subst s
    exact shared hn c h dv dp e dx dy ⟨dz,r,zr,dr⟩ dt xt ys
  by_cases sr : s = r
  · subst r
    exact shared hn c h dv dp e.rot dy dz ⟨dx,t,xt,dt⟩ ds ys zr
  by_cases tr : t = r
  · subst r
    exact shared hn c h dv dp e.rot.rot dz dx ⟨dy,s,ys,ds⟩ dt zr xt
  obtain ⟨a,b,f,g,xy,xz,xp,yz,yp,zp⟩ := e
  rcases dp with dp|dp
  · apply exclude45555s1s2s3 hn c h v x y z p t s r <;> first | assumption | (rintro rfl; omega)
  · apply exclude45556s1s2s3 hn c h v x y z p t s r <;> first | assumption | (rintro rfl; omega)
end

private theorem no_small_fourth {v p : Fin n} (dv : G.degree v = 4) (vp : G.Adj v p)
    (dp : G.degree p = 5 ∨ G.degree p = 6)
    (all : ∀ w, G.Adj v w → w ≠ p → Weak G w) : False := by
  have size : ((G.neighborFinset v).erase p).card = 3 := by
    rw [card_erase_of_mem ((mem_neighborFinset ..).mpr vp),card_neighborFinset_eq_degree,dv]
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp (show 2 < _ from size.ge)
  simp only [mem_erase,mem_neighborFinset] at hx hy hz
  have e : Fan G v x y z p := ⟨hx.2,hy.2,hz.2,vp,xy,xz,hx.1,yz,hy.1,hz.1⟩
  rcases all _ hx.2 hx.1 with dx|dx <;>
    rcases all _ hy.2 hy.1 with dy|dy <;>
      rcases all _ hz.2 hz.1 with dz|dz
  · rcases dp with dp|dp
    · exact exclude44445 hn c h v x y z p dv hx.2.ne hx.2 hy.2.ne hy.2 hz.2.ne hz.2
        vp.ne vp dx xy xz hx.1 dy yz hy.1 dz hz.1 dp
    · exact exclude44446 hn c h v x y z p dv hx.2.ne hx.2 hy.2.ne hy.2 hz.2.ne hz.2
        vp.ne vp dx xy xz hx.1 dy yz hy.1 dz hz.1 dp
  · exact one_touch hn c h dv dp e dx dy dz
  · exact one_touch hn c h dv dp e.rot.rot dz dx dy
  · exact two_touch hn c h dv dp e dx dy dz
  · exact one_touch hn c h dv dp e.rot dy dz dx
  · exact two_touch hn c h dv dp e.rot dy dz dx
  · exact two_touch hn c h dv dp e.rot.rot dz dx dy
  · exact three_touch hn c h dv dp e dx dy dz

theorem low_B0 {v y : Fin n} (dv : G.degree v = 4) (a : G.Adj v y)
    (hs : 3 ≤ (((G.neighborFinset v).erase y).filter (fun w =>
      G.degree w = 4 ∨ (G.degree w = 5 ∧ ∃ t, G.Adj w t ∧ G.degree t = 3))).card) :
    7 ≤ G.degree y := by
  have all : ∀ w, G.Adj v w → w ≠ y → Weak G w :=
    all_other dv a (fun w => G.degree w = 4 ∨ (G.degree w = 5 ∧ ∃ t, G.Adj w t ∧ G.degree t = 3)) hs
  have ge := fourth_ge_four hn c h dv a (by
    intro w e f
    rcases all w e f with d|⟨d,_⟩ <;> omega)
  by_contra! bad
  by_cases dy : G.degree y = 4
  · have weak (w) (e : G.Adj v w) : Weak G w := by
      by_cases eq : w = y
      · exact .inl (eq.symm ▸ dy)
      · exact all w e eq
    have lows (w) (e : G.Adj v w) : G.degree w = 4 := by
      rcases weak w e with d|⟨d,_⟩
      · exact d
      · exact False.elim (no_small_fourth hn c h dv e (.inl d) (fun x b _ => weak x b))
    have eq := filter_true_of_mem (s := G.neighborFinset v) (p := fun x => G.degree x = 4)
      (fun x hx => lows x ((mem_neighborFinset ..).mp hx))
    have le := low_lows hn c h dv
    rw [eq,card_neighborFinset_eq_degree,dv] at le
    omega
  · exact no_small_fourth hn c h dv a (by omega) all

end NineQuarters
