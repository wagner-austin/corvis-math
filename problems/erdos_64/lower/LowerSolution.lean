module

public import problems.erdos_64.lower.LowerStatement


namespace Erdos64.Lower
open Letter
variable {G : Type} [Group G] {s : Letter → G}

abbrev Tape (G : Type) := G → Letter → Multiplicative (ZMod 3)

def shift (G : Type) [Group G] : G →* MulAut (Tape G) where
  toFun x :=
    { toFun := fun f g => f (g * x)
      invFun := fun f g => f (g * x⁻¹)
      left_inv := by intro f; funext g; simp
      right_inv := by intro f; funext g; simp
      map_mul' := by intros; rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    funext g
    exact congrArg f (mul_one g)
  map_mul' x y := by
    apply MulEquiv.ext
    intro f
    funext g
    exact congrArg f (mul_assoc g x y).symm

abbrev Lift (G : Type) [Group G] := SemidirectProduct (Tape G) G (shift G)

noncomputable def flag (x : G) : ZMod 3 := by
  classical
  exact if x = 1 then 1 else 0

noncomputable def lift (s : Letter → G) (i : Letter) : Lift G :=
  ⟨fun g j => Multiplicative.ofAdd
    (if i = j then flag g - flag (g * s i) else 0), s i⟩

instance finiteLetter : Finite Letter :=
  Finite.of_injective (fun i => match i with | a => (0 : Fin 3) | b => 1 | c => 2)
    (by intro i j; cases i <;> cases j <;> decide)

instance finiteMult {α : Type} [Finite α] : Finite (Multiplicative α) :=
  Finite.of_equiv α Multiplicative.ofAdd

instance finiteLift [Finite G] : Finite (Lift G) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

theorem triple (h : Triple s) : Triple (lift s) := by
  refine ⟨fun _ _ e => h.1 (congrArg SemidirectProduct.right e),
    fun i e => h.2.1 i (congrArg SemidirectProduct.right e), ?_⟩
  intro i
  apply SemidirectProduct.ext _ (h.2.2 i)
  funext g j
  change Multiplicative.ofAdd ((if i = j then flag g - flag (g * s i) else 0) +
    (if i = j then flag (g * s i) - flag (g * s i * s i) else 0)) = Multiplicative.ofAdd 0
  split <;> simp [mul_assoc,h.2.2 i]

theorem solvable {n : ℕ} (h : Subgroup.derivedSeries G n = ⊥) :
    Subgroup.derivedSeries (Lift G) (n+1) = ⊥ := by
  have die (x : Lift G) (m : x ∈ Subgroup.derivedSeries (Lift G) n) : x.right = 1 := by
    let p : Lift G →* G := SemidirectProduct.rightHom
    have z := Subgroup.map_derivedSeries_le_derivedSeries p n (Subgroup.mem_map_of_mem p m)
    rw [h] at z
    exact Subgroup.mem_bot.mp z
  rw [Subgroup.derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
  intro x hx y hy
  apply Subgroup.mem_bot.mpr
  apply commutatorElement_eq_one_iff_commute.mpr
  show x * y = y * x
  apply SemidirectProduct.ext <;> simp [die x hx,die y hy,mul_comm]

theorem evalHead (s : Letter → G) (i : Letter) (w : Word) :
    value s (i :: w) = s i * value s w := rfl

theorem evalJoin (s : Letter → G) (p q : Word) :
    value s (p ++ q) = value s p * value s q := by simp [value]

theorem projection (s : Letter → G) (w : Word) :
    (value (lift s) w).right = value s w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [evalHead,evalHead,SemidirectProduct.mul_right,ih]; rfl

noncomputable def flux (s : Letter → G) (x : G) (i : Letter) (w : Word) :=
  Multiplicative.toAdd ((value (lift s) w).left x i)

theorem fluxAdd (s : Letter → G) (x : G) (i : Letter) (p q : Word) :
    flux s x i (p ++ q) = flux s x i p + flux s (x * value s p) i q := by
  unfold flux
  rw [evalJoin, SemidirectProduct.mul_left, projection]; rfl

theorem fluxHead (s : Letter → G) (x : G) (i j : Letter) (w : Word) :
    flux s x i (j :: w) = (if j = i then flag x - flag (x * s j) else 0) +
      flux s (x * s j) i w := rfl

abbrev Bit := Multiplicative (ZMod 2)
abbrev Cube := Bit × Bit × Bit
def bit : Bit := Multiplicative.ofAdd 1
def cube : Letter → Cube
  | a => (bit,1,1)
  | b => (1,bit,1)
  | c => (1,1,bit)

theorem cubeTriple : Triple cube := by
  constructor
  · intro i j
    cases i <;> cases j <;> decide +kernel
  constructor <;> intro i <;> cases i <;> decide +kernel

theorem cubeSolvable : Subgroup.derivedSeries Cube 1 = ⊥ := by
  rw [Subgroup.derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
  intro x _ y _
  exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_commute.mpr (mul_comm x y))

def Girth (s : Letter → G) (g : ℕ) :=
  ∀ w : Word, w ≠ [] → w.IsChain (· ≠ ·) → value s w = 1 → g ≤ w.length

theorem twoStep (h : Triple s) {i j : Letter} (m : i ≠ j) :
    value s [i,j] ≠ 1 := by
  intro e
  have u : s i * s j = 1 := by simpa [value] using e
  exact m (h.1 (mul_right_cancel (u.trans (h.2.2 j).symm)))

theorem cubeGirth : Girth cube 4 := by
  intro w n k e
  match w with
  | [] => contradiction
  | [i] => exact (cubeTriple.2.1 i (by simpa [value] using e)).elim
  | [i,j] => exact (twoStep cubeTriple (List.isChain_cons_cons.mp k).1 e).elim
  | [i,j,r] =>
    have z : value cube [i,j,r] ≠ 1 := by cases i <;> cases j <;> cases r <;> decide +kernel
    contradiction
  | _::_::_::_::_ => simp


def FirstReturn (s : Letter → G) (w : Word) :=
  ∀ u v : Word, w = u ++ v → u ≠ [] → v ≠ [] → value s u ≠ 1

theorem hit (x : G) (e : x ≠ 1) : flag x = 0 := by simp [flag,e]

theorem inward {x : G} {w : Word} (i : Letter) (n : w ≠ [])
    (f : x * value s w = 1)
    (a : ∀ u v : Word, w = u ++ v → v ≠ [] → x * value s u ≠ 1) :
    flux s x i w = if w.getLast? = some i then -1 else 0 := by
  induction w generalizing x with
  | nil => contradiction
  | cons j w ih =>
    have d : x ≠ 1 := by simpa [value] using a [] (j::w) rfl n
    rw [fluxHead]
    rw [evalHead, ← mul_assoc] at f
    have z (u v : Word) (e : w = u ++ v) (m : v ≠ []) :
        x * s j * value s u ≠ 1 := by
      rw [mul_assoc]
      exact a (j::u) v (by rw [e]; rfl) m
    cases w with
    | nil =>
      have t : x * s j = 1 := by simpa [value] using f
      rw [show flux s (x * s j) i [] = 0 from rfl,hit _ d,t]
      simp [flag]
    | cons l w =>
      have y : x * s j ≠ 1 := by simpa [value] using z [] (l::w) rfl (by simp)
      rw [hit _ d, hit _ y, ih (by simp) f z, List.getLast?_cons_cons]
      simp

theorem firstFlux (h : Triple s) {j : Letter} {w : Word} (i : Letter)
    (e : value s (j::w) = 1) (m : FirstReturn s (j::w)) :
    flux s 1 i (j::w) = (if j = i then 1 else 0) +
      if (j::w).getLast? = some i then -1 else 0 := by
  have n : w ≠ [] := by
    intro z
    rw [z] at e
    exact h.2.1 j (by simpa [value] using e)
  rw [fluxHead, one_mul, hit _ (h.2.1 j), inward i n e]
  · cases w with
    | nil => contradiction
    | cons => simp [flag]
  intro u v d t
  exact m (j::u) v (by rw [d]; rfl) (by simp) t

def Cyc (w : Word) := (w ++ w).IsChain (· ≠ ·)

theorem rotate {i : Letter} {w : Word} (h : Cyc (i::w)) : Cyc (w ++ [i]) := by
  have b : ((i::w) ++ (i::w) ++ (i::w)).IsChain (· ≠ ·) := by
    obtain ⟨l,_,a⟩ := List.isChain_append.mp h
    apply List.isChain_append.mpr
    refine ⟨h,l,?_⟩
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    exact a
  exact b.infix ⟨[i],w,by simp⟩

theorem peel (h : Triple s) {i : Letter} {u : Word}
    (e : value s (i :: (u ++ [i])) = 1) : value s u = 1 := by
  rw [evalHead, evalJoin, ← mul_assoc, mul_eq_one_comm, ← mul_assoc,
    show value s [i] = s i by simp [value], h.2.2 i, one_mul] at e
  exact e

theorem firstShort (g : ℕ) (h : Girth s g) {w : Word}
    (r : w.IsChain (· ≠ ·)) (f : value s w = 1) (l : w.length < 2*g) :
    FirstReturn s w := by
  intro u v e a b x
  rw [e] at r f l
  obtain ⟨p,q,_⟩ := List.isChain_append.mp r
  rw [evalJoin,x,one_mul] at f
  have := h u a p x
  have := h v b q f
  rw [List.length_append] at l
  omega

theorem nonzeroFlux (h : Triple s) {i : Letter} {w q : Word}
    (r : Cyc ((i::w) ++ q)) (p : value s (i::w) = 1) (v : value s q = 1)
    (a : FirstReturn s (i::w)) (b : FirstReturn s q) (k : (i::w).getLast? ≠ some i) :
    value (lift s) ((i::w) ++ q) ≠ 1 := by
  intro e
  have z : flux s 1 i ((i::w) ++ q) = 0 := by unfold flux; rw [e]; rfl
  rw [fluxAdd, p, one_mul, firstFlux h i p a, ite_eq_left rfl, ite_eq_right k] at z
  cases q with
  | nil =>
    rw [show flux s 1 i [] = 0 from rfl] at z
    exact (by decide : (1:ZMod 3) + 0 + 0 ≠ 0) z
  | cons j q =>
    have d : (j::q).getLast? ≠ some i := by
      intro f
      exact (List.isChain_append.mp r).2.2 i
        (by rw [List.getLast?_append_of_ne_nil _ (by simp), f]; rfl) i rfl rfl
    rw [firstFlux h i v b, ite_eq_right d] at z
    split at z
    · exact (by decide : (1:ZMod 3) + 0 + (1+0) ≠ 0) z
    exact (by decide : (1:ZMod 3) + 0 + (0+0) ≠ 0) z

theorem longSplit {g : ℕ} (h : Triple s) (a : Girth s g)
    (p q : Word) (n : p ≠ []) (r : Cyc (p ++ q)) (f : value s p = 1)
    (e : value (lift s) (p ++ q) = 1) : 3*g ≤ (p ++ q).length := by
  induction eq : p.length using Nat.strong_induction_on generalizing p q with
  | ind len ih =>
    by_cases m : FirstReturn s p
    · have k := (List.isChain_append.mp r).1
      obtain ⟨u,v,_⟩ := List.isChain_append.mp k
      have size := a _ n u f
      have z : value s q = 1 := by
        have t := projection s (p ++ q)
        rw [e,SemidirectProduct.one_right,evalJoin,f,one_mul] at t
        exact t.symm
      by_cases l : 2*g ≤ q.length
      · rw [List.length_append]; omega
      have d := firstShort g a v z (by omega)
      cases p with
      | nil => contradiction
      | cons i p =>
        by_cases t : (i::p).getLast? = some i
        · cases p with
          | nil => exact (h.2.1 i (by simpa [value] using f)).elim
          | cons j p =>
            rw [List.getLast?_cons_cons] at t
            obtain ⟨w,y⟩ := List.getLast?_eq_some_iff.mp t
            rw [y] at u f
            have non : w ≠ [] := by
              intro o
              rw [o] at u
              exact (List.isChain_cons_cons.mp u).1 rfl
            have rot : Cyc (((j::p) ++ q) ++ [i]) := rotate r
            have liftRot := mul_eq_one_comm.mp ((evalHead (lift s) i ((j::p) ++ q)).symm.trans e)
            have b : value (lift s) (((j::p) ++ q) ++ [i]) = 1 := by
              rw [evalJoin,show value (lift s) [i] = lift s i by simp [value]]; exact liftRot
            rw [y] at rot b ⊢
            simp only [List.append_assoc] at rot b
            have shorter := ih w.length (by rw [← eq,y]; simp) w ([i] ++ (q ++ [i])) non rot (peel h f) b rfl
            simp only [List.length_append,List.length_cons,List.length_nil] at shorter ⊢
            omega
        exact (nonzeroFlux h r f z m d t e).elim
    unfold FirstReturn at m
    simp only [not_forall,ne_eq,not_not] at m
    obtain ⟨u,v,o,x,y,t⟩ := m
    subst p
    rw [List.append_assoc] at r e ⊢
    have := List.length_pos_iff.mpr y
    exact ih u.length (by rw [← eq,List.length_append];omega) u (v ++ q) x r t e rfl

theorem liftGirth {g : ℕ} (h : Triple s) (a : Girth s g) : Girth (lift s) (3*g) := by
  intro w n k e
  induction eq : w.length using Nat.strong_induction_on generalizing w with
  | ind len ih =>
    by_cases d : Cyc w
    · have pr := projection s w
      rw [e, SemidirectProduct.one_right] at pr
      simpa [eq] using longSplit h a w [] n (by simpa) pr.symm (by simpa)
    cases w with
    | nil => contradiction
    | cons i w =>
      have last : (i::w).getLast? = some i := by
        by_contra z
        apply d
        apply k.append k
        intro x hx y hy eq
        have a : i = y := Option.some.inj hy
        subst y
        subst x
        exact z hx
      cases w with
      | nil => exact ((triple h).2.1 i (by simpa [value] using e)).elim
      | cons j w =>
        rw [List.getLast?_cons_cons] at last
        obtain ⟨u,m⟩ := List.getLast?_eq_some_iff.mp last
        rw [m] at k e eq
        have b : u ≠ [] := by
          intro z
          rw [z] at k
          exact (List.isChain_cons_cons.mp k).1 rfl
        have l : u.length < len := by rw [← eq]; simp
        have r : u.IsChain (· ≠ ·) := k.infix ⟨[i],[i],by simp⟩
        exact le_trans (ih _ l u b r (peel (triple h) e) rfl) l.le

theorem visitJoin (s : Letter → G) (x : G) (p q : Word) :
    visits s x (p ++ q) = visits s x p ++ visits s (x * value s p) q := by
  induction p generalizing x with
  | nil => simp [visits,value]
  | cons i p ih => simp only [List.cons_append,visits,ih,evalHead,mul_assoc]

theorem failsChain {w : Word} (m : ¬ w.IsChain (· ≠ ·)) :
    ∃ p q : Word, ∃ i : Letter, w = p ++ i :: i :: q := by
  match w with
  | [] => simp at m
  | [_] => simp at m
  | i :: j :: w =>
    by_cases a : i = j
    · subst j
      exact ⟨[],w,i,rfl⟩
    obtain ⟨p,q,l,e⟩ := failsChain (w := j::w)
      (fun z => m (List.isChain_cons_cons.mpr ⟨a,z⟩))
    exact ⟨i::p,q,l,by rw [List.cons_append, ← e]⟩

theorem reduced (h : Triple s) {w : Word} (l : 2 < w.length)
    (e : value s w = 1) (n : (visits s 1 w).Nodup) : w.IsChain (· ≠ ·) := by
  by_contra f
  obtain ⟨p,q,i,rfl⟩ := failsChain f
  rw [visitJoin,one_mul,visits,visits,mul_assoc,h.2.2 i,mul_one] at n
  obtain ⟨_,d,t⟩ := List.nodup_append.mp n
  cases q with
  | cons j q => exact (List.nodup_cons.mp d).1 (by simp [visits])
  | nil =>
    have m : value s p = 1 := by
      rw [evalJoin,evalHead,evalHead,show value s [] = 1 from rfl,
        mul_one,h.2.2 i,mul_one] at e
      exact e
    apply t 1 _ (value s p) (by simp) m.symm
    cases p with
    | nil => simp at l
    | cons => simp [visits]

end Erdos64.Lower

namespace Erdos64
open Lower

public theorem lower64 : Lower64 := by
  have h := triple (triple cubeTriple)
  have l : Girth (lift (lift cube)) 36 := liftGirth (triple cubeTriple)
    (liftGirth cubeTriple cubeGirth)
  refine ⟨Lift (Lift Cube), inferInstance, inferInstance, lift (lift cube), h,
    solvable (solvable cubeSolvable), fun w n a k e => (l w n k e).not_gt a, ?_⟩
  intro k a b z
  obtain ⟨w,f,e,n⟩ := z
  have lo : 2 < w.length := by
    rw [f]; exact lt_of_lt_of_le (by decide : 2 < (2:ℕ)^2) (Nat.pow_le_pow_right (by decide) a)
  have hi : w.length ≤ 32 := by
    rw [f]; exact Nat.pow_le_pow_right (by decide) (show k ≤ 5 by omega)
  exact (l w (List.length_pos_iff.mp (by omega)) (reduced h lo e n) e).not_gt (by omega)

end Erdos64

