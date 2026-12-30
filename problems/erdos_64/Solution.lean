module

public import Statement

namespace Erdos64

open Letter
open scoped commutatorElement

variable {G H : Type} [Group G] [Group H] {s : Letter → G}

def Inv (s : Letter → G) := ∀ i, s i * s i = 1

theorem evalCons (s : Letter → G) (i : Letter) (u : Word) :
    value s (i :: u) = s i * value s u := rfl

theorem evalAppend (s : Letter → G) (u v : Word) :
    value s (u ++ v) = value s u * value s v := by
  simp [value]

theorem evalReverse (h : Inv s) (w : Word) : value s w.reverse = (value s w)⁻¹ := by
  induction w with
  | nil => simp [value]
  | cons i w ih =>
    rw [List.reverse_cons, evalAppend, ih, evalCons, evalCons, mul_inv_rev]
    have e := inv_eq_of_mul_eq_one_right (h i)
    simp [value, e]

theorem evalMap (s : Letter → G) (r : Letter → Letter) (w : Word) :
    value s (w.map r) = value (s ∘ r) w := by simp [value]

theorem evalHom (s : Letter → G) (f : G →* H) (w : Word) :
    value (f ∘ s) w = f (value s w) := by
  induction w with
  | nil => simp [value]
  | cons i w ih => rw [evalCons, evalCons, ih, map_mul]; rfl

theorem swapOne {u v : Word} : value s (u ++ v) = 1 ↔ value s (v ++ u) = 1 := by
  rw [evalAppend, evalAppend, mul_eq_one_comm]

def loopA : Word := [b,c,a,c,a,b,a,b,c,a,c,a,b,a]
def loopB : Word := [c,a,b,a,b,c,a,c,a,b,a,b,c,a]
def splice : Word := [a,b,c,a,c,a,b,a,c,b,a,c,a,c,b,c]
def cyclePerm : Letter → Letter
  | a => c
  | b => a
  | c => b

theorem spliceOne (h : Inv s) (x : value s loopA = 1)
    (y : value (s ∘ cyclePerm) loopA = 1) : value s splice = 1 := by
  let p : Word := [b,c,a,c,a,b]
  let u : Word := [a,b,c,a,c,a,b,a]
  let v : Word := [c,b,c,a,c,a,b,c]
  have vy : value s (p ++ v) = 1 := by
    rw [← evalMap] at y
    exact (swapOne (s := s) (u := [a,b,c]) (v := [b,c,a,c,a,b,c,b,c,a,c])).mp y
  change value s (p ++ u) = 1 at x
  rw [evalAppend] at x vy
  change value s (u ++ v.reverse) = 1
  rw [evalAppend, evalReverse h, mul_inv_eq_one]
  exact mul_left_cancel (x.trans vy.symm)

abbrev D (G : Type) [Group G] := Subgroup.derivedSeries G 2
abbrev proj (G : Type) [Group G] := QuotientGroup.mk' (D G)

theorem projLoop (h : Inv s) : value (proj G ∘ s) loopA = 1 := by
  let t := proj G ∘ s
  have j (i : Letter) : (s i)⁻¹ = s i := inv_eq_of_mul_eq_one_right (h i)
  have h1 : ⁅s b, s a⁆ ∈ Subgroup.derivedSeries G 1 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h2 : ⁅s a, s c⁆ ∈ Subgroup.derivedSeries G 1 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have e : proj G ⁅⁅s b, s a⁆, ⁅s a, s c⁆⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator h1 h2)
  have r : value t ([b,a,b,c,a,c,a,b,a,b,c,a,c,a]) = 1 := by
    rw [evalHom]
    convert e using 2
    simp only [value, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      commutatorElement_def, mul_inv_rev, j, mul_assoc]
    rw [← mul_assoc (s a) (s a), h, one_mul]
  exact (swapOne (s := t) (u := [b,a]) (v := [b,c,a,c,a,b,a,b,c,a,c,a])).mp r

def push (i : Letter) : Word → Word
  | [] => [i]
  | j :: w => if i = j then w else i :: j :: w

def reduce : Word → Word
  | [] => []
  | i :: w => push i (reduce w)

def trim : ℕ → Word → Word
  | 0, w => w
  | _ + 1, [] => []
  | n + 1, i :: w =>
    if w.getLast? = some i then trim n w.dropLast else i :: w

def clean (w : Word) := trim w.length (reduce w)

theorem evalReduce (h : Inv s) (w : Word) : value s (reduce w) = value s w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [reduce, evalCons s i w, ← ih]
    cases reduce w with
    | nil => rfl
    | cons j v =>
      rw [push]
      split
      · subst j
        rw [evalCons, ← mul_assoc, h, one_mul]
      rfl


theorem trimOne (h : Inv s) (n : ℕ) (w : Word) (e : value s w = 1) :
    value s (trim n w) = 1 := by
  induction n generalizing w with
  | zero => exact e
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons i w =>
      rw [trim]
      split
      · next last =>
        apply ih
        have r := List.dropLast_append_getLast? i (l := w) last
        have e' : value s (i :: (w.dropLast ++ [i])) = 1 := by rw [r]; exact e
        rw [evalCons, evalAppend, ← mul_assoc, mul_eq_one_comm, ← mul_assoc] at e'
        simpa [value, h i] using e'
      exact e

theorem cleanOne (h : Inv s) (w : Word) (e : value s w = 1) :
    value s (clean w) = 1 :=
  trimOne h _ _ ((evalReduce h _).trans e)

def short (w : Word) : Bool := decide (w ≠ [] ∧ w.length ≤ 12 ∧ w.IsChain (· ≠ ·))

def turn (w : Word) (n : ℕ) := w.drop n ++ w.take n

theorem turnOne {w : Word} (e : value s w = 1) (n : ℕ) : value s (turn w n) = 1 := by
  apply swapOne.mpr
  rwa [List.take_append_drop]

def exchange (w : Word) (i : ℕ) :=
  let v := turn w i
  let l := v.take 7
  let r := v.drop 7
  (l ++ l, clean (l.reverse ++ r))

def verify (rules : List Word) (p q : Word) :=
  let w := clean (p.reverse ++ q)
  short w || (List.range w.length).any fun i =>
    let d := exchange w i
    short d.2 && decide (d.1 ∈ rules)

def Sparse (s : Letter → G) :=
  ∀ w : Word, w ≠ [] → w.length ≤ 12 → w.IsChain (· ≠ ·) → value s w ≠ 1

theorem verify_ne (h : Inv s) (g : Sparse s) {rules : List Word}
    (r : ∀ w ∈ rules, value s w = 1) {p q : Word}
    (ok : verify rules p q) : value s p ≠ value s q := by
  intro e
  let w := clean (p.reverse ++ q)
  have he : value s w = 1 := by
    apply cleanOne h
    rw [evalAppend, evalReverse h, e, inv_mul_cancel]
  simp only [verify, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at ok
  rcases ok with o | ⟨i, _, u, v⟩
  · exact (show ∀ z, short z → value s z ≠ 1 from by simpa [short, Sparse] using g) w o he
  let l := (turn w i).take 7
  let t := (turn w i).drop 7
  have hl : value s (l ++ l) = 1 := r _ v
  have ht : value s (l ++ t) = 1 := by
    rw [show l ++ t = turn w i from List.take_append_drop _ _]
    exact turnOne he i
  rw [evalAppend] at ht hl
  have f : value s (clean (l.reverse ++ t)) = 1 := by
    apply cleanOne h
    rw [evalAppend, evalReverse h, mul_left_cancel (hl.trans ht.symm), inv_mul_cancel]
  exact (show ∀ z, short z → value s z ≠ 1 from by simpa [short, Sparse] using g) _ u f

def initial (w : Word) := (List.range w.length).map fun i => w.take i

def rep (w : Word) (i : ℕ) :=
  if i ≤ w.length / 2 then w.take i else (w.drop i).reverse

def shortList (w : Word) := (List.range w.length).map (rep w)

theorem repEval (h : Inv s) {w : Word} (e : value s w = 1) (i : ℕ) :
    value s (rep w i) = value s (w.take i) := by
  unfold rep
  split
  · rfl
  rw [evalReverse h]
  apply inv_eq_of_mul_eq_one_left
  rw [← evalAppend, List.take_append_drop, e]

theorem repList (h : Inv s) {w : Word} (e : value s w = 1) :
    (shortList w).map (value s) = (initial w).map (value s) := by
  simp only [shortList, initial, List.map_map]
  exact List.map_congr_left fun i _ => repEval h e i

def chart := [] :: ((initial loopA).map (c :: ·) ++ (initial loopB).map (b :: ·))

def compressed := [] :: ((shortList loopA).map (c :: ·) ++ (shortList loopB).map (b :: ·))

def swapAB : Letter → Letter
  | a => b
  | b => a
  | c => c

def rules : List Word :=
  [turn loopA.reverse 4, turn loopA 5, turn (loopA.map swapAB).reverse 3,
   turn loopA 3, turn (loopA.map swapAB).reverse 2,
   turn (loopA.map cyclePerm).reverse 5, loopA.reverse]

def validPairs (r ws : List Word) := ws.Pairwise fun p q => verify r p q = true

theorem goodNodes (h : Inv s) (g : Sparse s) {r ws : List Word}
    (l : ∀ w ∈ r, value s w = 1) (ok : validPairs r ws) :
    (ws.map (value s)).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun e => verify_ne h g l e) ok)

set_option maxRecDepth 4096 in
theorem checkedChart : validPairs rules compressed := by
  unfold validPairs
  decide +kernel

def routes (w : Word) (i : ℕ) := [w.take i, (w.drop i).reverse]

theorem checkedSplice : (List.range splice.length).Pairwise fun i j =>
    ((routes splice i).any fun p => (routes splice j).any (verify [] p)) = true := by
  decide +kernel

theorem routeEval (h : Inv s) {w : Word} (e : value s w = 1)
    (i : ℕ) (p : Word) (hp : p ∈ routes w i) : value s p = value s (w.take i) := by
  simp only [routes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rfl
  rw [evalReverse h]
  apply inv_eq_of_mul_eq_one_left
  rw [← evalAppend, List.take_append_drop, e]

theorem startList (s : Letter → G) (x : G) (w : Word) :
    visits s x w = (initial w).map (fun p => x * value s p) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [initial, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.take_zero, List.map_map, visits]
    rw [ih]
    simp [initial, value, mul_assoc, Function.comp_def]

theorem spliceCycle (h : Inv s) (g : Sparse s) (e : value s splice = 1) :
    HasCycle s 16 := by
  refine ⟨splice, rfl, e, ?_⟩
  simp only [startList, one_mul, initial, List.map_map]
  apply List.pairwise_map.mpr
  refine checkedSplice.imp ?_
  intro i j f
  obtain ⟨p, hp, l⟩ := List.any_eq_true.mp f
  obtain ⟨q, hq, z⟩ := List.any_eq_true.mp l
  change value s (splice.take i) ≠ value s (splice.take j)
  rw [← routeEval h e _ _ hp, ← routeEval h e _ _ hq]
  exact verify_ne h g (r := by simp) z

theorem invProj (h : Inv s) : Inv (proj G ∘ s) := by
  intro i
  exact (map_mul (proj G) _ _).symm.trans ((congrArg (proj G) (h i)).trans (map_one _))

theorem invPerm (h : Inv s) (r : Letter → Letter) : Inv (s ∘ r) :=
  fun i => h (r i)

theorem sparseProj (g : Separated s) : Sparse (proj G ∘ s) := by
  intro w n l k
  rw [evalHom]
  exact fun e => g w n l k ((QuotientGroup.eq_one_iff _).mp e)

theorem reverseOne (h : Inv s) {w : Word} (e : value s w = 1) :
    value s w.reverse = 1 := by rw [evalReverse h, e, inv_one]

theorem rulesValid (h : Inv s) :
    ∀ w ∈ rules, value (proj G ∘ s) w = 1 := by
  have other (r : Letter → Letter) : value (proj G ∘ s) (loopA.map r) = 1 := by
    rw [evalMap]
    exact projLoop (invPerm h r)
  have x := projLoop h
  have y := reverseOne (invProj h) x
  have z := reverseOne (invProj h) (other swapAB)
  have v := reverseOne (invProj h) (other cyclePerm)
  intro w hw
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact turnOne y _
  · exact turnOne x _
  · exact turnOne z _
  · exact turnOne x _
  · exact turnOne z _
  · exact turnOne v _
  exact y

theorem loopBOne {s : Letter → G} (e : value s loopA = 1) : value s loopB = 1 :=
  turnOne e 3

theorem chartValid (h : Inv s) (g : Separated s) :
    (chart.map (value (proj G ∘ s))).Nodup := by
  let t := proj G ∘ s
  have ht : Inv t := invProj h
  have shorten (i : Letter) (w : Word) (e : value t w = 1) :
      ((shortList w).map (i :: ·)).map (value t) =
        ((initial w).map (i :: ·)).map (value t) := by
    simpa only [List.map_map, Function.comp_def, evalCons] using
      congrArg (List.map (t i * ·)) (repList ht e)
  have ok := goodNodes (invProj h) (sparseProj g) (rulesValid h) checkedChart
  change (compressed.map (value t)).Nodup at ok
  change (chart.map (value t)).Nodup
  simp only [chart, compressed, List.map_cons, List.map_append,
    shorten c _ (projLoop h), shorten b _ (loopBOne (projLoop h))] at ok ⊢
  exact ok

theorem visitAppend (s : Letter → G) (x : G) (p q : Word) :
    visits s x (p ++ q) = visits s x p ++ visits s (x * value s p) q := by
  induction p generalizing x with
  | nil => simp [visits, value]
  | cons i p ih => simp only [List.cons_append, visits, ih, evalCons, mul_assoc]

theorem visitReverse (h : Inv s) (x : G) (w : Word) :
    visits s (x * value s w) w.reverse ++ [x] =
      (visits s x w ++ [x * value s w]).reverse := by
  induction w generalizing x with
  | nil => simp [visits, value]
  | cons i w ih =>
    rw [List.reverse_cons, visitAppend, evalReverse h, evalCons, ← mul_assoc,
      mul_inv_cancel_right, visits, visits, visits, List.cons_append, List.reverse_cons, ← ih]

inductive Shift where
  | e | l | r | both
deriving DecidableEq

open Shift

abbrev Coord := Shift × Word

def pos (u v : G) : Shift → G
  | e => 1
  | l => u
  | r => v
  | both => u * v

def decode (s : Letter → G) (u v : G) (p : Coord) :=
  pos u v p.1 * value s p.2

def stem (i : Letter) (w : Word) := i :: (w ++ [i])

def interior (i : Letter) (w : Word) (x y : Shift) : List Coord :=
  ((initial w).map fun p => (x, i :: p)) ++ [(y, [i])]

def front (i : Letter) (w : Word) (x y : Shift) : List Coord :=
  (x, []) :: interior i w x y

def back (i : Letter) (w : Word) (x y : Shift) : List Coord :=
  (y, []) :: (interior i w x y).reverse

variable {u v : G} {x y : Shift} {i : Letter} {w : Word}

theorem forward (h : Inv s) (z : pos u v x * value s (stem i w) = pos u v y) :
    visits s (pos u v x) (stem i w) = (front i w x y).map (decode s u v) := by
  have endpt : pos u v x * s i * value s w = pos u v y * s i := by
    rw [← z, stem, evalCons, evalAppend]
    simp only [show value s [i] = s i by simp [value], mul_assoc, h i, mul_one]
  rw [stem, visits, visitAppend, endpt, startList s _ w]
  simp only [front, interior, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, decode, visits, value, List.map_nil, List.prod_nil, mul_one,
    List.prod_cons, mul_assoc]

theorem backward (h : Inv s) (z : pos u v x * value s (stem i w) = pos u v y) :
    visits s (pos u v y) (stem i w).reverse = (back i w x y).map (decode s u v) := by
  have j := visitReverse h (pos u v x) (stem i w)
  rw [z, forward h z, front, List.map_cons, List.cons_append, List.reverse_cons,
    List.reverse_append] at j
  apply List.append_cancel_right (bs := [pos u v x])
  rw [j]
  simp [back, decode, value]

def left := stem c loopA
def right := stem b loopB

def two := front c loopA e l ++ front b loopB l e
def across := front c loopA e l ++ back b loopB e l
def square := front c loopA e l ++ front b loopB l both ++
  back c loopA r both ++ back b loopB e r

def Located (allowed : List Shift) (ps : List Coord) :=
  ps.Nodup ∧ ∀ p ∈ ps, p.1 ∈ allowed ∧ p.2 ∈ chart

theorem twoValid : Located [e, l] two := by unfold Located; decide +kernel
theorem acrossValid : Located [e, l] across := by unfold Located; decide +kernel

set_option maxRecDepth 4096 in
theorem squareValid : Located [e, l, r, both] square := by unfold Located; decide +kernel

theorem distinctCodes (h : Inv s) (g : Separated s)
    (hu : proj G u = 1) (hv : proj G v = 1)
    {allowed : List Shift} {ps : List Coord} (valid : Located allowed ps)
    (ok : (allowed.map (pos u v)).Nodup) :
    (ps.map (decode s u v)).Nodup := by
  have base := chartValid h g
  have project (p : Coord) : proj G (decode s u v p) = value (proj G ∘ s) p.2 := by
    rw [decode, map_mul, evalHom]
    have a : proj G (pos u v p.1) = 1 := by
      cases p.1
      · exact map_one _
      · exact hu
      · exact hv
      · rw [pos, map_mul, hu, hv, one_mul]
    rw [a, one_mul]
  apply (List.nodup_map_iff_inj_on valid.1).mpr
  intro p hp q hq eq
  obtain ⟨px, pw⟩ := valid.2 p hp
  obtain ⟨qx, qw⟩ := valid.2 q hq
  have z := congrArg (proj G) eq
  rw [project, project] at z
  have a := (List.nodup_map_iff_inj_on (base.of_map _)).mp base _ pw _ qw z
  rw [decode, decode, a] at eq
  exact Prod.ext ((List.nodup_map_iff_inj_on (ok.of_map _)).mp ok _ px _ qx
    (mul_right_cancel eq)) a

theorem stemOne (h : Inv s) : value s (stem i w) = 1 ↔ value s w = 1 := by
  rw [stem, evalCons, evalAppend, ← mul_assoc, mul_eq_one_comm, ← mul_assoc]
  simp [value, h i]

theorem projected (h : Inv s) : proj G (value s left) = 1 ∧ proj G (value s right) = 1 := by
  rw [← evalHom, ← evalHom, left, right, stemOne (invProj h), stemOne (invProj h)]
  exact ⟨projLoop h, loopBOne (projLoop h)⟩

theorem nonzero (h : Inv s) (n : value s loopA ≠ 1) :
    value s left ≠ 1 ∧ value s right ≠ 1 := by
  rw [left, right, Ne, Ne, stemOne h, stemOne h]
  refine ⟨n, fun e => n ?_⟩
  exact (swapOne (s := s) (u := [c,a,b,a,b,c,a,c,a,b,a]) (v := [b,c,a])).mp e

theorem commuteD (g : Subgroup.derivedSeries G 3 = ⊥)
    (hu : proj G u = 1) (hv : proj G v = 1) : Commute u v := by
  apply commutatorElement_eq_one_iff_commute.mp
  apply Subgroup.mem_bot.mp
  rw [← g]
  exact Subgroup.commutator_mem_commutator
    ((QuotientGroup.eq_one_iff _).mp hu) ((QuotientGroup.eq_one_iff _).mp hv)

theorem join (h : Inv s) (g : Separated s) (d : Subgroup.derivedSeries G 3 = ⊥)
    (n : value s loopA ≠ 1) : HasCycle s 32 ∨ HasCycle s 64 := by
  let u := value s left
  let v := value s right
  obtain ⟨hu, hv⟩ := projected h
  obtain ⟨nu, nv⟩ := nonzero h n
  have start : pos u v e * value s (stem c loopA) = pos u v l := one_mul _
  have first : visits s 1 left = (front c loopA e l).map (decode s u v) := forward h start
  have pair : ([e, l].map (pos u v)).Nodup := by simp [pos, Ne.symm nu, u]
  by_cases end1 : u * v = 1
  · have nextStep : pos u v l * value s (stem b loopB) = pos u v e := end1
    have second : visits s u right = (front b loopB l e).map (decode s u v) :=
      forward h nextStep
    left
    refine ⟨left ++ right, rfl, (evalAppend _ _ _).trans end1, ?_⟩
    rw [visitAppend, one_mul, first, second, ← List.map_append]
    exact distinctCodes h g hu hv twoValid pair
  by_cases end2 : u = v
  · have nextStep : pos u v e * value s (stem b loopB) = pos u v l :=
      (one_mul v).trans end2.symm
    have second : visits s u right.reverse = (back b loopB e l).map (decode s u v) :=
      backward h nextStep
    left
    refine ⟨left ++ right.reverse, rfl, ?_, ?_⟩
    · rw [evalAppend, evalReverse h, mul_inv_eq_one]; exact end2
    rw [visitAppend, one_mul, first, second, ← List.map_append]
    exact distinctCodes h g hu hv acrossValid pair
  have comm : Commute u v := commuteD d hu hv
  have second : visits s u right = (front b loopB l both).map (decode s u v) :=
    forward h (show pos u v l * value s (stem b loopB) = pos u v both from rfl)
  have third : visits s (u * v) left.reverse = (back c loopA r both).map (decode s u v) :=
    backward h (show pos u v r * value s (stem c loopA) = pos u v both from comm.eq.symm)
  have fourth : visits s v right.reverse = (back b loopB e r).map (decode s u v) :=
    backward h (show pos u v e * value s (stem b loopB) = pos u v r from one_mul _)
  right
  refine ⟨left ++ right ++ left.reverse ++ right.reverse, rfl, ?_, ?_⟩
  · simp only [evalAppend, evalReverse h]
    exact (congrArg (· * v⁻¹) comm.mul_inv_cancel).trans (mul_inv_cancel _)
  rw [visitAppend, visitAppend, visitAppend, one_mul, one_mul, one_mul,
    evalAppend, evalAppend, evalAppend, evalReverse h, comm.mul_inv_cancel,
    first, second, third, fourth, ← List.map_append, ← List.map_append, ← List.map_append]
  apply distinctCodes h g hu hv squareValid
  change [1,u,v,u*v].Nodup
  simp [Ne.symm nu, Ne.symm nv, Ne.symm end1, end2, u, v]
  exact ⟨nv, nu⟩

theorem permCycle (r : Letter → Letter) {n : ℕ} (f : HasCycle (s ∘ r) n) :
    HasCycle s n := by
  obtain ⟨w, l, e, d⟩ := f
  have perm (v : Word) (z : G) : visits s z (v.map r) = visits (s ∘ r) z v := by
    induction v generalizing z with
    | nil => rfl
    | cons i v ih => rw [List.map_cons, visits, visits, ih]; rfl
  exact ⟨w.map r, by rwa [List.length_map], (evalMap s r w).trans e, by rwa [perm]⟩

theorem permSep (r : Letter → Letter) (inj : Function.Injective r) (g : Separated s) :
    Separated (s ∘ r) := by
  intro w n l k
  rw [← evalMap]
  apply g _ (by simpa using n) (by simpa using l)
  rw [List.isChain_map]
  exact k.imp (fun _ _ e h => e (inj h))

public theorem large_girth : LargeGirth := by
  intro G _ s t d g
  have h : Inv s := t.2.2
  by_cases x : value s loopA = 1
  · by_cases y : value (s ∘ cyclePerm) loopA = 1
    · have small : Sparse s := by
        intro w n l k e
        apply g w n l k
        rw [e]
        exact Subgroup.one_mem _
      exact .inl (spliceCycle h small (spliceOne h x y))
    have inj : Function.Injective cyclePerm := by
      intro i j
      cases i <;> cases j <;> simp [cyclePerm]
    exact .inr ((join (invPerm h cyclePerm) (permSep _ inj g) d y).imp
      (permCycle cyclePerm) (permCycle cyclePerm))
  exact .inr (join h g d x)

end Erdos64
