module

public import problems.erdos_64.Statement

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

namespace Erdos64
open Letter
variable {G : Type} [Group G] {s : Letter → G}

def Counter (s : Letter → G) :=
  Triple s ∧ Subgroup.derivedSeries G 3 = ⊥ ∧
  ∀ k : ℕ, 2 ≤ k → k ≤ 6 → ¬ HasCycle s (2 ^ k)

def Ring (w : Word) := (w ++ w).IsChain (· ≠ ·)

def Simple (s : Letter → G) (w : Word) :=
  w ≠ [] ∧ value s w = 1 ∧ (visits s 1 w).Nodup

theorem earlier (s : Letter → G) (x y : G) (w : Word) (h : y ∈ visits s x w) :
    ∃ p q : Word, w = p ++ q ∧ q ≠ [] ∧ x * value s p = y := by
  induction w generalizing x with
  | nil => simp [visits] at h
  | cons i w ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[], _, rfl, List.cons_ne_nil _ _, by simp [value]⟩
    obtain ⟨p, q, rfl, n, e⟩ := ih _ h
    exact ⟨i :: p, q, rfl, n, by rw [evalCons, ← mul_assoc, e]⟩

theorem repeatGap (s : Letter → G) (x : G) (w : Word)
    (h : ¬ (visits s x w).Nodup) :
    ∃ p q r : Word, w = p ++ q ++ r ∧ q ≠ [] ∧ r ≠ [] ∧ value s q = 1 := by
  induction w generalizing x with
  | nil => simp [visits] at h
  | cons i w ih =>
    rw [visits, List.nodup_cons, not_and_or, not_not] at h
    rcases h with h | h
    · obtain ⟨p, q, rfl, n, e⟩ := earlier _ _ _ _ h
      exact ⟨[], i :: p, q, rfl, List.cons_ne_nil _ _, n, by
        rw [evalCons]; exact mul_left_cancel (show x * (s i * value s p) = x * 1 by
          rw [← mul_assoc, e, mul_one])⟩
    obtain ⟨p, q, r, e, m, n, f⟩ := ih _ h
    exact ⟨i :: p, q, r, by rw [e]; rfl, m, n, f⟩

theorem inside (s : Letter → G) (w : Word) (n : w ≠ []) (e : value s w = 1) :
    ∃ p : Word, List.IsInfix p w ∧ Simple s p := by
  by_cases d : (visits s 1 w).Nodup
  · exact ⟨w, ⟨[], [], by simp⟩, n, e, d⟩
  obtain ⟨p, q, r, rfl, m, b, f⟩ := repeatGap s _ _ d
  have hr : 0 < r.length := List.length_pos_iff.mpr b
  have lt : q.length < (p ++ q ++ r).length := by simp only [List.length_append]; omega
  obtain ⟨v, a, c⟩ := inside s q m f
  exact ⟨v, a.trans ⟨p, r, by simp⟩, c⟩
termination_by w.length

theorem shortGap {w : Word} (e : value s w = 1) (d : ¬ (visits s 1 w).Nodup) :
    ∃ t : Word, List.IsInfix t (w ++ w) ∧ 2 * t.length ≤ w.length ∧ Simple s t := by
  obtain ⟨p, q, r, rfl, m, n, f⟩ := repeatGap s _ _ d
  by_cases b : 2 * q.length ≤ (p ++ q ++ r).length
  · obtain ⟨t, h, l⟩ := inside s q m f
    have := h.length_le
    exact ⟨t, h.trans ⟨p, r ++ (p ++ q ++ r), by simp⟩, by omega, l⟩
  rw [evalAppend, evalAppend, f, mul_one] at e
  have z : value s (r ++ p) = 1 := by rw [evalAppend, mul_eq_one_comm]; exact e
  obtain ⟨t, h, l⟩ := inside s (r ++ p) (by simp [n]) z
  have a := h.length_le
  simp only [List.length_append] at b a
  exact ⟨t, h.trans ⟨p ++ q, q ++ r, by simp⟩, by simp only [List.length_append]; omega, l⟩

theorem Simple.ring (h : Triple s) {w : Word} (z : Simple s w)
    (k : w.IsChain (· ≠ ·)) : Ring w := by
  obtain ⟨n, e, d⟩ := z
  apply List.isChain_append.mpr
  refine ⟨k, k, ?_⟩
  intro x hx y hy eq
  subst y
  cases w with
  | nil => contradiction
  | cons i t =>
    have he : i = x := Option.some.inj hy
    subst x
    cases t with
    | nil =>
      have m : s i = 1 := by simpa [value] using e
      exact h.2.1 i m
    | cons j v =>
      rw [List.getLast?_cons_cons] at hx
      obtain ⟨u, a⟩ := List.getLast?_eq_some_iff.mp hx
      have b : u ≠ [] := by
        intro l
        rw [l] at a
        have : j = i := (List.cons.inj a).1
        exact (List.isChain_cons_cons.mp k).1 this.symm
      rw [a] at d e
      rw [evalCons, evalAppend, ← mul_assoc] at e
      have f : s i * value s u = s i := by
        apply mul_right_cancel (b := s i)
        simpa [value, h.2.2 i] using e
      rw [visits, one_mul, visitAppend, f, visits, visits, List.nodup_cons] at d
      have g := (List.nodup_append.mp d.2).2.2
      apply g (s i) _ (s i) (by simp) rfl
      cases u with
      | nil => contradiction
      | cons => simp [visits]

def segments (w : Word) := (w ++ w).tails.flatMap List.inits

theorem mem_segments {w t : Word} (a : List.IsInfix t (w ++ w)) :
    t ∈ segments w := by
  obtain ⟨v, p, q⟩ := List.infix_iff_prefix_suffix.mp a
  exact List.mem_flatMap.mpr ⟨v, (List.mem_tails _ _).mpr q, (List.mem_inits _ _).mpr p⟩

theorem obstruction (h : Counter s) {w : Word} {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ 6)
    (size : w.length = 2 ^ k) (red : Ring w) (e : value s w = 1) :
    ∃ t ∈ segments w, 2 * t.length ≤ w.length ∧ Ring t ∧ Simple s t := by
  have d : ¬ (visits s 1 w).Nodup := fun a => h.2.2 k lo hi ⟨w, size, e, a⟩
  obtain ⟨t, f, b, a⟩ := shortGap e d
  exact ⟨t, mem_segments f, b, a.ring h.1 (List.IsChain.infix red f), a⟩

theorem Counter.perm (h : Counter s) (p : Letter → Letter) (inj : Function.Injective p) :
    Counter (s ∘ p) :=
  ⟨⟨h.1.1.comp inj, fun i => h.1.2.1 (p i), invPerm h.1.2.2 p⟩, h.2.1,
    fun k a b f => h.2.2 k a b (permCycle p f)⟩

theorem shortSimple (h : Triple s) {w : Word} (t : Simple s w) (r : Ring w) :
    3 ≤ w.length := by
  obtain ⟨n, e, _⟩ := t
  have k := (List.isChain_append.mp r).1
  match w with
  | [] => contradiction
  | [i] => exact (h.2.1 i (by simpa [value] using e)).elim
  | [i,j] =>
    have m : s i * s j = 1 := by simpa [value] using e
    have a := h.1 (mul_right_cancel (m.trans (h.2.2 j).symm))
    exact ((List.isChain_cons_cons.mp k).1 a).elim
  | _ :: _ :: _ :: _ => simp

theorem noFour (h : Counter s) {w : Word} (n : w.length = 4) (r : Ring w) :
    value s w ≠ 1 := by
  intro e
  obtain ⟨u, _, a, b, d⟩ := obstruction h (k := 2) le_rfl (by decide) n r e
  have := shortSimple h.1 d b
  omega

def rots (w : Word) := (List.range w.length).map (turn w)

theorem rotOne (h : ∀ i, s i * s i = 1) {w z : Word}
    (e : value s z = 1) (m : z ∈ rots w ++ rots w.reverse) : value s w = 1 := by
  have aux (u : Word) (hz : z ∈ rots u) : value s u = 1 := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    have a := swapOne.mp e
    rwa [List.take_append_drop] at a
  rcases List.mem_append.mp m with m | m
  · exact aux w m
  have a := aux w.reverse m
  rwa [evalReverse h, inv_eq_one] at a

def rename (i j k : Letter) : Letter → Letter
  | a => i
  | b => j
  | c => k

def perms :=
  [rename a b c, rename a c b, rename b a c, rename b c a, rename c a b, rename c b a]

theorem permInj {p : Letter → Letter} (hp : p ∈ perms) : Function.Injective p := by
  simp only [perms, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro i j <;> cases i <;> cases j <;> simp [rename]

def orbit (w : Word) := perms.flatMap fun p => rots (w.map p) ++ rots (w.map p).reverse

theorem orbitOne (h : Inv s) {w z : Word} (e : value s z = 1) (m : z ∈ orbit w) :
    ∃ p ∈ perms, value (s ∘ p) w = 1 := by
  obtain ⟨p, hp, x⟩ := List.mem_flatMap.mp m
  exact ⟨p, hp, (evalMap s p w).symm.trans (rotOne h e x)⟩

def words : ℕ → List Word
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => [a :: w, b :: w, c :: w]

theorem listed (w : Word) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons i w ih =>
    rw [List.length_cons, words]
    exact List.mem_flatMap.mpr ⟨w, ih, by cases i <;> simp⟩

def rings (n : ℕ) := (words n).filter fun w => decide ((w ++ w).IsChain (· ≠ ·))

theorem classify {w : Word} {n : ℕ} {cs : List Word} (r : Ring w) (l : w.length = n)
    (rule : ∀ z ∈ rings n, z ∈ cs.flatMap orbit) :
    ∃ t ∈ cs, w ∈ orbit t := by
  have a := listed w
  rw [l] at a
  exact List.mem_flatMap.mp (rule w (List.mem_filter.mpr ⟨a, decide_eq_true r⟩))

theorem types3 : ∀ z ∈ rings 3, z ∈ ([[a,b,c]] : List Word).flatMap orbit := by
  decide +kernel

theorem types4 : ∀ z ∈ rings 4, z ∈ ([[a,b,a,b],[a,b,a,c]] : List Word).flatMap orbit := by
  decide +kernel

theorem types5 : ∀ z ∈ rings 5, z ∈ ([[a,b,a,b,c]] : List Word).flatMap orbit := by
  decide +kernel

def six : List Word := [[a,b,a,b,a,b],[a,b,a,b,a,c],[a,b,a,c,b,c],[a,b,c,a,b,c]]
def seven : List Word := [[a,b,a,b,a,b,c],[a,b,a,b,c,a,c],[a,b,a,c,a,b,c]]

set_option maxRecDepth 4096 in
theorem types6 : ∀ z ∈ rings 6, z ∈ six.flatMap orbit := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem types7 : ∀ z ∈ rings 7, z ∈ seven.flatMap orbit := by
  decide +kernel

theorem squareFour (h : Counter s) (i j : Letter) (n : i ≠ j) :
    s i * s j * (s i * s j) ≠ 1 := by
  have r : Ring [i,j,i,j] := by simp [Ring, List.isChain_cons_cons, n, Ne.symm n]
  simpa only [value, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc] using noFour h (w := [i,j,i,j]) rfl r

theorem noThree (h : Counter s) {w : Word} (n : w.length = 3) (r : Ring w) :
    value s w ≠ 1 := by
  intro e
  obtain ⟨u, hu, o⟩ := classify r n types3
  obtain rfl := List.mem_singleton.mp hu
  obtain ⟨p, hp, f⟩ := orbitOne h.1.2.2 e o
  have h' := h.perm p (permInj hp)
  let t := s ∘ p
  have z : t a * t b = t c := by
    have y : t a * t b * t c = 1 := by simpa [value, t, mul_assoc] using f
    exact mul_right_cancel (y.trans (h'.1.2.2 c).symm)
  apply squareFour h' a b (by decide)
  rw [z, h'.1.2.2 c]

theorem noEight (h : Counter s) {w : Word} (n : w.length = 8) (r : Ring w) :
    value s w ≠ 1 := by
  intro e
  obtain ⟨u, _, a, b, d⟩ := obstruction h (k := 3) (by decide) (by decide) n r e
  have := shortSimple h.1 d b
  rcases show u.length = 3 ∨ u.length = 4 by omega with x | x
  · exact noThree h x b d.2.1
  exact noFour h x b d.2.1

theorem oct (h : Counter s) (i j : Letter) (n : i ≠ j) :
    (s i * s j) ^ 4 ≠ 1 := by
  have r : Ring [i,j,i,j,i,j,i,j] := by simp [Ring, List.isChain_cons_cons, n, Ne.symm n]
  simpa only [value, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc, pow_succ, pow_zero, one_mul] using noEight h rfl r

theorem invLetter (h : Inv s) (i : Letter) : (s i)⁻¹ = s i :=
  inv_eq_of_mul_eq_one_right (h i)

theorem double (h : Inv s) (i : Letter) (g : G) : s i * (s i * g) = g := by
  rw [← mul_assoc, h i, one_mul]

theorem splitAtOne (h : Inv s) {u v : Word} (e : value s (u ++ v) = 1) :
    value s u = value s v.reverse := by
  rw [evalAppend] at e
  rw [evalReverse h]
  exact eq_inv_of_mul_eq_one_left e

theorem commPair (h : Inv s) {i j : Letter} (f : Commute (s i) (s j)) :
    s i * s j * (s i * s j) = 1 := by
  rw [f.symm.mul_mul_mul_comm, h, h, one_mul]


end Erdos64

namespace Erdos64
open Letter
variable {G : Type} [Group G] {s : Letter → G}

instance ringDec (w : Word) : Decidable (Ring w) := inferInstanceAs (Decidable ((w ++ w).IsChain (· ≠ ·)))

theorem glue (h : Inv s) {u v : Word} (x : value s u = 1) (i : ℕ)
    (y : value s v = 1) (j : ℕ) : value s (clean (turn u i ++ turn v j)) = 1 := by
  apply cleanOne h
  rw [evalAppend, turnOne x, turnOne y, one_mul]

theorem noFive (h : Counter s) {w : Word} (n : w.length = 5) (r : Ring w) :
    value s w ≠ 1 := by
  intro e
  obtain ⟨u, hu, o⟩ := classify r n types5
  obtain rfl := List.mem_singleton.mp hu
  obtain ⟨p, hp, f⟩ := orbitOne h.1.2.2 e o
  have t := h.perm p (permInj hp)
  exact noEight t (w := [b,a,b,c,b,a,b,c]) rfl (by decide) (glue t.1.2.2 f 0 f 1)

theorem noSeven (h : Counter s) {w : Word} (n : w.length = 7) (r : Ring w) :
    value s w ≠ 1 := by
  intro e
  obtain ⟨u, hu, o⟩ := classify r n types7
  obtain ⟨p, hp, f⟩ := orbitOne h.1.2.2 e o
  have t := h.perm p (permInj hp)
  simp only [seven, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl
  · exact noEight t (w := [b,a,b,c,b,a,b,c]) rfl (by decide) (glue t.1.2.2 f 0 f 3)
  · exact noEight t (w := [b,c,a,c,b,c,a,c]) rfl (by decide) (glue t.1.2.2 f 0 f 3)
  exact noFour t (w := [a,b,a,b]) rfl (by decide) (glue t.1.2.2 f 0 f 3)

theorem noTail (h : Counter s) : value s [a,b,a,b,a,c] ≠ 1 := by
  intro e
  have f : value s [b,a,c,b,a,c] = 1 := glue h.1.2.2 e 0 e 3
  exact noEight h (w := [c,b,a,c,a,c,a,b]) rfl (by decide) (glue h.1.2.2 f 0 e 4)

def cuts (w : Word) (n : ℕ) :=
  ((List.range (2 * w.length)).map fun i => ((w ++ w).drop i).take n).filter
    fun t => decide (t.length = n ∧ Ring t)

theorem inCuts {w t : Word} {n : ℕ} (m : t ∈ segments w) (p : 0 < n)
    (l : t.length = n) (r : Ring t) : t ∈ cuts w n := by
  obtain ⟨u, a, b⟩ := List.mem_flatMap.mp m
  obtain ⟨q, e⟩ := (List.mem_tails _ _).mp a
  have g := (List.mem_inits _ _).mp b
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q.length, List.mem_range.mpr ?_, ?_⟩,
    decide_eq_true ⟨l,r⟩⟩
  · have := g.length_le
    have f := congrArg List.length e
    simp only [List.length_append] at f
    omega
  rw [← e, List.drop_left, ← l]
  exact (List.prefix_iff_eq_take.mp g).symm

theorem smallCycle (h : Counter s) {w : Word} (t : Simple s w) (r : Ring w)
    (l : w.length ≤ 8) : w.length = 6 := by
  have := shortSimple h.1 t r
  have e := t.2.1
  have n3 : w.length ≠ 3 := fun k => noThree h k r e
  have n4 : w.length ≠ 4 := fun k => noFour h k r e
  have n5 : w.length ≠ 5 := fun k => noFive h k r e
  have n7 : w.length ≠ 7 := fun k => noSeven h k r e
  have n8 : w.length ≠ 8 := fun k => noEight h k r e
  omega

theorem sixCut (h : Counter s) {w : Word} (l : w.length = 16) (r : Ring w)
    (e : value s w = 1) : ∃ t ∈ cuts w 6, value s t = 1 := by
  obtain ⟨t,m,b,k,d⟩ := obstruction h (k := 4) (by decide) (by decide) l r e
  exact ⟨t, inCuts m (by decide) (smallCycle h d k (by omega)) k, d.2.1⟩

def hexagon : Word := [a,b,c,a,b,c]
def necklace : Word := [a,b,a,c,b,c]
def wind : Word := [a,b,a,b,a,b]
def tail6 : Word := [a,b,a,b,a,c]

theorem hexPerm (h : Inv s) (f : value s hexagon = 1) {p : Letter → Letter}
    (hp : p ∈ perms) : value (s ∘ p) hexagon = 1 := by
  rw [← evalMap]
  have z : ∀ q ∈ perms, hexagon ∈ rots (hexagon.map q) ++
    rots (hexagon.map q).reverse := by decide +kernel
  exact rotOne h f (z p hp)

theorem noHex (h : Counter s) : value s hexagon ≠ 1 := by
  intro e
  let w : Word := [a,c,a,b,c,b,c,a,b,a,b,a,b,c,a,b]
  have x : value s [b,c,a,b,c,b,c,a,b,c] = 1 := glue h.1.2.2 e 0 e 1
  have y : value s [c,a,b,c,b,c,a,b,a,b,c,a] = 1 := glue h.1.2.2 x 0 e 2
  have z : value s w = 1 := glue h.1.2.2 y 10 e 0
  obtain ⟨u,hu,f⟩ := sixCut h rfl (by unfold w; decide) z
  have k : ∀ t ∈ cuts w 6, t ∈ orbit wind ∨ t ∈ orbit tail6 ∨ t ∈ orbit necklace := by
    unfold w
    decide +kernel
  rcases k u hu with a1 | a2 | a3
  · obtain ⟨p,hp,g⟩ := orbitOne h.1.2.2 f a1
    have t := h.perm p (permInj hp)
    exact noEight t (w := [b,a,b,a,c,a,b,c]) rfl (by decide)
      (glue t.1.2.2 g 0 (hexPerm h.1.2.2 e hp) 1)
  · obtain ⟨p,hp,g⟩ := orbitOne h.1.2.2 f a2
    exact noTail (h.perm p (permInj hp)) g
  obtain ⟨p,hp,g⟩ := orbitOne h.1.2.2 f a3
  have t := h.perm p (permInj hp)
  exact noFour t (w := [a,c,a,c]) rfl (by decide)
    (glue t.1.2.2 g 0 (reverseOne t.1.2.2 (hexPerm h.1.2.2 e hp)) 0)

def otherNeck : Word := [a,b,c,b,a,c]

theorem noNeck (h : Counter s) : value s necklace ≠ 1 := by
  intro e
  let w : Word := [b,c,b,a,c,b,a,b,a,c,a,b,c,a,b,a]
  have x : value s [b,a,c,b,c,b,a,c,b,c] = 1 := glue h.1.2.2 e 0 e 1
  have y : value s [a,c,b,c,b,a,c,b,a,b,a,c] = 1 := glue h.1.2.2 x 0 e 5
  have z : value s w = 1 := glue h.1.2.2 y 1 e 4
  obtain ⟨u,hu,f⟩ := sixCut h rfl (by unfold w; decide) z
  have k : ∀ t ∈ cuts w 6, t ∈ orbit hexagon ∨ t ∈ orbit tail6 ∨
      t ∈ rots otherNeck ++ rots otherNeck.reverse := by
    unfold w
    decide +kernel
  rcases k u hu with a1 | a2 | a3
  · obtain ⟨p,hp,g⟩ := orbitOne h.1.2.2 f a1
    exact noHex (h.perm p (permInj hp)) g
  · obtain ⟨p,hp,g⟩ := orbitOne h.1.2.2 f a2
    exact noTail (h.perm p (permInj hp)) g
  exact noEight h (w := [a,b,a,c,a,c,a,b]) rfl (by decide)
    (glue h.1.2.2 e 0 (rotOne h.1.2.2 f a3) 2)


theorem onlyWind (h : Counter s) {t : Word} (l : t.length = 6) (r : Ring t)
    (e : value s t = 1) : t ∈ orbit wind := by
  obtain ⟨u,hu,o⟩ := classify r l types6
  obtain ⟨p,hp,f⟩ := orbitOne h.1.2.2 e o
  have z := h.perm p (permInj hp)
  simp only [six, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact o
  · exact (noTail z f).elim
  · exact (noNeck z f).elim
  exact (noHex z f).elim

def risks (w : Word) := (cuts w 6).filter fun t => decide (t ∈ orbit wind)

theorem no16 (h : Counter s) {w : Word} (l : w.length = 16) (r : Ring w)
    (d : risks w = []) : value s w ≠ 1 := by
  intro e
  obtain ⟨t,ht,f⟩ := sixCut h l r e
  have k := of_decide_eq_true (List.mem_filter.mp ht).2
  have m : t ∈ risks w := List.mem_filter.mpr ⟨ht, decide_eq_true (onlyWind h k.1 k.2 f)⟩
  rw [d] at m
  contradiction

theorem noSplice (h : Counter s) : value s splice ≠ 1 :=
  no16 h rfl (by decide) (by decide +kernel)

def stays (w : Word) : List Word :=
  risks w ++ [9,10,11,12,13,14,15].flatMap (cuts w)

theorem blocks32 (h : Counter s) {w : Word} (l : w.length = 32) (r : Ring w)
    (e : value s w = 1) : ∃ t ∈ stays w, value s t = 1 := by
  obtain ⟨t,m,b,k,d⟩ := obstruction h (k := 5) (by decide) (by decide) l r e
  refine ⟨t, List.mem_append.mpr ?_, d.2.1⟩
  by_cases short : t.length ≤ 8
  · left
    have a := smallCycle h d k short
    exact List.mem_filter.mpr ⟨inCuts m (by decide) a k,
      decide_eq_true (onlyWind h a k d.2.1)⟩
  right
  have neq : t.length ≠ 16 := fun z => h.2.2 4 (by decide) (by decide) ⟨t,z,d.2⟩
  exact List.mem_flatMap.mpr ⟨t.length, by simp; omega, inCuts m (by omega) rfl k⟩


end Erdos64

namespace Erdos64
open Letter
variable {G : Type} [Group G] {s : Letter → G}

abbrev down (s : Letter → G) := proj G ∘ s

def delta (p q : Word) := p ++ q.reverse
def towards (p q r : Word) := delta p q ++ delta r p ++ delta q r
def around (b q : Word) := b ++ q ++ b.reverse
def bracket (p q : Word) := p ++ q ++ p.reverse ++ q.reverse

theorem inD {w : Word} (x : value (down s) w = 1) :
    proj G (value s w) = 1 := (evalHom s _ _).symm.trans x

theorem evalDelta (h : Inv s) (p q : Word) :
    value s (delta p q) = value s p * (value s q)⁻¹ := by
  rw [delta, evalAppend, evalReverse h]

theorem deltaOne (h : Inv s) {p q : Word} :
    value s (delta p q) = 1 ↔ value s p = value s q := by
  rw [evalDelta h, mul_inv_eq_one]

theorem aroundOne (h : Inv s) {p q : Word} :
    value s (around p q) = 1 ↔ value s q = 1 := by
  rw [around, evalAppend, evalAppend, evalReverse h, mul_inv_eq_one,
    mul_eq_left]

theorem thetaOne (h : Counter s) {p q r : Word} (f : value (down s) (delta p q) = 1)
    (g : value (down s) (delta p r) = 1) : value s (towards p q r) = 1 := by
  have j := invProj h.1.2.2
  have l : value (down s) (delta r p) = 1 :=
    (deltaOne j).mpr ((deltaOne j).mp g).symm
  have d := commuteD h.2.1 (inD f) (inD l)
  rw [towards, evalAppend, evalAppend, d.eq, evalDelta h.1.2.2, evalDelta h.1.2.2,
    evalDelta h.1.2.2]
  group

theorem bracketOne (h : Counter s) {p q : Word} (f : value (down s) p = 1)
    (g : value (down s) q = 1) : value s (bracket p q) = 1 := by
  have d := commuteD h.2.1 (inD f) (inD g)
  rw [bracket, evalAppend, evalAppend, evalAppend, evalReverse h.1.2.2, evalReverse h.1.2.2,
    d.mul_inv_cancel, mul_inv_cancel]

theorem noDead (h : Counter s) : value (down s) [a] ≠ 1 := by
  intro e
  have f := (aroundOne (invProj h.1.2.2) (p := [b])).mpr e
  exact noEight h (w := [a,b,a,b,a,b,a,b]) rfl (by decide) (bracketOne h e f)

theorem noSame (h : Counter s) : value (down s) [a,b] ≠ 1 := by
  intro e
  have f := (aroundOne (invProj h.1.2.2) (p := [c])).mpr e
  have g : value (down s) [a,b,a,b] = 1 := by
    rw [show [a,b,a,b] = [a,b] ++ [a,b] by rfl, evalAppend, e, one_mul]
  exact no16 h (w := bracket [a,b,a,b] (around [c] [a,b])) rfl (by decide)
    (by decide +kernel) (bracketOne h g f)

def Forces (s : Letter → G) (yes no : List Word) : Prop :=
  (∀ t ∈ yes, value s t = 1) → ∃ t ∈ no, value s t = 1

theorem theta (h : Counter s) (p q r : Word) (l : (towards p q r).length = 16)
    (k : Ring (towards p q r)) :
    Forces (down s) [delta p q,delta p r] (risks (towards p q r)) := by
  intro m
  obtain ⟨t,ht,e⟩ := sixCut h l k (thetaOne h (m _ (by simp)) (m _ (by simp)))
  have j := of_decide_eq_true (List.mem_filter.mp ht).2
  refine ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true (onlyWind h j.1 j.2 e)⟩, ?_⟩
  rw [down, evalHom, e, map_one]

theorem comm32 (h : Counter s) (p b q : Word) (l : (bracket p (around b q)).length = 32)
    (k : Ring (bracket p (around b q))) :
    Forces (down s) [p,q] (stays (bracket p (around b q))) := by
  intro m
  have e := bracketOne h (m p (by simp)) ((aroundOne (invProj h.1.2.2) (p := b)).mpr (m q (by simp)))
  obtain ⟨t,ht,f⟩ := blocks32 h l k e
  exact ⟨t, ht, (evalHom s _ _).trans (by rw [f, map_one])⟩



end Erdos64

namespace Erdos64
open Letter
variable {G : Type} [Group G] {s : Letter → G}

inductive Zone where
  | start | first | span | last | second
deriving DecidableEq

open Zone Shift

def zones := [start,first,span,last,second]

theorem inZones (z : Zone) : z ∈ zones := by cases z <;> decide

def sections (p b q : Word) : Zone → List Word
  | start => [[]]
  | first => (initial p).tail
  | span => (initial b).tail
  | last => [b]
  | second => (initial q).tail.map (b ++ ·)

def foot (p b q : Word) := zones.flatMap (sections p b q)
abbrev Chunk := Shift × Zone × Bool

def trail (s : Letter → G) (u v : G) (f : Zone → List Word) (t : Chunk) :=
  let xs := (f t.2.1).map fun w => pos u v t.1 * value s w
  if t.2.2 then xs.reverse else xs

def Layout (allowed : List Shift) (ts : List Chunk) :=
  (∀ t ∈ ts, t.1 ∈ allowed) ∧ (ts.map fun t => (t.1,t.2.1)).Nodup

theorem inTrail {u v : G} {f : Zone → List Word} {t : Chunk} {x : G}
    (m : x ∈ trail s u v f t) :
    ∃ w ∈ f t.2.1, pos u v t.1 * value s w = x := by
  unfold trail at m
  split at m
  · exact List.mem_map.mp (List.mem_reverse.mp m)
  exact List.mem_map.mp m

theorem trailsDistinct {u v : G} {f : Zone → List Word} {allowed : List Shift}
    {ts : List Chunk} (hu : proj G u = 1) (hv : proj G v = 1)
    (base : ((zones.flatMap f).map (value (down s))).Nodup)
    (good : Layout allowed ts) (ok : (allowed.map (pos u v)).Nodup) :
    (ts.flatMap (trail s u v f)).Nodup := by
  have project (x : Shift) (w : Word) :
      proj G (pos u v x * value s w) = value (down s) w := by
    rw [map_mul, down, evalHom]
    cases x
    · rw [pos, map_one, one_mul]
    · rw [pos, hu, one_mul]
    · rw [pos, hv, one_mul]
    rw [pos, map_mul, hu, hv, one_mul, one_mul]
  rw [List.map_flatMap] at base
  obtain ⟨a,b⟩ := List.nodup_flatMap.mp base
  let g := fun z => (f z).map (value (down s))
  have : Std.Symm (Function.onFun List.Disjoint g) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  apply List.nodup_flatMap.mpr
  constructor
  · intro t _
    have n := a _ (inZones t.2.1)
    have d : ((f t.2.1).map fun w => pos u v t.1 * value s w).Nodup := by
      apply (List.nodup_map_iff_inj_on (n.of_map _)).mpr
      intro x hx y hy eq
      apply (List.nodup_map_iff_inj_on (n.of_map _)).mp n x hx y hy
      simpa only [project] using congrArg (proj G) eq
    unfold trail
    split
    · exact List.nodup_reverse.mpr d
    exact d
  apply (List.pairwise_map.mp good.2).imp_of_mem
  intro t r ht hr h x hx hy
  obtain ⟨p,hp,k⟩ := inTrail hx
  obtain ⟨q,hq,l⟩ := inTrail hy
  have eq := k.trans l.symm
  have eq' := congrArg (proj G) eq
  rw [project, project] at eq'
  have same : t.2.1 = r.2.1 := by
    by_contra ne
    have dis : List.Disjoint (g t.2.1) (g r.2.1) :=
      List.Pairwise.forall (R := Function.onFun List.Disjoint g) b
        (inZones _) (inZones _) ne
    exact dis (List.mem_map.mpr ⟨p,hp,eq'⟩) (List.mem_map.mpr ⟨q,hq,rfl⟩)
  rw [← same] at hq
  have n := a _ (inZones t.2.1)
  have w := (List.nodup_map_iff_inj_on (n.of_map _)).mp n p hp q hq eq'
  rw [w] at eq
  exact h (Prod.ext ((List.nodup_map_iff_inj_on (ok.of_map _)).mp ok _ (good.1 _ ht)
    _ (good.1 _ hr) (mul_right_cancel eq)) same)


def goLeft (x : Shift) : List Chunk := [(x,start,false),(x,first,false)]
def revLeft (x y : Shift) : List Chunk := [(y,start,false),(x,first,true)]
def goRight (x y : Shift) : List Chunk :=
  [(x,start,false),(x,span,false),(x,last,false),(x,second,false),(y,last,false),(y,span,true)]
def revRight (x y : Shift) : List Chunk :=
  [(y,start,false),(y,span,false),(y,last,false),(x,second,true),(x,last,false),(x,span,true)]

theorem pathLayout : Layout [e,l] (goLeft e ++ goRight l e) := by
  unfold Layout
  decide +kernel

theorem reverseLayout : Layout [e,l] (goLeft e ++ revRight e l) := by
  unfold Layout
  decide +kernel

theorem commLayout : Layout [e,l,r,both]
    (goLeft e ++ goRight l both ++ revLeft r both ++ revRight e r) := by
  unfold Layout
  decide +kernel

theorem initialHead {w : Word} (h : w ≠ []) : initial w = [] :: (initial w).tail := by
  cases w with
  | nil => contradiction
  | cons i w =>
    simp [initial, List.range_succ_eq_map]

variable {P B Q : Word} {X Y : Shift} {U V : G}

abbrev track (s : Letter → G) (u v : G) (p b q : Word) :=
  trail s u v (sections p b q)

theorem walkLeft (p : P ≠ []) :
    visits s (pos U V X) P = (goLeft X).flatMap (track s U V P B Q) := by
  rw [startList, initialHead p]
  simp [goLeft,track,trail,sections,value]

theorem walkLeftRev (h : Inv s) (p : P ≠ []) (k : pos U V X * value s P = pos U V Y) :
    visits s (pos U V Y) P.reverse = (revLeft X Y).flatMap (track s U V P B Q) := by
  have j := visitReverse h (pos U V X) P
  rw [k, walkLeft (B := B) (Q := Q) p] at j
  apply List.append_cancel_right (bs := [pos U V X])
  rw [j]
  simp [revLeft,goLeft,track,trail,sections,value]

theorem walkRight (h : Inv s) (b : B ≠ []) (q : Q ≠ [])
    (k : pos U V X * value s (around B Q) = pos U V Y) :
    visits s (pos U V X) (around B Q) =
      (goRight X Y).flatMap (track s U V P B Q) := by
  have z : pos U V X * value s (B ++ Q) = pos U V Y * value s B := by
    rw [← k, around, evalAppend s (B ++ Q), evalReverse h, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
  rw [around, visitAppend, z, visitAppend]
  apply List.append_cancel_right (bs := [pos U V Y])
  rw [List.append_assoc, visitReverse h, startList, startList, startList,
    initialHead b, initialHead q]
  simp [goRight,track,trail,sections,List.map_map,Function.comp_def,value,mul_assoc]


theorem walkRightRev (h : Inv s) (b : B ≠ []) (q : Q ≠ [])
    (k : pos U V X * value s (around B Q) = pos U V Y) :
    visits s (pos U V Y) (around B Q).reverse =
      (revRight X Y).flatMap (track s U V P B Q) := by
  have j := visitReverse h (pos U V X) (around B Q)
  rw [k, walkRight (P := P) h b q k] at j
  apply List.append_cancel_right (bs := [pos U V X])
  rw [j]
  simp [revRight,goRight,track,trail,sections,value]

theorem connect (h : Counter s) (p : P ≠ []) (b : B ≠ []) (q : Q ≠ [])
    (len : P.length + B.length + Q.length + B.length = 16 ∨
      P.length + B.length + Q.length + B.length = 32)
    (i : value (down s) P = 1) (j : value (down s) Q = 1)
    (np : value s P ≠ 1) (nq : value s Q ≠ 1)
    (base : ((foot P B Q).map (value (down s))).Nodup) : False := by
  let u := value s P
  let v := value s (around B Q)
  have hu := inD i
  have hv := inD ((aroundOne (invProj h.1.2.2) (p := B)).mpr j)
  have nv : v ≠ 1 := fun z => nq ((aroundOne h.1.2.2).mp z)
  have first : visits s 1 P = (goLeft e).flatMap (track s u v P B Q) :=
    walkLeft (X := e) p
  have pair : ([e,l].map (pos u v)).Nodup := by simp [pos, Ne.symm np, u]
  obtain ⟨k,lo,hi,sz⟩ : ∃ k : ℕ, 4 ≤ k ∧ k ≤ 5 ∧
      P.length + (around B Q).length = 2 ^ k := by
    simp only [around, List.length_append, List.length_reverse]
    rcases len with m | m
    · exact ⟨4, by decide, by decide, by omega⟩
    exact ⟨5, by decide, by decide, by omega⟩
  by_cases t : u * v = 1
  · have nextStep : pos u v l * value s (around B Q) = pos u v e := t
    have second : visits s u (around B Q) = (goRight l e).flatMap (track s u v P B Q) :=
      walkRight h.1.2.2 b q nextStep
    apply h.2.2 k (by omega) (by omega)
    refine ⟨P ++ around B Q, by rwa [List.length_append], (evalAppend _ _ _).trans t, ?_⟩
    rw [visitAppend, one_mul, first, second, ← List.flatMap_append]
    exact trailsDistinct hu hv base pathLayout pair
  by_cases z : u = v
  · have nextStep : pos u v e * value s (around B Q) = pos u v l :=
      (one_mul v).trans z.symm
    have second : visits s u (around B Q).reverse =
        (revRight e l).flatMap (track s u v P B Q) := walkRightRev h.1.2.2 b q nextStep
    apply h.2.2 k (by omega) (by omega)
    refine ⟨P ++ (around B Q).reverse, by rwa [List.length_append, List.length_reverse], ?_, ?_⟩
    · rw [evalAppend, evalReverse h.1.2.2, mul_inv_eq_one]; exact z
    rw [visitAppend, one_mul, first, second, ← List.flatMap_append]
    exact trailsDistinct hu hv base reverseLayout pair
  have d : Commute u v := commuteD h.2.1 hu hv
  have second : visits s u (around B Q) =
      (goRight l both).flatMap (track s u v P B Q) :=
    walkRight h.1.2.2 b q (show pos u v l * value s (around B Q) = pos u v both from rfl)
  have third : visits s (u * v) P.reverse =
      (revLeft r both).flatMap (track s u v P B Q) :=
    walkLeftRev h.1.2.2 p (show pos u v r * value s P = pos u v both from d.eq.symm)
  have fourth : visits s v (around B Q).reverse =
      (revRight e r).flatMap (track s u v P B Q) :=
    walkRightRev h.1.2.2 b q (show pos u v e * value s (around B Q) = pos u v r from one_mul _)
  apply h.2.2 (k+1) (by omega) (by omega)
  refine ⟨bracket P (around B Q), ?_, bracketOne h i ((aroundOne (invProj h.1.2.2)).mpr j), ?_⟩
  · simp only [bracket, List.length_append, List.length_reverse, pow_succ]
    omega
  rw [bracket, visitAppend, visitAppend, visitAppend, one_mul, one_mul, one_mul,
    evalAppend, evalAppend, evalAppend, evalReverse h.1.2.2, d.mul_inv_cancel,
    first, second, third, fourth, ← List.flatMap_append, ← List.flatMap_append,
    ← List.flatMap_append]
  apply trailsDistinct hu hv base commLayout
  change [1,u,v,u*v].Nodup
  simp [Ne.symm np, Ne.symm nv, Ne.symm t, z, u, v]
  exact ⟨nv, np⟩


def pairs : List Word → List Word
  | [] => []
  | w :: ws => ws.map (delta w) ++ pairs ws

theorem collision (h : Inv s) {ws : List Word} (e : ¬(ws.map (value s)).Nodup) :
    ∃ t ∈ pairs ws, value s t = 1 := by
  induction ws with
  | nil => simp at e
  | cons w ws ih =>
    rw [List.map_cons, List.nodup_cons] at e
    by_cases k : value s w ∈ ws.map (value s)
    · obtain ⟨v,hv,a⟩ := List.mem_map.mp k
      exact ⟨delta w v, List.mem_append.mpr (.inl (List.mem_map_of_mem hv)), (deltaOne h).mpr a.symm⟩
    obtain ⟨t,m,f⟩ := ih (fun d => e ⟨k,d⟩)
    exact ⟨t,List.mem_append.mpr (.inr m),f⟩

theorem turnNe {w : Word} (n : value s w ≠ 1) (i : ℕ) :
    value s (turn w i) ≠ 1 := by
  intro e
  have g := swapOne.mp e
  rw [List.take_append_drop] at g
  exact n g

theorem bridge (h : Counter s) {w : Word} (n : value s w ≠ 1) (i j : ℕ) (b : Word)
    (p : w ≠ []) (q : b ≠ []) (l : w.length + b.length = 8 ∨ w.length + b.length = 16) :
    Forces (down s) [w] (pairs (foot (turn w i) b (turn w j))) := by
  intro m
  apply collision (invProj h.1.2.2)
  have e := m w (by simp)
  have len (i : ℕ) : (turn w i).length = w.length := by
    rw [turn, List.length_append, List.length_drop, List.length_take]
    omega
  have t (i : ℕ) : turn w i ≠ [] := fun f => p (List.length_eq_zero_iff.mp
    ((len i).symm.trans (by rw [f]; rfl)))
  exact connect h (t i) q (t j) (by rw [len,len]; omega)
    (turnOne e i) (turnOne e j) (turnNe n i) (turnNe n j)


end Erdos64

namespace Erdos64
open Letter
variable {G : Type} [Group G] {s : Letter → G}

abbrev Row := ℤ × ℤ × ℤ × ℤ × ℤ

def unitRow : ℕ → Row
  | 1 => (1,0,0,0,0)
  | 2 => (0,1,0,0,0)
  | 3 => (0,0,1,0,0)
  | 4 => (0,0,0,1,0)
  | 5 => (0,0,0,0,1)
  | _ => 0

def axis (k : ℤ) : Row :=
  if k < 0 then -unitRow k.natAbs else unitRow k.natAbs

def paint (f : ℕ → G) (x : Row) :=
  f 1 ^ x.1 * (f 2 ^ x.2.1 * (f 3 ^ x.2.2.1 * (f 4 ^ x.2.2.2.1 * f 5 ^ x.2.2.2.2)))

theorem paint_zero (f : ℕ → G) : paint f 0 = 1 := by simp [paint]

theorem paintGen (f : ℕ → G) (e : f 0 = 1) (n : ℕ) (h : n ≤ 5) :
    paint f (unitRow n) = f n := by
  rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp [unitRow, paint, e]


theorem paint_add {f : ℕ → G} (c : ∀ i j, Commute (f i) (f j)) (x y : Row) :
    paint f (x + y) = paint f x * paint f y := by
  simp only [paint, Prod.fst_add, Prod.snd_add, zpow_add]
  have h (i j : ℕ) (m n : ℤ) := (c i j).zpow_zpow m n
  rw [((h 1 2 _ _).mul_right ((h 1 3 _ _).mul_right
      ((h 1 4 _ _).mul_right (h 1 5 _ _)))).symm.mul_mul_mul_comm,
    ((h 2 3 _ _).mul_right ((h 2 4 _ _).mul_right (h 2 5 _ _))).symm.mul_mul_mul_comm,
    ((h 3 4 _ _).mul_right (h 3 5 _ _)).symm.mul_mul_mul_comm,
    (h 5 4 _ _).mul_mul_mul_comm]

structure Linear (f : Row → G) : Prop where
  zero : f 0 = 1
  add : ∀ x y, f (x+y) = f x * f y

theorem Linear.scale {f : Row → G} (h : Linear f) (k : ℤ) (x : Row) :
    f (k • x) = f x ^ k := by
  let g : Row →+ Additive G := ⟨⟨fun v => Additive.ofMul (f v),
    congrArg Additive.ofMul h.zero⟩, fun a b => congrArg Additive.ofMul (h.add a b)⟩
  exact congrArg Additive.toMul (map_zsmul g k x)

theorem Linear.neg {f : Row → G} (h : Linear f) (x : Row) :
    f (-x) = (f x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h.add, neg_add_cancel, h.zero]

structure Diagram where
  size : ℕ
  rep : ℕ → Word
  gen : ℕ → Word
  step : ℕ → Letter → ℕ × ℤ

def states (d : Diagram) := List.range d.size

def edge (d : Diagram) (i : ℕ) (l : Letter) :=
  delta (d.rep i ++ [l]) (d.rep (d.step i l).1)

def orient (d : Diagram) (k : ℤ) :=
  if k < 0 then (d.gen k.natAbs).reverse else d.gen k.natAbs

def letters := [a,b,c]

theorem inLetters (i : Letter) : i ∈ letters := by cases i <;> decide

def correct (d : Diagram) := decide (0 < d.size ∧ d.gen 0 = [] ∧
  ∀ i ∈ states d, ∀ l ∈ letters, (d.step i l).1 ∈ states d ∧
    (d.step i l).2.natAbs ≤ 5 ∧ reduce (edge d i l) = reduce (orient d (d.step i l).2))

def runPath (d : Diagram) (i : ℕ) : Word → ℕ × Row
  | [] => (i,0)
  | l :: w =>
    let u := d.step i l
    let y := runPath d u.1 w
    (y.1, axis u.2 + y.2)

variable {F : Type} [Group F] {t : Letter → F} {d : Diagram}

structure Cover (s : Letter → G) (t : Letter → F) : Prop where
  inv : Inv s
  invT : Inv t
  project : ∀ w, value s w = 1 → value t w = 1
  commute : ∀ u v, value t u = 1 → value t v = 1 → Commute (value s u) (value s v)

structure Fits (t : Letter → F) (d : Diagram) : Prop where
  data : correct d
  closed : ∀ i ∈ List.range 6, value t (d.gen i) = 1
  split : ∀ i ∈ states d, ∀ j ∈ states d, value t (d.rep i) = value t (d.rep j) → i = j

def coeff (s : Letter → G) (d : Diagram) (i : ℕ) := value s (d.gen (i % 6))

def readRow (s : Letter → G) (d : Diagram) := paint (coeff s d)

theorem Cover.linear (h : Cover s t) (g : Fits t d) :
    Linear (readRow s d) := by
  refine ⟨paint_zero _, paint_add ?_⟩
  intro i j
  exact h.commute _ _ (g.closed _ (List.mem_range.mpr (Nat.mod_lt i (by decide))))
    (g.closed _ (List.mem_range.mpr (Nat.mod_lt j (by decide))))

theorem edgeEval (h : Inv s) (g : correct d) (lin : Linear (readRow s d))
    {i : ℕ} (m : i ∈ states d) (l : Letter) :
    value s (edge d i l) = readRow s d (axis (d.step i l).2) := by
  obtain ⟨_,e,c⟩ := of_decide_eq_true g
  obtain ⟨_,a,b⟩ := c i m l (inLetters l)
  have initial : coeff s d 0 = 1 := by simp [coeff,e,value]
  have u : readRow s d (unitRow (d.step i l).2.natAbs) =
      value s (d.gen (d.step i l).2.natAbs) := by
    rw [readRow, paintGen _ initial _ a, coeff, Nat.mod_eq_of_lt (by omega)]
  rw [← evalReduce h, b, evalReduce h, orient, axis]
  split
  · rw [evalReverse h, lin.neg, u]
  exact u.symm


theorem telescope (h : Inv s) (g : correct d) (lin : Linear (readRow s d))
    {i : ℕ} (m : i ∈ states d) (w : Word) :
    (runPath d i w).1 ∈ states d ∧
    value s (d.rep i) * value s w =
      readRow s d (runPath d i w).2 * value s (d.rep (runPath d i w).1) := by
  induction w generalizing i with
  | nil => exact ⟨m, by simp [runPath,lin.zero,value]⟩
  | cons l w ih =>
    have j := ((of_decide_eq_true g).2.2 i m l (inLetters l)).1
    obtain ⟨n,a⟩ := ih j
    refine ⟨n,?_⟩
    have y : value s (d.rep i) * s l =
        readRow s d (axis (d.step i l).2) * value s (d.rep (d.step i l).1) := by
      rw [← edgeEval h g lin m l, edge, evalDelta h, inv_mul_cancel_right,
        evalAppend, show value s [l] = s l by simp [value]]
    simp only [runPath, evalCons, lin.add]
    rw [← mul_assoc, y, mul_assoc, a, mul_assoc]

theorem Fits.trivial (g : Fits t d) (r : Row) : readRow t d r = 1 := by
  have e (i : ℕ) : coeff t d i = 1 :=
    g.closed _ (List.mem_range.mpr (Nat.mod_lt i (by decide)))
  simp [readRow,paint,e]

theorem Fits.finish (g : Fits t d) (h : Inv t) {i : ℕ} (m : i ∈ states d)
    {w : Word} (e : value t w = 1) : (runPath d i w).1 = i := by
  have lin : Linear (readRow t d) := ⟨g.trivial _, fun _ _ => by simp [g.trivial]⟩
  obtain ⟨n,f⟩ := telescope h g.data lin m w
  rw [e, mul_one, g.trivial, one_mul] at f
  exact g.split _ n _ m f.symm

theorem Cover.zero (h : Cover s t) (g : Fits t d) {w : Word} (e : value s w = 1)
    {i : ℕ} (m : i ∈ states d) :
    (runPath d i w).1 = i ∧ readRow s d (runPath d i w).2 = 1 := by
  have f := g.finish h.invT m (h.project w e)
  have k := (telescope h.inv g.data (h.linear g) m w).2
  rw [e, mul_one, f, eq_comm, mul_eq_right] at k
  exact ⟨f,k⟩

theorem Fits.start (g : Fits t d) : 0 ∈ states d :=
  List.mem_range.mpr (of_decide_eq_true g.data).1

theorem Cover.ofZero (h : Cover s t) (g : Fits t d) {w : Word}
    (z : (runPath d 0 w).1 = 0) (e : readRow s d (runPath d 0 w).2 = 1) :
    value s w = 1 := by
  have k := (telescope h.inv g.data (h.linear g) g.start w).2
  rwa [e, one_mul, z, mul_eq_left] at k


open scoped commutatorElement

abbrev abel (G : Type) [Group G] := QuotientGroup.mk' (Subgroup.derivedSeries G 1)
abbrev signs (s : Letter → G) := abel G ∘ s

theorem coverSigns (h : Inv s) : Cover (down s) (signs s) := by
  refine ⟨invProj h, fun i =>
    (map_mul (abel G) _ _).symm.trans ((congrArg (abel G) (h i)).trans (map_one _)), ?_, ?_⟩
  · intro w m
    rw [signs, evalHom]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.derivedSeries_antitone G (show 1 ≤ 2 by decide)
        ((QuotientGroup.eq_one_iff _).mp (inD m)))
  intro u v a b
  rw [signs, evalHom] at a b
  have z : proj G ⁅value s u, value s v⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator
      ((QuotientGroup.eq_one_iff _).mp a) ((QuotientGroup.eq_one_iff _).mp b))
  rw [map_commutatorElement] at z
  rw [down, evalHom, evalHom]
  exact commutatorElement_eq_one_iff_commute.mp z

theorem coverDown (h : Counter s) : Cover s (down s) :=
  ⟨h.1.2.2, invProj h.1.2.2, fun _ e => (evalHom s _ _).trans (by rw [e, map_one]),
    fun _ _ a b => commuteD h.2.1 (inD a) (inD b)⟩

theorem commuteSigns (s : Letter → G) (i j : Letter) : Commute (signs s i) (signs s j) := by
  have z : abel G ⁅s i, s j⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  rw [map_commutatorElement] at z
  exact commutatorElement_eq_one_iff_commute.mp z


end Erdos64

namespace Erdos64
open Letter
variable {G : Type} [Group G] {s : Letter → G}

abbrev Bits := Bool × Bool × Bool

def toggle (x : Bits) : Letter → Bits
  | a => (!x.1, x.2)
  | b => (x.1, !x.2.1, x.2.2)
  | c => (x.1, x.2.1, !x.2.2)

def bits : Word → Bits
  | [] => (false,false,false)
  | i :: w => toggle (bits w) i

def unpack (x : Bits) : Word :=
  (if x.1 then [a] else []) ++ (if x.2.1 then [b] else []) ++ (if x.2.2 then [c] else [])

def normal (w : Word) := unpack (bits w)

def basic : List Word := [[],[a],[b],[c],[a,b],[a,c],[b,c],[a,b,c]]

theorem normalBasic (w : Word) : normal w ∈ basic := by
  unfold normal
  generalize bits w = v
  rcases v with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> decide

theorem normalValue (h : Inv s) (w : Word) :
    value (signs s) (normal w) = value (signs s) w := by
  have q := (coverSigns h).invT
  have move (i j : Letter) (g : (G ⧸ Subgroup.derivedSeries G 1)) :
      signs s i * (signs s j * g) = signs s j * (signs s i * g) := by
    rw [← mul_assoc, (commuteSigns s i j).eq, mul_assoc]
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [evalCons, ← ih]
    simp only [normal,bits]
    generalize bits w = v
    rcases v with ⟨x,y,z⟩
    cases i <;> cases x <;> cases y <;> cases z <;>
      simp only [toggle,unpack,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ite_true,ite_false,List.nil_append,List.cons_append,evalCons] <;>
      first
      | rw [double q]
      | rw [move b a, double q]
      | rw [move b a]
      | rw [move c b, double q]
      | rw [move c b]
      | rw [move c a, double q]
      | rw [move c a, move c b, double q]
      | rw [move c a, move c b]
      | rw [move c a]


def supports := basic.sublists.filter fun l =>
  decide ([] ∈ l ∧ ∀ u ∈ l, ∀ v ∈ l, normal (u ++ v) ∈ l)

def confirms (l : List Word) (d : Diagram) :=
  correct d && decide ((∀ i ∈ List.range 6, normal (d.gen i) ∈ l) ∧
    ∀ i ∈ states d, ∀ j ∈ states d, normal (delta (d.rep i) (d.rep j)) ∈ l → i = j)

theorem useTable (h : Inv s) :
    ∃ l ∈ supports, ∀ d, confirms l d → Fits (signs s) d := by
  classical
  let l := basic.filter fun w => decide (value (signs s) w = 1)
  have ok (w : Word) : normal w ∈ l ↔ value (signs s) w = 1 := by
    simp only [l, List.mem_filter, normalBasic, true_and, decide_eq_true_eq, normalValue h]
  refine ⟨l,List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist,
    decide_eq_true ⟨?_,?_⟩⟩,?_⟩
  · exact (ok []).mpr (show value (signs s) [] = 1 from rfl)
  · intro u m v n
    apply (ok _).mpr
    rw [evalAppend, of_decide_eq_true (List.mem_filter.mp m).2,
      of_decide_eq_true (List.mem_filter.mp n).2, one_mul]
  intro d a
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨b,c⟩ := of_decide_eq_true q
  exact ⟨p, fun i m => (ok _).mp (b i m), fun i m j n e =>
    c i m j n ((ok _).mpr ((deltaOne (coverSigns h).invT).mpr e))⟩

def makeDiagram (ps gs : List Word) (steps : List ((ℕ × ℤ) × (ℕ × ℤ) × (ℕ × ℤ))) :
    Diagram where
  size := ps.length
  rep i := ps[i]?.getD []
  gen i := gs[i]?.getD []
  step i l :=
    let t := steps[i]?.getD ((0,0),(0,0),(0,0))
    match l with
    | a => t.1
    | b => t.2.1
    | c => t.2.2
def d111 := makeDiagram
  [[],[c]]
  [[],[b,c],[a,c]]
  [((1,2),(1,1),(1,0)),((0,-2),(0,-1),(0,0))]

def d112 := makeDiagram
  [[],[b],[c],[b,c]]
  [[],[a,b],[c,b,c,b],[c,a,c,b]]
  [((1,1),(1,0),(2,0)),((0,-1),(0,0),(3,0)),((3,3),(3,2),(0,0)),((2,-3),(2,-2),(1,0))]

def d121 := makeDiagram
  [[],[c],[b],[c,b]]
  [[],[a,c],[b,c,b,c],[b,a,b,c]]
  [((1,1),(2,0),(1,0)),((0,-1),(3,0),(0,0)),((3,3),(0,0),(3,2)),((2,-3),(1,0),(2,-2))]

def d122 := makeDiagram
  [[],[a],[c],[a,c]]
  [[],[b,c],[a,b,c,a],[c,a,c,a]]
  [((1,0),(2,1),(2,0)),((0,0),(3,2),(3,0)),((3,3),(0,-1),(0,0)),((2,-3),(1,-2),(1,0))]

def d123 := makeDiagram
  [[],[a],[b],[c]]
  [[],[a,c,b],[a,b,c],[b,a,c]]
  [((1,0),(2,0),(3,0)),((0,0),(3,2),(2,1)),((3,3),(0,0),(1,-1)),((2,-3),(1,-2),(0,0))]

def d124 := makeDiagram
  [[],[a],[b],[a,b],[c],[a,c],[b,c],[a,b,c]]
  [[],[b,a,b,a],[c,b,c,b],[c,a,c,a],[a,c,b,c,b,a],[b,c,a,c,b,a]]
  [((1,0),(2,0),(4,0)),((0,0),(3,0),(5,0)),((3,1),(0,0),(6,0)),((2,-1),(1,0),(7,0)),((5,3),(6,2),(0,0)),((4,-3),(7,4),(1,0)),((7,5),(4,-2),(2,0)),((6,-5),(5,-4),(3,0))]

def d011 := makeDiagram
  [[],[c]]
  [[],[b,c],[a],[c,a,c]]
  [((0,2),(1,1),(1,0)),((1,3),(0,-1),(0,0))]

def d101 := makeDiagram
  [[],[c]]
  [[],[b],[a,c],[c,b,c]]
  [((1,2),(0,1),(1,0)),((0,-2),(1,3),(0,0))]

def d110 := makeDiagram
  [[],[b]]
  [[],[c],[a,b],[b,c,b]]
  [((1,2),(1,0),(0,1)),((0,-2),(0,0),(1,3))]

def d012 := makeDiagram
  [[],[b],[c],[b,c]]
  [[],[a],[b,a,b],[c,b,c,b],[c,a,c],[b,c,a,c,b]]
  [((0,1),(1,0),(2,0)),((1,2),(0,0),(3,0)),((2,4),(3,3),(0,0)),((3,5),(2,-3),(1,0))]

def d102 := makeDiagram
  [[],[a],[c],[a,c]]
  [[],[b],[a,b,a],[c,b,c],[c,a,c,a],[a,c,b,c,a]]
  [((1,0),(0,1),(2,0)),((0,0),(1,2),(3,0)),((3,4),(2,3),(0,0)),((2,-4),(3,5),(1,0))]

def d120 := makeDiagram
  [[],[a],[b],[a,b]]
  [[],[c],[a,c,a],[b,c,b],[b,a,b,a],[a,b,c,b,a]]
  [((1,0),(2,0),(0,1)),((0,0),(3,0),(1,2)),((3,4),(0,0),(2,3)),((2,-4),(1,0),(3,5))]

def d001 := makeDiagram
  [[],[c]]
  [[],[b],[a],[c,b,c],[c,a,c]]
  [((0,2),(0,1),(1,0)),((1,4),(1,3),(0,0))]

def d010 := makeDiagram
  [[],[b]]
  [[],[c],[a],[b,c,b],[b,a,b]]
  [((0,2),(1,0),(0,1)),((1,4),(0,0),(1,3))]

def d100 := makeDiagram
  [[],[a]]
  [[],[c],[b],[a,c,a],[a,b,a]]
  [((1,0),(0,2),(0,1)),((0,0),(1,4),(1,3))]

def d000 := makeDiagram
  [[]]
  [[],[c],[b],[a]]
  [((0,3),(0,2),(0,1))]

def d333 := makeDiagram
  [[],[a],[b],[c],[a,b],[a,c]]
  [[],[b,c,b,a],[b,a,c,a],[c,b,c,a],[c,a,b,a]]
  [((1,0),(2,0),(3,0)),((0,0),(4,0),(5,0)),((5,2),(0,0),(4,1)),((4,4),(5,3),(0,0)),((3,-4),(1,0),(2,-1)),((2,-2),(3,-3),(1,0))]

def diagrams := [d111,d112,d121,d122,d123,d124,d011,d101,d110,d012,d102,d120,d001,d010,d100,d000]

set_option maxRecDepth 4096 in
theorem complete : ∀ l ∈ supports, ∃ d ∈ diagrams, confirms l d := by
  decide +kernel

theorem splitSigns (h : Inv s) : ∃ d ∈ diagrams, Fits (signs s) d := by
  obtain ⟨l,m,a⟩ := useTable h
  obtain ⟨d,n,b⟩ := complete l m
  exact ⟨d,n,a d b⟩
theorem k33Data : correct d333 := by decide +kernel

end Erdos64

namespace Erdos64
open Letter
variable {G : Type} [Group G] {s : Letter → G}

def forbid (s : Letter → G) (w : Word) :=
  ∀ p ∈ perms, value (s ∘ p) w ≠ 1

def quad : Word := [a,b,a,b]
def fork4 : Word := [a,b,a,c]

theorem forbidDown (h : Counter s) (x : forbid (down s) quad) :
    forbid (down s) [a] ∧ forbid (down s) [a,b] ∧ forbid (down s) [a,b,c] := by
  refine ⟨fun p m => noDead (h.perm p (permInj m)), fun p m => noSame (h.perm p (permInj m)), ?_⟩
  intro p m e
  exact x p m (glue (invPerm (invProj h.1.2.2) p) e 0 e 2)

def smallForms : List Word := [[a],[a,b],[a,b,c]]

theorem reducedNe (h : Counter s) (x : forbid (down s) quad) {w : Word}
    (m : clean w ∈ smallForms.flatMap orbit) : value (down s) w ≠ 1 := by
  intro e
  obtain ⟨t,n,o⟩ := List.mem_flatMap.mp m
  obtain ⟨p,hp,a⟩ := orbitOne (invProj h.1.2.2) (cleanOne (invProj h.1.2.2) _ e) o
  obtain ⟨b,c,d⟩ := forbidDown h x
  simp only [smallForms, List.mem_cons, List.not_mem_nil, or_false] at n
  rcases n with rfl | rfl | rfl
  · exact b p hp a
  · exact c p hp a
  exact d p hp a

theorem sixFits (h : Counter s) (x : forbid (down s) quad)
    (u : value (down s) fork4 = 1) (v : value (down s) wind = 1) :
    Fits (down s) d333 := by
  have j := invProj h.1.2.2
  refine ⟨k33Data,?_,?_⟩
  · have e : value (down s) [c,b,a,b] = 1 := glue j u 0 v 1
    have f : value (down s) [a,b,a,c,a,c,a,b] = 1 := glue j u 0 u 2
    have g : value (down s) [c,a,c,b] = 1 := glue j f 0 v 1
    have cover : ∀ i ∈ List.range 6, d333.gen i ∈
        [[]] ++ rots fork4 ++ rots [c,b,a,b] ++ rots [c,a,c,b] := by decide +kernel
    intro i m
    have k := cover i m
    simp only [List.mem_append,List.mem_singleton] at k
    rcases k with ((k | k) | k) | k
    · rw [k]; rfl
    · obtain ⟨a,_,z⟩ := List.mem_map.mp k
      rw [← z]; exact turnOne u a
    · obtain ⟨a,_,z⟩ := List.mem_map.mp k
      rw [← z]; exact turnOne e a
    obtain ⟨a,_,z⟩ := List.mem_map.mp k
    rw [← z]; exact turnOne g a
  have ok : ∀ i ∈ states d333, ∀ k ∈ states d333, i ≠ k →
      clean (delta (d333.rep i) (d333.rep k)) ∈ smallForms.flatMap orbit := by decide +kernel
  intro i m k n a
  by_contra ne
  exact reducedNe h x (ok i m k n ne) ((deltaOne j).mpr a)

def sixWord : Word := [b,a,b,c,a,b,a,c,a,b,a,b,a,c,b,a,c,b,a,b,a,b,c,a,b,a,b,a,c,a,b,a]
def auxWord : Word := [a,b,a,b,a,c,a,b,a,b,c,a,c,a,b,c]
theorem noAux (h : Counter s) : value s auxWord ≠ 1 :=
  no16 h rfl (by decide) (by decide +kernel)

theorem sixValue : runPath d333 0 sixWord = (0,0) := by decide +kernel


def offenders : List Word :=
  [[a,b,a,b,a,b,a,b,a,c],[a,b,a,b,a,b,a,b,c,a,b,c],[a,b,a,b,a,c,b,a,b,a,b,c]]

def oriented (w : Word) := rots w ++ rots w.reverse

set_option maxRecDepth 4096 in
theorem testSmall : ∀ w ∈ stays sixWord, (runPath d333 0 w).1 = 0 →
    w ∈ oriented wind ∨ w ∈ offenders.flatMap oriented := by
  decide +kernel

theorem sixImpossible (h : Counter s) (x : forbid (down s) quad)
    (u : value (down s) fork4 = 1) (v : value (down s) wind = 1) : False := by
  have g := sixFits h x u v
  have j := coverDown h
  have lin := j.linear g
  have z : value s sixWord = 1 := by
    apply j.ofZero g
    · rw [sixValue]
    rw [sixValue]; exact lin.zero
  obtain ⟨w,hw,f⟩ := blocks32 h rfl (by decide) z
  rcases testSmall w hw (j.zero g f g.start).1 with a | b
  · have e := rotOne h.1.2.2 f a
    apply noAux h
    apply j.ofZero g (by decide +kernel)
    rw [show (runPath d333 0 auxWord).2 = (runPath d333 0 wind).2 by decide +kernel]
    exact (j.zero g e g.start).2
  obtain ⟨t,ht,k⟩ := List.mem_flatMap.mp b
  have e := rotOne h.1.2.2 f k
  apply noHex h
  apply j.ofZero g (by decide +kernel)
  have check : ∀ t ∈ offenders, (runPath d333 0 hexagon).2 =
      -((runPath d333 4 t).2 + (runPath d333 3 t).2) := by decide +kernel
  rw [check t ht, lin.neg, lin.add, (j.zero g e (i := 4) (by decide)).2,
    (j.zero g e (i := 3) (by decide)).2, one_mul, inv_one]


end Erdos64

namespace Erdos64
open Letter
variable {G : Type} [Group G] {s : Letter → G}

def Holds (s : Letter → G) (l : List Word) := ∀ w ∈ l, value s w = 1
def Banned (s : Letter → G) (xs : List (List Word)) := ∀ ws ∈ xs, ¬ Holds s ws

def pool (d : Diagram) (l : List Word) :=
  l.flatMap fun w => (states d).map fun i => (runPath d i w).2

def fetch (rows : List Row) (n : ℕ) :=
  (rows[n % 64 - 1]?).getD 0

def sumCode (rows : List Row) : ℕ → ℕ → Row × ℕ
  | 0, _ => (0,0)
  | k+1, n =>
    if n % 128 = 0 then (0,n / 128)
    else
      let z := sumCode rows k (n / 128)
      ((if n % 128 < 64 then fetch rows n else -fetch rows n) + z.1, z.2)

variable {d : Diagram} {F : Type} [Group F] {t : Letter → F}

theorem useFetch (h : Cover s t) (g : Fits t d) {l : List Word} (a : Holds s l)
    (n : ℕ) : readRow s d (fetch (pool d l) n) = 1 := by
  rw [fetch]
  cases e : (pool d l)[n % 64 - 1]? with
  | none => exact (h.linear g).zero
  | some r =>
    obtain ⟨w,m,k⟩ := List.mem_flatMap.mp (List.mem_of_getElem? e)
    obtain ⟨i,j,rfl⟩ := List.mem_map.mp k
    exact (h.zero g (a w m) j).2

theorem useCode (h : Cover s t) (g : Fits t d) {l : List Word} (a : Holds s l)
    (k n : ℕ) : readRow s d (sumCode (pool d l) k n).1 = 1 := by
  have lin := h.linear g
  induction k generalizing n with
  | zero => exact lin.zero
  | succ k ih =>
    rw [sumCode]
    split
    · exact lin.zero
    simp only [lin.add, ih, mul_one]
    split
    · exact useFetch h g a n
    rw [lin.neg, useFetch h g a, inv_one]


def deduce (d : Diagram) (rows : List Row) : List Word → ℕ → Bool
  | [], _ => true
  | w :: ws, n =>
    let y := runPath d 0 w
    let r := sumCode rows 128 n
    decide (y.1 = 0 ∧ y.2 = r.1) && deduce d rows ws r.2

theorem deduceSound (h : Cover s t) (g : Fits t d) {l : List Word} (a : Holds s l)
    {ws : List Word} {n : ℕ} (z : deduce d (pool d l) ws n) : Holds s ws := by
  induction ws generalizing n with
  | nil => simp [Holds]
  | cons w ws ih =>
    obtain ⟨k,v⟩ := Bool.and_eq_true_iff.mp z
    obtain ⟨x,y⟩ := of_decide_eq_true k
    intro u m
    rcases List.mem_cons.mp m with rfl | m
    · apply h.ofZero g x
      rw [y]; exact useCode h g a _ _
    exact ih v u m

def ticket (d : Diagram) (l : List Word) (bad : List (List Word)) (n : ℕ) :=
  match bad[n % 64]? with
  | none => false
  | some ws => deduce d (pool d l) ws (n / 64)

theorem ticketSound (h : Cover s t) (g : Fits t d) {l : List Word} (a : Holds s l)
    {bad : List (List Word)} (b : Banned s bad) {n : ℕ} (z : ticket d l bad n) : False := by
  rw [ticket] at z
  split at z
  · contradiction
  next e => exact b _ (List.mem_of_getElem? e) (deduceSound h g a z)

def exclude (d : Diagram) (l : List Word) (bad : List (List Word)) :
    List Word → List ℕ → Bool
  | [], _ => true
  | w :: ws, ns =>
    if (runPath d 0 w).1 = 0 then
      ticket d (w :: l) bad (ns.headD 0) && exclude d l bad ws ns.tail
    else exclude d l bad ws ns

theorem excludeSound (h : Cover s t) (g : Fits t d) {l : List Word} (a : Holds s l)
    {bad : List (List Word)} (b : Banned s bad) {ws : List Word} {ns : List ℕ}
    (z : exclude d l bad ws ns) {w : Word} (m : w ∈ ws) : value s w ≠ 1 := by
  intro e
  induction ws generalizing ns with
  | nil => contradiction
  | cons x xs ih =>
    rw [exclude] at z
    split at z
    · obtain ⟨k,v⟩ := Bool.and_eq_true_iff.mp z
      rcases List.mem_cons.mp m with rfl | m
      · refine ticketSound h g ?_ b k
        intro y n
        rcases List.mem_cons.mp n with rfl | n
        · exact e
        exact a _ n
      exact ih v m
    next f =>
      rcases List.mem_cons.mp m with rfl | m
      · exact f (h.zero g e g.start).1
      exact ih z m


def wide : Word := [a,b,a,c,a,b,a,c]

inductive Plan where
  | seed
  | link (u : Word) (i : ℕ) (b : Word) (j : ℕ)
  | six
  | triple (p q r : Word)
  | comm (p b q : Word)

def Plan.valid (w : Word) : Plan → Bool
  | .seed => true
  | .link u _ B _ => decide ((u = w ∨ u = wide) ∧ u ≠ [] ∧ B ≠ [] ∧
      (u.length + B.length = 8 ∨ u.length + B.length = 16))
  | .six => decide (w = fork4)
  | .triple p q r => decide ((towards p q r).length = 16 ∧ Ring (towards p q r))
  | .comm p B q => decide ((bracket p (around B q)).length = 32 ∧ Ring (bracket p (around B q)))

def Plan.needs : Plan → List Word
  | .seed => []
  | .link u _ _ _ => [u]
  | .six => [wind]
  | .triple p q r => [delta p q, delta p r]
  | .comm p _ q => [p,q]

def Plan.out (w : Word) : Plan → List Word
  | .seed => [w]
  | .link u i B j => pairs (foot (turn u i) B (turn u j))
  | .six => []
  | .triple p q r => risks (towards p q r)
  | .comm p B q => stays (bracket p (around B q))

structure Setting (s : Letter → G) (w : Word) : Prop where
  counter : Counter s
  closed : value (down s) w = 1
  openUp : value s w ≠ 1
  four : w = fork4 → forbid (down s) quad

theorem Plan.sound {w : Word} (x : Setting s w) (p : Plan) (a : p.valid w) :
    Forces (down s) p.needs (p.out w) := by
  cases p with
  | seed => exact fun _ => ⟨w,by simp [out], x.closed⟩
  | link u i b j =>
    obtain ⟨e,m,n,l⟩ := of_decide_eq_true a
    apply bridge x.counter _ i j b m n l
    rcases e with rfl | rfl
    · exact x.openUp
    exact noEight x.counter rfl (by decide)
  | six =>
    intro m
    have e := of_decide_eq_true a
    exact (sixImpossible x.counter (x.four e) (e ▸ x.closed) (m _ (by simp [needs]))).elim
  | triple p q r =>
    obtain ⟨l,k⟩ := of_decide_eq_true a
    exact theta x.counter p q r l k
  | comm p b q =>
    obtain ⟨l,k⟩ := of_decide_eq_true a
    exact comm32 x.counter p b q l k

structure Step where
  extra : List Word
  plan : Plan
  build : ℕ
  cases : List ℕ

def seeds (w : Word) := [w,[a,a],[b,b],[c,c]]

def Step.check (d : Diagram) (w : Word) (bad : List (List Word)) (z : Step) :=
  let l := z.extra ++ seeds w
  z.plan.valid w && deduce d (pool d l) z.plan.needs z.build &&
    exclude d l bad (z.plan.out w) z.cases

theorem Step.sound {w : Word} (x : Setting s w) (g : Fits (signs s) d)
    {bad : List (List Word)} (b : Banned (down s) bad) {z : Step} (e : z.check d w bad) :
    ¬ Holds (down s) z.extra := by
  obtain ⟨p,r⟩ := Bool.and_eq_true_iff.mp e
  obtain ⟨a,v⟩ := Bool.and_eq_true_iff.mp p
  intro m
  have h := coverSigns x.counter.1.2.2
  have l : Holds (down s) (z.extra ++ seeds w) := by
    intro t u
    rcases List.mem_append.mp u with k | k
    · exact m _ k
    simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl | rfl | rfl | rfl
    · exact x.closed
    all_goals simp only [evalCons,show value (down s) [] = 1 from rfl,mul_one,h.inv _]
  obtain ⟨t,k,f⟩ := z.plan.sound x a (deduceSound h g l v)
  exact excludeSound h g l b r k f


def chain (d : Diagram) (w : Word) (bad : List (List Word)) : List Step → Bool
  | [] => decide ([] ∈ bad)
  | z :: zs => z.check d w bad && chain d w (bad ++ [z.extra]) zs

theorem chainSound {w : Word} (x : Setting s w) (g : Fits (signs s) d)
    {bad : List (List Word)} (b : Banned (down s) bad) {zs : List Step}
    (a : chain d w bad zs) : False := by
  induction zs generalizing bad with
  | nil => exact b _ (of_decide_eq_true a) (by simp [Holds])
  | cons z zs ih =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp a
    refine ih ?_ q
    intro l m
    rcases List.mem_append.mp m with k | k
    · exact b l k
    obtain rfl := List.mem_singleton.mp k
    exact Step.sound x g b p

def bannedWords (prior : List Word) :=
  perms.flatMap fun p => prior.map fun w => [w.map p]

theorem banAll {prior : List Word} (h : ∀ w ∈ prior, forbid s w) :
    Banned s (bannedWords prior) := by
  intro l m e
  obtain ⟨p,hp,f⟩ := List.mem_flatMap.mp m
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp f
  exact h w hw p hp ((evalMap s p w).symm.trans (e _ (by simp)))

def fullCheck (d : Diagram) (w : Word) (prior : List Word) (zs : List Step) :=
  decide ((runPath d 0 w).1 ≠ 0) || chain d w (bannedWords prior) zs

theorem fullSound {w : Word} (x : Setting s w) (g : Fits (signs s) d)
    {prior : List Word} (b : ∀ u ∈ prior, forbid (down s) u) {zs : List Step}
    (a : fullCheck d w prior zs) : False := by
  rcases Bool.or_eq_true_iff.mp a with n | y
  · exact of_decide_eq_true n ((coverSigns x.counter.1.2.2).zero g x.closed g.start).1
  exact chainSound x g (banAll b) y


def prior1 : List Word := [[a],[a,b]]
def prior2 : List Word := smallForms ++ [quad]
def prior3 : List Word := prior2 ++ [fork4]
def prior4 : List Word := prior3 ++ [hexagon]
def prior5 : List Word := prior4 ++ [necklace]
def lastLoop : Word := [b,a,b,c,a,c,a,b,a,b,c,a,c,a]


end Erdos64

namespace Erdos64
open Letter
variable {G : Type} [Group G] {s : Letter → G}
section Cases
set_option maxRecDepth 8192
def cert000_1 : List Step :=
  [⟨[], .triple [a,b] [b,a] [c,a,b,c], 8404993,
      []⟩]

theorem done000_1 : fullCheck d000 quad prior1 cert000_1 := by
  decide +kernel

def cert000_2 : List Step :=
  [⟨[], .seed, 0,
      [32963]⟩]

theorem done000_2 : fullCheck d000 fork4 prior2 cert000_2 := by
  decide +kernel

def cert000_3 : List Step :=
  [⟨[], .seed, 0,
      [32963]⟩]

theorem done000_3 : fullCheck d000 hexagon prior3 cert000_3 := by
  decide +kernel

def cert000_4 : List Step :=
  [⟨[], .seed, 0,
      [32963]⟩]

theorem done000_4 : fullCheck d000 necklace prior4 cert000_4 := by
  decide +kernel

def cert000_5 : List Step :=
  [⟨[], .seed, 0,
      [32963]⟩]

theorem done000_5 : fullCheck d000 lastLoop prior5 cert000_5 := by
  decide +kernel

def cert001_1 : List Step :=
  [⟨[[a,b,c,a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 16387,
      []⟩,
   ⟨[[b,a,b,c,a,b,c]], .triple [a] [b,a,b] [c,a,b,c], 1081098243,
      []⟩,
   ⟨[[b,c,a,b,c]], .triple [b] [a,b,a] [c,a,b,c], 16387,
      []⟩,
   ⟨[], .link quad 3 [c,b,a,c] 3, 1,
      [68, 65, 28736, 129, 78, 76, 77, 28736, 5791809, 78, 6848641, 77, 5791820, 548932, 76,
       77, 9061802049, 548942, 77, 5791820, 548942, 494398250414779354591297, 132, 129,
       28800, 557124, 8994705473, 4223040, 4223040, 1185951019073, 71852100]⟩]

theorem done001_1 : fullCheck d001 quad prior1 cert001_1 := by
  decide +kernel

def cert001_2 : List Step :=
  []

theorem done001_2 : fullCheck d001 fork4 prior2 cert001_2 := by
  decide +kernel

def cert001_3 : List Step :=
  [⟨[], .seed, 0,
      [57667]⟩]

theorem done001_3 : fullCheck d001 hexagon prior3 cert001_3 := by
  decide +kernel

def cert001_4 : List Step :=
  [⟨[], .seed, 0,
      [57667]⟩]

theorem done001_4 : fullCheck d001 necklace prior4 cert001_4 := by
  decide +kernel

def cert001_5 : List Step :=
  [⟨[], .seed, 0,
      [57667]⟩]

theorem done001_5 : fullCheck d001 lastLoop prior5 cert001_5 := by
  decide +kernel

def cert010_1 : List Step :=
  [⟨[[a,b,c,a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 1482702851,
      []⟩,
   ⟨[[b,c,a,b,c]], .triple [b] [a,b,a] [c,a,b,c], 32771,
      []⟩,
   ⟨[], .link quad 3 [c,b,a,c] 3, 1,
      [128, 72, 77, 76, 128, 72, 5791811, 77, 76, 5791811, 741892168, 72376460, 548941,
       5791811, 72376460, 548941, 326944232510599235, 1263192252488, 9465920,
       326944232510599235, 1263192252488, 87763730889874619922657352, 41848861761424863299,
       10009206912, 10009206912]⟩]

theorem done010_1 : fullCheck d010 quad prior1 cert010_1 := by
  decide +kernel

def cert010_2 : List Step :=
  []

theorem done010_2 : fullCheck d010 fork4 prior2 cert010_2 := by
  decide +kernel

def cert010_3 : List Step :=
  [⟨[], .seed, 0,
      [74056]⟩]

theorem done010_3 : fullCheck d010 hexagon prior3 cert010_3 := by
  decide +kernel

def cert010_4 : List Step :=
  [⟨[], .seed, 0,
      [69]⟩]

theorem done010_4 : fullCheck d010 necklace prior4 cert010_4 := by
  decide +kernel

def cert010_5 : List Step :=
  [⟨[], .seed, 0,
      [74058]⟩]

theorem done010_5 : fullCheck d010 lastLoop prior5 cert010_5 := by
  decide +kernel

def cert011_1 : List Step :=
  [⟨[[a,b,c,a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 18528354307,
      []⟩,
   ⟨[[b,c,a,b,c]], .triple [b] [a,b,a] [c,a,b,c], 2371360931843,
      []⟩,
   ⟨[], .link quad 3 [c,b,a,c] 3, 1,
      [128, 71, 8268, 77, 76, 128, 71, 77, 76, 676876428, 5791820, 548941, 676876428,
       548935, 5791820, 548941, 8268, 565319, 64, 8268, 565319, 565319, 9333383244, 565312,
       565312]⟩]

theorem done011_1 : fullCheck d011 quad prior1 cert011_1 := by
  decide +kernel

def cert011_2 : List Step :=
  [⟨[], .seed, 0,
      [540751]⟩]

theorem done011_2 : fullCheck d011 fork4 prior2 cert011_2 := by
  decide +kernel

def cert011_3 : List Step :=
  [⟨[], .seed, 0,
      [565330]⟩]

theorem done011_3 : fullCheck d011 hexagon prior3 cert011_3 := by
  decide +kernel

def cert011_4 : List Step :=
  [⟨[], .link necklace 5 [a,c] 2, 1,
      [28738, 70262851, 64, 67, 70271107, 557122, 128, 70262851, 64, 67, 70271107, 557186,
       67, 4223040, 4223042, 4223040, 70271107, 4223042, 548992, 548995, 557122,
       311415755891022508099, 548995, 40456179000635356618816, 557122,
       311415755891022508099, 548995, 19290992043630656, 557122, 1194743308355,
       19290992043630656, 557122, 311415755891022508099, 311415755891022508099,
       40456179000635356618818, 71852096]⟩]

theorem done011_4 : fullCheck d011 necklace prior4 cert011_4 := by
  decide +kernel

def cert011_5 : List Step :=
  [⟨[], .seed, 0,
      [404]⟩]

theorem done011_5 : fullCheck d011 lastLoop prior5 cert011_5 := by
  decide +kernel

def cert012_1 : List Step :=
  [⟨[[a,b,c,a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 2964357125,
      []⟩,
   ⟨[[b,c,a,b,c]], .triple [b] [a,b,a] [c,a,b,c], 2509343064069,
      []⟩,
   ⟨[], .link quad 3 [c,b,a,c] 3, 1,
      [128, 77, 76, 128, 77, 76, 10002508, 565325, 10002508, 565325, 256, 20558755057393792,
       20558755057393792]⟩]

theorem done012_1 : fullCheck d012 quad prior1 cert012_1 := by
  decide +kernel

def cert012_2 : List Step :=
  []

theorem done012_2 : fullCheck d012 fork4 prior2 cert012_2 := by
  decide +kernel

def cert012_3 : List Step :=
  [⟨[], .link hexagon 5 [a,c] 4, 1,
      [64, 163883532360, 192, 64, 163883532360, 72, 20560954081706048, 72,
       50906499312689120524956805505677942361436224, 72, 6336768, 6336768, 1214296200,
       20558755058450624, 20558755058450624, 711343375146064409409888320]⟩]

theorem done012_3 : fullCheck d012 hexagon prior3 cert012_3 := by
  decide +kernel

def cert012_4 : List Step :=
  [⟨[], .link necklace 5 [a,c] 2, 1,
      [64, 10010757, 192, 64, 10010757, 10010757, 9801068608, 6336768, 20560971395793024,
       1785287543377692559987689364639420384943267108106309,
       1785287543377692559987689364639420384943267108106309,
       358514190248350591336022348223325521897522044127029068653951740270983572749295680,
       1785287543377692559987689364639420384943267108106309, 9868156992, 9868156992,
       685658795437113629749312]⟩]

theorem done012_4 : fullCheck d012 necklace prior4 cert012_4 := by
  decide +kernel

def cert012_5 : List Step :=
  [⟨[], .link lastLoop 12 [b,c] 9, 1,
      [195, 2554243225505856, 86090444302171975635780526144, 4184, 16451, 19886171508803,
       808996934, 192, 195, 2554243225505856, 45268, 86090444302171975635780526144, 4184,
       16451, 77, 19886171508803, 808996934, 811110595, 155831529664, 45268,
       86090444004718510012976078912, 6563091752110362218004747035769090194250145866, 32963,
       77, 11657749581081109611961952776259, 53509, 811110595, 2690634476437574,
       155831529664, 86090444004718510012976078912,
       6563091752110362218004747035769090194250145866, 32963,
       11657749581081109611961952776259, 53509, 2690634476437574,
       6563091752110362218004747035769090194250145866,
       14227650516210002458640005611408147496248711885154527673124266137269767284785255695308814479918206201228503012468214465951109705240765993845911345700928,
       198, 53509,
       5040388862649338663871384030781423216739344873561631365201861576226202760162458681210599994514433894721589681389296636766744167955887469331311977818016968962768825888784555119668073493856511021552041776168181056853238982480736630440099065923,
       9467625667, 86090444302171975635780526144,
       6563091752110362218004747035769090194250145866,
       14227650516210002458640005611408147496248711885154527673124266137269767284785255695308814479918206201228503012468214465951109705240765993845911345700928,
       198, 19886171508803, 53509,
       5040388862649338663871384030781423216739344873561631365201861576226202760162458681210599994514433894721589681389296636766744167955887469331311977818016968962768825888784555119668073493856511021552041776168181056853238982480736630440099065923,
       565464, 9467625667, 86090444302171975635780526144,
       14227650516210002458640005611408147496248711885154527673124266137269767284785255695308814479918206201228503012468214465951109705240765993845911345700928,
       198, 19886171508803,
       5040388862649338663871384030781423216739344873561631365201861576226202760162458681210599994514433894721589681389296636766744167955887469331311977818016968962768825888784555119668073493856511021552041776168181056853238982480736630440099065923,
       565464, 565443, 19886171508803, 808996934, 565464,
       2575084594261094120253536855878714700757114008612199810032525375884531984886538027418415549915928124191824911992181770835740429516332350772915683981865847647515191621558289199686074686954741968963,
       565440, 565443, 19886171508803, 808996934, 811110595, 565464,
       2575084594261094120253536855878714700757114008612199810032525375884531984886538027418415549915928124191824911992181770835740429516332350772915683981865847647515191621558289199686074686954741968963,
       581709, 256429331480277007581727082947952527226556575419149289868905042131409186880,
       53509, 811110595, 2690634476437574, 9467625667, 581709,
       2365143125404551026287816060774436404495684681709773432961571113750502867911563245055210692675,
       256429331480277007581727082947952527226556575419149289868905042131409186880, 53509,
       2690634476437574, 9467625667,
       2365143125404551026287816060774436404495684681709773432961571113750502867911563245055210692675,
       5040388862649338663871384030781423216739344873561631365201861576226202760162458681210599994514433894721589681389296636766744167955887469331311977818016968962768825888784555119668073493856511021552041776168181056853238982480736630440099065923,
       9467625667, 565446, 6344965,
       5040388862649338663871384030781423216739344873561631365201861576226202760162458681210599994514433894721589681389296636766744167955887469331311977818016968962768825888784555119668073493856511021552041776168181056853238982480736630440099065923,
       565464, 9467625667, 565446, 43430807121887340544067, 6344965,
       5040388862649338663871384030781423216739344873561631365201861576226202760162458681210599994514433894721589681389296636766744167955887469331311977818016968962768825888784555119668073493856511021552041776168181056853238982480736630440099065923,
       565464, 565446, 43430807121887340544067, 74, 2554243225505856,
       86090444004682198650195554368, 64, 74, 2554243225505856, 45251,
       86090444004682198650195554368, 64, 2554243225505856, 45251, 45251,
       5405659446923863566327872, 9868156992, 45251, 5405659446923863566327872, 10010772,
       86090444004682198650195554368, 10010772,
       14227650516210002458640005611408147496248711884576638253766038030440639334054621826301349507697933862224525222455869856299097680927151894176099791810624,
       86090444004682198650195554368,
       14227650516210002458640005611408147496248711884576638253766038030440639334054621826301349507697933862224525222455869856299097680927151894176099791810624,
       565450, 581696, 565450, 581696,
       43998336820618356040501117040147599794552524622465085527809957577932215122566238528114457652428213531651049701355860767977468774818994317297390843174398038247805312065335115509053118885864804845625408]⟩]

theorem done012_5 : fullCheck d012 lastLoop prior5 cert012_5 := by
  decide +kernel

def cert100_1 : List Step :=
  [⟨[[a,b,c,a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 19065225219,
      []⟩,
   ⟨[[b,a,b,c,a,b,c]], .triple [a] [b,a,b] [c,a,b,c], 140541955,
      []⟩,
   ⟨[], .link quad 3 [c,b,a,c] 3, 1,
      [68, 72, 71, 76, 77, 71, 581704, 77, 581708, 548932, 581704, 74473548, 77, 548935, 77,
       548940, 598084, 1263192252488, 1263729123399, 1263729123399, 41831419186271236168,
       339231264839554834504, 1263729123399, 10009206852, 1281179017284]⟩]

theorem done100_1 : fullCheck d100 quad prior1 cert100_1 := by
  decide +kernel

def cert100_2 : List Step :=
  [⟨[], .seed, 0,
      [9671024719]⟩]

theorem done100_2 : fullCheck d100 fork4 prior2 cert100_2 := by
  decide +kernel

def cert100_3 : List Step :=
  [⟨[], .seed, 0,
      [74194]⟩]

theorem done100_3 : fullCheck d100 hexagon prior3 cert100_3 := by
  decide +kernel

def cert100_4 : List Step :=
  [⟨[], .seed, 0,
      [598083]⟩]

theorem done100_4 : fullCheck d100 necklace prior4 cert100_4 := by
  decide +kernel

def cert100_5 : List Step :=
  [⟨[], .seed, 0,
      [74200]⟩]

theorem done100_5 : fullCheck d100 lastLoop prior5 cert100_5 := by
  decide +kernel

def cert101_1 : List Step :=
  [⟨[[a,b,c,a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 1886420995,
      []⟩,
   ⟨[[b,a,b,c,a,b,c]], .triple [a] [b,a,b] [c,a,b,c], 1886420995,
      []⟩,
   ⟨[], .link quad 3 [c,b,a,c] 3, 1,
      [68, 8268, 76, 77, 548931, 77, 581708, 548932, 2578033744234422348, 548931, 74473548,
       77, 548931, 9062850636, 77, 548940, 132, 8268, 61571, 61571, 15513828216972,
       15513828216972, 7368835, 1220176539716, 74997892]⟩]

theorem done101_1 : fullCheck d101 quad prior1 cert101_1 := by
  decide +kernel

def cert101_2 : List Step :=
  []

theorem done101_2 : fullCheck d101 fork4 prior2 cert101_2 := by
  decide +kernel

def cert101_3 : List Step :=
  [⟨[], .seed, 0,
      [61576]⟩]

theorem done101_3 : fullCheck d101 hexagon prior3 cert101_3 := by
  decide +kernel

def cert101_4 : List Step :=
  [⟨[[c,a,b,c,b,a]], .link necklace 5 [a,c] 2, 3,
      [3153987, 8994701378, 16451, 3682371, 28739, 16451, 130, 16451, 3682371, 28739, 16451,
       16451, 130, 28739, 1168637440067, 28738, 16451, 86641229891, 16451, 28738,
       1419530113916995, 5791811, 130, 16451, 5791811, 130, 16451, 5791811, 86641229891,
       3682371, 130, 3682371, 130, 16451, 16451, 16451, 8994701378, 86574125187]⟩,
   ⟨[], .link necklace 5 [a,b] 3, 1,
      [3153989, 28802, 16451, 28738, 3166277, 67, 3686467, 16451, 3682373, 28738, 3166277,
       16451, 130, 16451, 100, 3166277, 4223042, 70271109, 100, 8865218842691, 4223042,
       1134765125677125, 130, 3166277, 4223042, 3166277, 4223042, 3686467, 548995, 16451,
       67, 3166275, 3166275, 4223106, 3686469, 3686469, 540045442, 3686467]⟩]

theorem done101_4 : fullCheck d101 necklace prior4 cert101_4 := by
  decide +kernel

def cert101_5 : List Step :=
  [⟨[], .seed, 0,
      [518]⟩]

theorem done101_5 : fullCheck d101 lastLoop prior5 cert101_5 := by
  decide +kernel

def cert102_1 : List Step :=
  [⟨[[a,b,c,a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 349817035309061,
      []⟩,
   ⟨[[b,a,b,c,a,b,c]], .triple [a] [b,a,b] [c,a,b,c], 4292045339355276844943003369477,
      []⟩,
   ⟨[], .link quad 3 [c,b,a,c] 3, 1,
      [68, 76, 77, 77, 630860, 565316, 80781388, 77, 77, 11081690402956, 196,
       21684654965293124, 21826483171369028]⟩]

theorem done102_1 : fullCheck d102 quad prior1 cert102_1 := by
  decide +kernel

def cert102_2 : List Step :=
  []

theorem done102_2 : fullCheck d102 fork4 prior2 cert102_2 := by
  decide +kernel

def cert102_3 : List Step :=
  [⟨[], .link hexagon 5 [a,c] 4, 1,
      [32963, 32963, 45192, 45192, 32963, 4168, 32963, 32963, 1818804296, 32963, 1818804296,
       1818804296, 13297895624771, 32963, 32963, 13297895624771]⟩]

theorem done102_3 : fullCheck d102 hexagon prior3 cert102_3 := by
  decide +kernel

def cert102_4 : List Step :=
  [⟨[], .link necklace 5 [a,c] 2, 1,
      [32963, 45125, 16451, 32963, 45125, 16451, 32963, 45125, 16451, 32963, 133, 32963,
       133, 32963, 133, 16451, 16451, 16451]⟩]

theorem done102_4 : fullCheck d102 necklace prior4 cert102_4 := by
  decide +kernel

def cert102_5 : List Step :=
  [⟨[], .link lastLoop 13 [b,c] 9, 1,
      [16451, 67, 84, 72368195, 16451, 88, 630982, 16451, 84, 72368195, 565322, 88, 630982,
       72368195, 565322, 9333391427, 19572458296188995, 6238475474708835264756719683,
       72368195, 72368195, 565322, 67, 19572458296188995, 6238475474708835264756719683,
       565322, 9333391427, 72368195, 630854, 7385240, 565315, 72368195, 630854,
       169411364802629, 672581001166909694186364995, 7385240, 565315, 169411364802629,
       672581001166909694186364995, 120933863501, 7385240,
       23109717293987952239804586138084585539, 9333391427, 565315, 169411364802629,
       120933863501, 9333391427, 72368195, 169411364802629, 120933863501, 13676628,
       23109727674748772999399109146543398979, 214351097113328014191356515533106720835,
       1194744365123, 23109727674748772999399109146543398979,
       214351097113328014191356515533106720835, 11019576871275316572017438761037,
       1332182270021, 11019576871275316572017438761037,
       13009620118079026971791910275543087688905214676443203, 1332182270021, 1332181213254,
       794044196617226641456982862418084425407667380291, 9333391427, 565336,
       11019576871275316572017438761037,
       13009620118079026971791910275543087688905214676443203, 1332181213254,
       19572458296188995, 672542924799315171829362755, 19572458296188995, 19572458296188995,
       15839306, 672542924799315171829362755, 15839306, 672542924799315171829362755,
       83468483, 83468483, 83468483, 672542924799315171829362755, 83468483, 2026942676,
       13009620118079026971781689228521174328469191089729603, 672542924799315171829362755,
       2026942676, 13009620118079026971781689228521174328469191089729603,
       120668940225660540028226362703213553552191247427313731,
       13009620118079026971781689228521174328469191089729603, 2026942666, 2026942666,
       67549809669833225017168061264036688911282429928349247750001792045147127360796934811715,
       32631096767718067141291961007252832972000718863301779151544885540952540335163904746354097870994826159278754477086278861147943663368494789610155632205216236277111268690265109352696761150283520926646573974631561933342127272822405873497222972081238599691415619]⟩]

theorem done102_5 : fullCheck d102 lastLoop prior5 cert102_5 := by
  decide +kernel

def cert110_1 : List Step :=
  [⟨[], .triple [a,b] [b,a] [c,a,b,c], 114689,
      []⟩]

theorem done110_1 : fullCheck d110 quad prior1 cert110_1 := by
  decide +kernel

def cert110_2 : List Step :=
  []

theorem done110_2 : fullCheck d110 fork4 prior2 cert110_2 := by
  decide +kernel

def cert110_3 : List Step :=
  [⟨[], .seed, 0,
      [598083]⟩]

theorem done110_3 : fullCheck d110 hexagon prior3 cert110_3 := by
  decide +kernel

def cert110_4 : List Step :=
  [⟨[], .link necklace 5 [a,c] 2, 1,
      [3690563, 28802, 3690563, 28739, 145247737064468546, 2650810436393377857, 28739,
       69125820483, 51944894529, 2650810436393377857, 557122, 3690563, 28739,
       19290992043630658, 51944894529, 28737, 19290992043630658, 3174467, 69125820483, 66,
       28737, 69125820483, 3174467, 28737, 145247737064468546, 3174467, 1134747945816131,
       3690563, 28737, 145247737064468546, 145247737064468546, 2553229680853057,
       69125820483, 2553229680853057, 540045378, 1134747945816131]⟩]

theorem done110_4 : fullCheck d110 necklace prior4 cert110_4 := by
  decide +kernel

def cert110_5 : List Step :=
  [⟨[], .seed, 0,
      [653]⟩]

theorem done110_5 : fullCheck d110 lastLoop prior5 cert110_5 := by
  decide +kernel

def cert111_1 : List Step :=
  [⟨[], .triple [a,b] [b,a] [c,a,b,c], 16385,
      []⟩]

theorem done111_1 : fullCheck d111 quad prior1 cert111_1 := by
  decide +kernel

def cert111_2 : List Step :=
  [⟨[[c,a,c,b]], .six, 49537,
      []⟩,
   ⟨[[c,a,c,a,c,a,c,b]], .triple [a,b] [c,a] [b,c,b,c], 811614211,
      [101637657172492398217123051416536650028924988825665,
       101637657172492398217123051416536650028924988825665]⟩,
   ⟨[], .link fork4 3 [b,c,a,c] 2, 1,
      [28737, 24643, 88, 553039, 65, 24643, 88, 553039, 89, 88, 553039, 89, 24641, 3170371,
       24664, 70807631, 24641, 3170371, 24664, 24641, 3170371, 24641, 3170371, 24641, 24641]⟩]

theorem done111_2 : fullCheck d111 fork4 prior2 cert111_2 := by
  decide +kernel

def cert111_3 : List Step :=
  [⟨[[c,a,b,c,b,a,c,b,c,a]], .comm [c,a,c,a,b,a] [b,a] [c,a,b,c,a,b], 1,
      [553042, 548946, 553042, 548946, 51945943105, 24643, 67, 24641, 28739, 24643, 4176,
       80, 4176, 80, 4176, 80, 4176, 82, 4178, 3153985, 1160114614337, 51945943105, 24643,
       67, 24641, 28739, 24643, 4176, 80, 4176, 80, 4176, 548944, 51945414721, 51945943105,
       70262849, 70791233, 70262849, 553027, 548931, 70791233, 70262849, 553027, 548931,
       553027, 548931, 548944, 51945414721, 51945943105, 70262849, 70791233, 70262849,
       553027, 548931, 70791233, 28737, 3682369, 3153985, 1160114085953, 1160114614337,
       1160114085953, 3682369, 3153985, 3682369, 553025, 548929, 553025, 548929, 553025,
       548929, 553025, 548929, 553025, 24641, 28737, 24641, 28737, 3682369, 3153985,
       1160114085953, 1160114614337, 1160114085953, 3682369, 3153985, 3682369, 553025,
       548929, 553025]⟩,
   ⟨[[c,a,b,a,c,b,c,a]], .comm [c,a,b,c,a,b] [a] [c,a,b,a,c,a,c,b], 128,
      [68, 24641, 28739, 24643, 548929, 4176, 80, 4176, 80, 4176, 80, 4176, 82, 4178, 24646,
       28740, 24643, 68, 24641, 28739, 24643, 548929, 4176, 80, 4176, 80, 4176, 80, 4176,
       82, 4178, 24644, 28740, 70, 4166, 553028, 548932, 70, 4166, 553028, 548932, 553028,
       548932, 553028, 548944, 4161, 65, 24644, 28740, 70, 4166, 553028, 548932, 70, 4166,
       553028, 548932, 553028, 548932, 553028, 28742, 24646, 28742, 548934, 553030, 548934,
       553030, 548934, 553030, 548934, 553030, 548934, 553025, 548929, 553025, 24641, 28737,
       24641, 28737, 28742, 24646, 28742, 548934, 553030, 548934, 553030, 548934, 553030,
       548934, 553030, 548934, 553025, 548929]⟩,
   ⟨[[c,a,c,b,c,a]], .comm [a,c,a,c,b,c] [b,c] [a,c,b,a,c,b], 65,
      [548931, 553027, 548931, 553027, 2432936718380838977, 70803524, 548932,
       19007318042615875, 70807620, 70803524, 65, 4161, 65, 4161, 65, 4161, 65, 4163, 67,
       1160044879937, 851074010853441, 2432936718380838977, 70803524, 548932,
       19007318042615875, 70807620, 70803524, 65, 4161, 65, 4161, 65, 553025,
       2432936718313201729, 2432936718380838977, 403710017, 471347265, 403710017, 4164, 68,
       471347265, 403710017, 4164, 68, 4164, 68, 553025, 2432936718313201729,
       2432936718380838977, 403710017, 471347265, 403710017, 4164, 68, 471347265,
       19007318110253123, 1160112517185, 1160044879937, 851073943216193, 851074010853441,
       851073943216193, 1160112517185, 1160044879937, 1160112517185, 52010954819,
       51943317571, 52010954819, 51943317571, 52010954819, 51943317571, 52010954819,
       51943317571, 52010954819, 19007318042615875, 19007318110253123, 19007318042615875,
       19007318110253123, 1160112517185, 1160044879937, 851073943216193, 851074010853441,
       851073943216193, 1160112517185, 1160044879937, 1160112517185, 52010954819,
       51943317571, 52010954819]⟩,
   ⟨[], .link hexagon 5 [a,c] 4, 0,
      [70, 65, 4166, 88, 4168, 65, 4176, 4166, 88, 96, 4168, 4176, 4168, 96, 95, 4166, 4164,
       4168, 95, 94, 4164, 4168, 94, 4161, 4166, 4168, 4164, 4176, 88, 4166, 4176, 4166,
       4166, 4161, 4161, 80]⟩]

theorem done111_3 : fullCheck d111 hexagon prior3 cert111_3 := by
  decide +kernel

def cert111_4 : List Step :=
  [⟨[], .seed, 0,
      [5]⟩]

theorem done111_4 : fullCheck d111 necklace prior4 cert111_4 := by
  decide +kernel

def cert111_5 : List Step :=
  [⟨[], .seed, 0,
      [5]⟩]

theorem done111_5 : fullCheck d111 lastLoop prior5 cert111_5 := by
  decide +kernel

def cert112_1 : List Step :=
  [⟨[[a,b,c,a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 11550725,
      []⟩,
   ⟨[], .link quad 3 [c,b,a,c] 3, 1,
      [65, 193, 76, 65, 193, 76, 41036, 193, 41036, 193, 193, 65, 65]⟩]

theorem done112_1 : fullCheck d112 quad prior1 cert112_1 := by
  decide +kernel

def cert112_2 : List Step :=
  []

theorem done112_2 : fullCheck d112 fork4 prior2 cert112_2 := by
  decide +kernel

def cert112_3 : List Step :=
  [⟨[[c,a,b,c,b,a,c,b,c,a]], .link hexagon 5 [a,b] 3, 5,
      [4289, 4161, 4163, 4289, 4163, 7385153, 4163, 565330, 4163, 75018307, 565330, 193,
       75018307, 4161, 4161, 4289]⟩,
   ⟨[], .link hexagon 5 [a,c] 4, 1,
      [4289, 4312, 569416, 4289, 4312, 569416, 4168, 4168, 94, 4168, 94, 193, 4168, 4312,
       4161, 4161]⟩]

theorem done112_3 : fullCheck d112 hexagon prior3 cert112_3 := by
  decide +kernel

def cert112_4 : List Step :=
  [⟨[], .link necklace 5 [a,c] 2, 1,
      [41029, 4289, 41029, 86641242177, 4289, 41029, 86641242177, 9264193601, 5288133,
       9264193601, 5288133, 9264193601, 5288133, 45249, 45249, 45249]⟩]

theorem done112_4 : fullCheck d112 necklace prior4 cert112_4 := by
  decide +kernel

def cert112_5 : List Step :=
  [⟨[[c,a,b,a,c,a,c,b,a,b,c,b],[c,a,b,a,b,c,a,c,a,b,a,c,a,c,b,a,c,b],[a,c,a,b,a,b,a,c,a,c,b,a,c,b]], .link wide 0 [b,a,c,a,b,a,b,c] 2, 9,
      [4161, 65, 553029, 565322, 4161, 65, 553029, 565322, 45810654124577213390913,
       81305674, 8013129567264700375105, 45810654124577213390913, 81305674,
       8013129567264700375105, 193, 155832578117, 630849, 81305674, 24645, 193,
       155832578117, 630849, 13742154, 81305674, 24645, 630849, 13742154, 21844222127644737,
       81305674, 630849, 13742154, 553029, 21844222127644737, 81305674,
       45810654124577144184897, 553029, 45810654124577144184897, 553029, 4289,
       45810654124577144184897, 73793, 553029, 4289, 73793, 553029, 4289, 553029, 4170,
       553029, 4170, 4170, 106561, 106561, 106561, 193, 193]⟩,
   ⟨[[c,a,b,a,c,a,c,b,a,b,c,b],[c,a,b,a,b,c,a,c,a,b,a,c,a,c,b,a,c,b]], .link lastLoop 11 [b,c] 8, 0,
      [195, 69, 77, 195, 65, 69, 77, 193, 195, 77889, 24645, 65, 69, 9482433, 9482435, 77,
       193, 77889, 24645, 74, 65, 9482433, 9482435, 17189306730, 77, 193, 24645, 74, 77, 65,
       9482435, 17189306730, 553029, 24645, 74, 9478211, 77, 9482435, 17189306730, 553029,
       553029, 74, 9478211, 553029, 77, 17189306730, 553029, 20709396471885893, 553029, 77,
       20709396471885893, 77, 20709396471885893, 4289, 4291, 73795, 77, 553029,
       20709396471885893, 155832049733, 4289, 73795, 565322, 77, 553029, 155832049733, 4289,
       565322, 65, 77, 553029, 73795, 565322, 24645, 65, 77, 73795, 24645, 69, 65, 77,
       565322, 193, 4289, 193, 24645, 74, 4289, 24645, 74, 9478211, 4289, 74, 9478211, 4291,
       4291, 4291, 4289, 4291, 73793, 4289, 73793, 4289, 553029, 553029, 4170]⟩,
   ⟨[[c,a,b,a,c,a,c,b,a,b,c,b],[c,a,b,a,b,c,a,c,b,a,c,b]], .link lastLoop 13 [b,a] 10, 0,
      [4161, 4163, 569414, 20696167970517059, 65, 1213755587, 78022, 78017, 67, 4161,
       569414, 20696167970517059, 74, 65, 1213755587, 78022, 76570691, 78017, 67, 4161,
       20696167970517059, 74, 67, 78022, 76570691, 78029, 78017, 20696167970517059, 74,
       1213755587, 67, 78022, 76570691,
       4201338166972858492219016526929400622291801601189963670097172408655851302694986,
       78029, 78017, 74, 1213755587, 78017, 76570691,
       4201338166972858492219016526929400622291801601189963670097172408655851302694986,
       837680882883651226316865, 78029, 67, 78017, 837680882883651226316865, 67, 78017,
       837680882883651226316865, 65, 67, 76570691, 78017, 78029, 837680882883651226316865,
       19947108987075, 10006730, 65, 76570691, 78017, 78029, 19947108987075, 10006730, 65,
       565318, 67, 78017, 78029, 10006730, 76570691, 565318, 67, 78017, 10006730, 76570691,
       20554322312962115, 65, 67, 78017, 76570691, 565318, 65, 78017, 65, 78017, 74,
       1213755587, 78022, 67, 65, 74, 1213755587, 67, 65, 67, 67, 65, 67, 565318,
       20554322312962115, 65, 565318, 20554322312962115, 65, 20554322312962115, 4170,
       20554322312962115, 4170, 4170, 1213227203, 4161, 4161]⟩,
   ⟨[[c,a,b,a,c,a,c,b,a,b,c,b],[c,a,b,a,b,a,c,b]], .link lastLoop 12 [b,a] 10, 0,
      [4291, 65, 24645, 78017, 10006730, 67, 4289, 4291, 711571517541084941866512449,
       161688812269635, 65, 10006730, 4289, 711571517541084941866512449, 161688812269635,
       4170, 65, 10006730, 4289, 161688812269635, 4170, 69, 19955159949379, 161688812269635,
       4170, 24645, 69, 19955159949379, 4170, 24645, 598090, 326945340679790657, 598090,
       598221, 598209, 326945340679790657, 11612229, 195, 598090, 598221, 598209, 598213,
       326945340679790657, 11612229, 193, 195, 598221, 598213, 193, 598221, 598213, 193,
       155360714817, 11229188387848621738459427009, 155360714817,
       11229188387848621738459427009, 24645, 20709456802242637, 65, 24645, 78017,
       20709456802242637, 10006730, 67, 74, 24645, 78017, 67, 65, 74, 24645, 67, 65, 67, 67,
       65, 67, 20985952100417, 160580640972867, 65, 20985952100417, 160580640972867, 65,
       160580640972867, 4170, 160580640972867, 4170, 4170, 553029, 4161, 4161]⟩,
   ⟨[[c,a,b,a,c,a,c,b,a,b,c,b]], .link lastLoop 12 [b,c] 8, 0,
      [4291, 69, 77, 4289, 4291, 569542, 553029, 24645, 69, 65, 77, 565322, 4289, 569542,
       553029, 4170, 24645, 198, 69, 65, 565322, 4289, 553029, 4170, 198, 28749, 69, 65,
       24645, 553029, 4170, 24645, 198, 1048941, 28749, 69, 24645, 4170, 24645, 1048941,
       1048940, 28749, 69, 198, 1048940, 69, 195, 28749, 1048940, 69, 193, 195, 28749,
       1048940, 72380493, 1048939, 69, 193, 28749, 72380493, 1048939, 70, 69, 193, 69,
       28749, 1048939, 70, 65, 69, 1048939, 70, 24645, 65, 65, 69, 70, 24645, 77, 65, 69,
       77, 193, 4289, 193, 24645, 74, 4289, 24645, 74, 553029, 4289, 74, 553029, 4291, 4291,
       4291, 4289, 4291, 569542, 4289, 569542, 4289, 553029, 553029, 4170]⟩,
   ⟨[[c,a,b,a,b,a,b,a,c,a,c,b,a,b,c,b]], .link lastLoop 12 [b,c] 8, 0,
      [4291, 69, 77, 4289, 4291, 212, 1194474369091, 1185814683715, 69, 65, 77, 4184, 4289,
       212, 1194474369091, 5779525, 1185814683715, 72360005, 69, 65, 4184, 4289,
       1194474369091, 5779525, 72360005, 7385153, 69, 65, 1185814683715, 1194474369091,
       5779525, 5271619, 72360005, 5271619, 7385153, 69, 1185814683715, 5779525, 5271619,
       5271619, 7385165, 7385153, 69, 72360005, 7385165, 69, 195, 7385153, 7385165, 69, 193,
       195, 7385153, 7385165, 75014232, 7368771, 69, 193, 7385153, 75014232, 7368771,
       5791813, 69, 193, 69, 7385153, 7368771, 5791813, 65, 69, 7368771, 5791813, 5791811,
       65, 65, 69, 5791813, 5791811, 77, 65, 69, 77, 193, 4289, 193, 1185816797251, 5251141,
       4289, 1185816797251, 5251141, 5791811, 4289, 5251141, 5791811, 4291, 4291, 4291,
       4289, 4291, 212, 4289, 212, 4289, 1194474369091, 1194474369091, 5779525]⟩,
   ⟨[[c,a,b,a,b,c,a,c,b,a,b,a,c,a,c,b,a,b,c,b]], .link lastLoop 13 [b,a] 10, 0,
      [4161, 4163, 157325125496901, 152892717150275, 65, 24645, 45249, 565464, 67, 4161,
       157325125496901, 152892717150275, 74, 65, 24645, 45249, 45261, 565464, 67, 4161,
       152892717150275, 74, 67, 45249, 45261, 9601835077, 565464, 152892717150275, 74,
       24645, 67, 45249, 45261, 9601835077, 9601835077, 565464, 74, 24645, 565464, 45261,
       9601835077, 15514098757701, 9601835077, 67, 565464, 15514098757701, 67, 565464,
       15514098757701, 65, 67, 671133933, 565464, 9601835077, 15514098757701,
       42241009862056606703685, 4164606094684026581061, 65, 671133933, 565464, 9601835077,
       42241009862056606703685, 4164606094684026581061, 65, 157316467925061, 67, 565464,
       9601835077, 4164606094684026581061, 671133933, 157316467925061, 67, 565464,
       4164606094684026581061, 671133933, 151784547950659, 65, 67, 565464, 671133933,
       157316467925061, 65, 565464, 65, 565464, 74, 24645, 45249, 67, 65, 74, 24645, 67, 65,
       67, 67, 65, 67, 157316467925061, 151784547950659, 65, 157316467925061,
       151784547950659, 65, 151784547950659, 4170, 151784547950659, 4170, 4170, 553029,
       4161, 4161]⟩,
   ⟨[], .link lastLoop 12 [b,c] 7, 0,
      [4291, 553029, 24645, 4289, 4291, 212, 553029, 4184, 553029, 553029, 110, 24645, 4289,
       212, 553029, 4170, 24645, 4184, 553029, 110, 24645, 4289, 553029, 4170, 24645, 4184,
       110, 24645, 198, 553029, 4170, 24645, 198, 24645, 110, 24645, 111, 4170, 24645, 198,
       24645, 24645, 111, 112, 24645, 112, 195, 28749, 24645, 112, 193, 195, 28749, 69,
       24645, 198, 112, 193, 69, 65, 24645, 198, 28749, 193, 69, 65, 4184, 24645, 198, 65,
       77, 4184, 24645, 69, 65, 77, 553029, 4184, 24645, 65, 553029, 24645, 212, 4170, 4289,
       212, 553029, 4170, 4289, 553029, 4170, 193, 553029, 4170, 24645, 4170, 24645, 195,
       195, 195, 193, 195, 193, 4308, 193, 24645]⟩]

theorem done112_5 : fullCheck d112 lastLoop prior5 cert112_5 := by
  decide +kernel

def cert120_1 : List Step :=
  [⟨[[a,b,c,a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 144719877,
      []⟩,
   ⟨[], .link quad 3 [c,b,a,c] 3, 1,
      [72, 76, 72, 76, 72, 41036, 41036, 1400901738568, 1400901738568, 10942947400]⟩]

theorem done120_1 : fullCheck d120 quad prior1 cert120_1 := by
  decide +kernel

def cert120_2 : List Step :=
  []

theorem done120_2 : fullCheck d120 fork4 prior2 cert120_2 := by
  decide +kernel

def cert120_3 : List Step :=
  [⟨[], .link hexagon 5 [a,c] 4, 1,
      [5804099, 18391240, 10877427843, 10877427843, 11591708838474025017416, 5804099, 72,
       347502206912560340006342353236035, 72, 103756107843, 103756107843, 2355667144,
       2355667144, 5795971, 1212058468419, 1702130576035907]⟩]

theorem done120_3 : fullCheck d120 hexagon prior3 cert120_3 := by
  decide +kernel

def cert120_4 : List Step :=
  [⟨[], .link necklace 5 [a,c] 2, 1,
      [5795907, 5804163, 18407621, 18407621, 103756099651, 5795907, 18407621,
       2699995963478254083428994003013, 1229372547139, 103756099651,
       2699995963478254083428994003013, 2699995963478254083428994003013,
       5406547215066408318177411, 5804163, 1212058460227,
       539432198818000425262898605369473018295234627]⟩]

theorem done120_4 : fullCheck d120 necklace prior4 cert120_4 := by
  decide +kernel

def cert120_5 : List Step :=
  [⟨[], .link lastLoop 12 [b,c] 7, 1,
      [16458, 16458, 143427, 72368202, 32970, 72384714, 143427, 72368202, 663636, 88,
       663757, 72368202, 663636, 663626, 9333391434, 88, 663757, 663626, 88,
       181702070853713994, 663757, 23109727674748734930003649788921794634,
       2974719045418188562502, 663626, 16458, 70, 181702070853713994, 663757, 18391301,
       23109727674748734930003649788921794634, 72368202, 663626, 70, 18391301, 9333391434,
       19572458296189002, 672542924799315171829362762, 9333391434, 9333391434, 85499971,
       19572458296189002, 672542924799315171829362762, 85499971, 1194744365130,
       80904223964893552709, 20142048671703110, 80904223964893552709, 20142048671703110,
       72368202, 80904223964893552709, 6238437398269178715953442890, 7385240,
       20142048671703110, 23109717293987952239804586138084585546, 663629,
       6238437398269178715953442890, 7385240, 23109717293987952239804586138084585546,
       613909096616181829, 1194744365130, 663629, 7385240,
       4176780386267912594085371008928362620416092014502627731397745349241925162900979807533324527487337748387680573065432773652184747727740667685085716532481833090755114430977541853396855043589770284799478992449913024743069434765400355373143535763500751998675853386,
       23109727515044684819004874463806234698, 32970, 276, 72384714, 72384714, 663754,
       72384714, 17871060, 663754, 9333407946, 663754, 663754, 72384714, 663754, 9333407946,
       17871043, 9333407946, 17871043, 1194744381642, 9333407946, 9333407946, 17871043,
       17871043, 1194744381642, 1194744381642, 85500116, 1194744381642, 152927349014730]⟩]

theorem done120_5 : fullCheck d120 lastLoop prior5 cert120_5 := by
  decide +kernel

def cert121_1 : List Step :=
  [⟨[[a,b,c,a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 10502149,
      []⟩,
   ⟨[], .link quad 3 [c,b,a,c] 3, 1,
      [76, 41027, 76, 41027, 41036, 41027, 41036, 195, 195, 41155]⟩]

theorem done121_1 : fullCheck d121 quad prior1 cert121_1 := by
  decide +kernel

def cert121_2 : List Step :=
  []

theorem done121_2 : fullCheck d121 fork4 prior2 cert121_2 := by
  decide +kernel

def cert121_3 : List Step :=
  [⟨[[c,a,b,a,c,b,c,a]], .link hexagon 5 [a,b] 3, 5,
      [70, 4163, 78, 4166, 4163, 565330, 4163, 198, 565330, 4163, 75014339, 75014339, 4302,
       78, 70, 70]⟩,
   ⟨[], .link hexagon 5 [a,c] 4, 1,
      [70, 4166, 45128, 4166, 45128, 4168, 94, 198, 4168, 94, 4168, 569414, 4168, 198, 198,
       198]⟩]

theorem done121_3 : fullCheck d121 hexagon prior3 cert121_3 := by
  decide +kernel

def cert121_4 : List Step :=
  [⟨[[c,a,b,c,b,a]], .link necklace 5 [a,c] 2, 5,
      [72904771, 72376387, 10002499, 72376387, 10002499, 10002499, 121204404291, 72376387,
       121204404291, 1217962051, 1217962051, 1217962051, 72376387, 72376387, 72376387,
       72904771]⟩,
   ⟨[], .link necklace 5 [a,b] 3, 1,
      [24645, 553029, 45123, 553029, 553029, 100, 553029, 553029, 100, 553029, 553029,
       553029, 4163, 45123, 24645, 24645]⟩]

theorem done121_4 : fullCheck d121 necklace prior4 cert121_4 := by
  decide +kernel

def cert121_5 : List Step :=
  [⟨[[a,b,a,b,c,a,c,a,c,b,a,b,a,c,a,c,b,a,c,b],[c,a,b,a,b,c,a,c,b,a,b,a,c,a,c,b,c,b]], .link wide 0 [b,a,b,a,b,a,b,c] 2, 69,
      [9465923, 67, 343833873642168387, 45125, 9465923, 67, 76591171, 343833873642168387,
       45125, 19877514981443, 67, 76591171, 45125, 1263464374339, 19877514981443, 67,
       76591171, 45125, 1263464374339, 9986115, 553029, 1254806810691, 45125, 9986115,
       553029, 1254806810691, 45125, 553029, 76591173, 711571517541083902687850563, 553029,
       87728034297087797329141827, 76591173, 711571517541083902687850563, 67, 9870794819,
       43430896912413567754307, 67, 9870794819, 43430896912413567754307, 67, 553029,
       9870794819, 553029, 9870794819, 1213231171, 553029, 1213231171, 553029, 77094979,
       1213231171, 77094979, 77094979, 19877514981443, 19877514981443]⟩,
   ⟨[[a,b,a,b,c,a,c,a,c,b,a,b,a,c,a,c,b,a,c,b],[c,a,b,a,b,a,c,a,c,b,c,b]], .link lastLoop 12 [b,c] 8, 0,
      [24645, 67, 553029, 553029, 24645, 69, 1254536785989, 160615271772227, 24645, 67,
       553029, 1263461736515, 553029, 24645, 69, 160615271772227, 24645, 45123, 553029,
       1263461736515, 9973829, 76554309, 24645, 69, 24645, 45123, 9973829, 553029, 76554309,
       69, 9973829, 76554309, 69, 553029, 9973829, 553029, 24645, 160615338893379, 69,
       24645, 76554309, 553029, 553029, 24645, 160615338893379, 1485856837, 69, 24645,
       553029, 4163, 160615338893379, 1485856837, 1254536785989, 69, 24645, 4163,
       160615338893379, 1485856837, 711569453811023282458603587, 1254536785989, 69, 24645,
       1485856837, 711569453811023282458603587, 76574789, 1254536785989, 69, 69, 76574789,
       24645, 69, 76574789, 69, 1254536785989, 76574789, 326945374970323013,
       160615271772227, 69, 1254536785989, 326945374970323013, 160615271772227, 24645,
       24645, 1254536785989, 9445445, 9445445, 24645, 9445445, 24645, 67, 24645, 24645, 67,
       553029, 24645, 67, 553029, 67, 553029, 1263461736515, 553029, 1263461736515, 553029,
       9973829, 553029, 553029]⟩,
   ⟨[[a,b,a,b,c,a,c,a,c,b,a,b,a,c,a,c,b,a,c,b],[c,a,c,a,c,b,c,b]], .link lastLoop 12 [b,c] 8, 0,
      [163612467267, 67, 553029, 155090169923, 155024650307, 69,
       71465740665185875735583368834610818433840337826751728580636522644313374572441635401795,
       72900678, 24645, 67, 553029, 5271622, 155090169923, 155024650307, 69, 72900678,
       24645, 45123, 553029, 5271622, 76587075, 4166, 155024650307, 69, 24645, 45123,
       76587075, 155090169923, 4166, 69, 76587075, 4166, 69, 155090169923, 76587075,
       1280847939, 91081154245258876991590395971, 72380486, 69, 155024650307, 4166,
       155090169923, 1280847939, 91081154245258876991590395971, 72380486, 1485856837, 69,
       155024650307, 155090169923, 4163, 72380486, 1485856837,
       71465740665185875735583368834610818433840337826751728580636522644313374572441635401795,
       69, 155024650307, 4163, 72380486, 1485856837,
       122275033702970072805467354827874347581199015505448547692807556440131,
       71465740665185875735583368834610818433840337826751728580636522644313374572441635401795,
       69, 24645, 1485856837,
       122275033702970072805467354827874347581199015505448547692807556440131, 11608134,
       71465740665185875735583368834610818433840337826751728580636522644313374572441635401795,
       69, 69, 11608134, 163612467267, 69, 11608134, 69,
       71465740665185875735583368834610818433840337826751728580636522644313374572441635401795,
       11608134,
       371071340748709305206460825898062082922477976562204716514862722635580791388190657470210035002173956214465957370078441539,
       72900678, 69,
       71465740665185875735583368834610818433840337826751728580636522644313374572441635401795,
       371071340748709305206460825898062082922477976562204716514862722635580791388190657470210035002173956214465957370078441539,
       72900678, 24645, 155024650307,
       71465740665185875735583368834610818433840337826751728580636522644313374572441635401795,
       76591171, 76591171, 163612467267, 76591171, 1280319555, 67, 163612467267, 1280319555,
       67, 553029, 163612467267, 67, 553029, 67, 553029, 5271622, 553029, 5271622,
       155090169923, 76587075, 155090169923, 155090169923]⟩,
   ⟨[[a,b,a,b,c,a,c,a,c,b,a,b,a,c,a,c,b,a,c,b]], .link lastLoop 12 [b,c] 9, 0,
      [24645, 67, 553029, 553029, 45123, 553029, 553029, 4166, 24645, 67, 553029, 5271622,
       553029, 45123, 553029, 1048940, 553029, 4166, 553029, 5271622, 4170, 553029, 1048940,
       1048939, 553029, 4166, 4170, 553029, 1048939, 4166, 4170, 4166, 1048939, 553029,
       4170, 553029, 4166, 553029, 1048939, 553029, 1048938, 553029, 553029, 4166, 553029,
       553029, 1048938, 24645, 553029, 4163, 24645, 4166, 553029, 1048938, 24645, 4163,
       24645, 4166, 1048938, 24645, 72380486, 24645, 69, 24645, 4166, 24645, 72380486, 69,
       4166, 24645, 4166, 69, 24645, 45123, 4166, 24645, 69, 24645, 45123, 553029, 4166,
       24645, 553029, 24645, 4170, 553029, 4170, 553029, 4163, 553029, 553029, 4163, 24645,
       553029, 4163, 24645, 4163, 24645, 5791814, 24645, 5791814, 74, 24645, 74, 24645,
       24645]⟩,
   ⟨[[a,b,a,b,c,b,a,b,a,c,a,c,b,a,c,b]], .link lastLoop 13 [b,a] 10, 0,
      [4163, 24645, 84, 24645, 569560, 67, 24645, 84, 74, 24645, 569560, 67, 74, 67, 553029,
       569560, 553029, 45125, 74, 67, 553029, 569560, 569542, 553029, 45125, 24645, 74,
       24645, 569542, 45125, 24645, 24645, 67, 9602363461, 553029, 24645, 67, 9602363461,
       553029, 67, 553029, 569541, 41158, 553029, 569541, 41158, 4180, 9602363461,
       86573609027, 569541, 9602363461, 41158, 4180, 9602363461, 86573609027, 9602363461,
       41158, 553029, 86573609027, 4180, 9602363461, 553029, 9602363461, 553029, 553029,
       4298, 569560, 553029, 67, 553029, 4298, 553029, 67, 553029, 553029, 67, 24645,
       553029, 67, 24645, 67, 24645, 212, 24645, 212, 202, 202, 24645, 202, 24645, 24645]⟩,
   ⟨[[a,b,a,b,a,c,a,c,b,a,c,b]], .link lastLoop 12 [b,c] 9, 0,
      [741879875, 67, 553029, 674242627, 4184, 553029, 553029, 4166, 741896259, 67, 553029,
       157325125496901, 674242627, 4184, 553029, 944791621, 553029, 4166, 553029,
       157325125496901, 944791621, 553029, 944791621, 944791621, 553029, 4166, 944791621,
       674242627, 944791621, 4166, 944791621, 4166, 944791621, 674242627, 944791621, 553029,
       4166, 553029, 944791621, 553029, 74489923, 674242627, 553029, 4166, 553029, 553029,
       74489923, 24645, 674242627, 4163, 741896259, 4166, 553029, 74489923, 24645, 4163,
       741896259, 4166, 74489923, 24645, 121000964163, 24645, 69, 741896259, 4166, 24645,
       121000964163, 69, 4166, 741879875, 4166, 69, 24645, 4184, 4166, 741896259, 69, 24645,
       4184, 553029, 4166, 741896259, 553029, 741896259, 944791621, 674242627, 944791621,
       553029, 4163, 674242627, 553029, 4163, 24645, 674242627, 4163, 24645, 4163, 24645,
       157316467925061, 24645, 157316467925061, 945320005, 741879875, 945320005, 741879875,
       741879875]⟩,
   ⟨[], .link lastLoop 13 [b,c] 8, 0,
      [4163, 24645, 84, 24645, 24645, 69, 548934, 77, 24645, 24645, 84, 74, 24645, 69,
       548934, 111, 77, 24645, 74, 24645, 111, 74, 67, 24645, 111, 24645, 74, 24645, 24645,
       77, 111, 110, 24645, 24645, 24645, 67, 24645, 77, 110, 24645, 109, 24645, 67, 4184,
       24645, 77, 24645, 109, 67, 553029, 4184, 24645, 24645, 109, 553029, 553029, 553029,
       4184, 24645, 109, 553029, 4180, 553029, 24645, 553029, 24645, 553029, 4166, 24645,
       24645, 4184, 553029, 4166, 24645, 69, 24645, 4184, 24645, 69, 77, 24645, 4184, 24645,
       548934, 74, 74, 24645, 74, 24645, 67, 24645, 24645, 67, 553029, 24645, 67, 553029,
       67, 553029, 4180, 553029, 4180, 553029, 4170, 553029, 553029]⟩]

theorem done121_5 : fullCheck d121 lastLoop prior5 cert121_5 := by
  decide +kernel

def cert122_1 : List Step :=
  [⟨[[a,b,c,a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 10502149,
      []⟩,
   ⟨[], .link quad 3 [c,b,a,c] 3, 1,
      [71, 76, 71, 76, 41036, 41031, 41036, 135, 135, 135]⟩]

theorem done122_1 : fullCheck d122 quad prior1 cert122_1 := by
  decide +kernel

def cert122_2 : List Step :=
  [⟨[], .link fork4 3 [b,c,a,c] 2, 1,
      [41027, 9330765903, 41027, 9330765903, 9330765903, 5283907, 6860879, 73441347,
       73441347, 73441347]⟩]

theorem done122_2 : fullCheck d122 fork4 prior2 cert122_2 := by
  decide +kernel

def cert122_3 : List Step :=
  [⟨[[c,a,c,b,c,a]], .link hexagon 4 [c,b] 3, 5,
      [9330769987, 9263140931, 53316, 9263140931, 53316, 565380, 565379, 9263657027, 565380,
       565379, 565380, 58485356186427187877392451, 565380, 9263657027, 9263657027,
       9263657027]⟩,
   ⟨[], .link hexagon 5 [a,c] 4, 1,
      [45128, 144, 94, 45128, 144, 4168, 94, 4164, 4168, 4164, 4168, 4168, 132, 144, 144,
       80]⟩]

theorem done122_3 : fullCheck d122 hexagon prior3 cert122_3 := by
  decide +kernel

def cert122_4 : List Step :=
  [⟨[], .link necklace 5 [a,c] 2, 1,
      [72360003, 41029, 23239985884656836675, 72360003, 41029, 23239985884656836675, 41029,
       72888387, 5283909, 320711890317390393411, 5283909, 320711890317390393411, 5283909,
       23239985884656836675, 5251139, 5251139]⟩]

theorem done122_4 : fullCheck d122 necklace prior4 cert122_4 := by
  decide +kernel

def cert122_5 : List Step :=
  [⟨[[c,a,b,c,b,a,c,b]], .link lastLoop 13 [b,c] 9, 0,
      [4163, 84, 9263128643, 19856166655893572, 72368196, 1194674102339, 84, 6860867,
       19856166655893572, 72368196, 1194674102339, 9263128643, 9330765891, 6860867, 68,
       72368196, 72368196, 9263128643, 9330765891, 6860867, 68, 67, 72368196, 72368196,
       9263128643, 6860867, 72368196, 6836292, 72368196, 19856166655893572, 4228, 67,
       72368196, 6836292, 6836292, 19856166655893572, 4228, 67, 6836292, 6836292,
       19856166655893572, 67, 6836292, 72368196, 6836292, 72368196, 72368196, 6836292,
       72368196, 6836292, 9330774083, 4180, 72368196, 72368196, 72368196, 9330774083,
       72368196, 72368196, 72368196, 6836292, 72368196, 19856166655893572, 72368196,
       6836292, 19856166655893572, 1194674102339, 9263128643, 19856166655893572, 6836292,
       1194674102339, 9263128643, 72368196, 4164, 9263128643, 6856771, 4164, 6856771, 4163,
       132, 4163, 132, 4163, 9330765891, 4163, 84, 84, 9263136835, 9263136835, 6860867,
       6860867, 68]⟩,
   ⟨[], .link lastLoop 12 [b,c] 8, 0,
      [68, 67, 16453, 544837, 4165, 4228, 77, 67, 4180, 544837, 4165, 77, 4184, 4180, 4170,
       4166, 4165, 4184, 544837, 4170, 4164, 4166, 106, 4165, 20564, 544837, 4170, 4166,
       106, 4165, 20564, 4170, 4164, 141, 4165, 4166, 132, 4164, 141, 544837, 4165, 132,
       4163, 4164, 141, 544837, 4165, 4163, 141, 4248, 4165, 544837, 4248, 4230, 4165, 4165,
       540756, 4230, 170, 544837, 4165, 540756, 4230, 170, 4165, 4230, 77, 544837, 4165,
       4228, 77, 544837, 4228, 544837, 544837, 74, 4228, 544837, 74, 4228, 74, 67, 68, 67,
       68, 67, 67, 4180, 4180, 544837, 544837, 4170]⟩]

theorem done122_5 : fullCheck d122 lastLoop prior5 cert122_5 := by
  decide +kernel

def cert123_1 : List Step :=
  [⟨[[a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 103618199557,
      []⟩,
   ⟨[[a,b,c,a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 144719877,
      []⟩,
   ⟨[], .link quad 3 [c,b,a,c] 3, 1,
      [76, 77, 77, 4364, 41037, 4364, 41037, 76, 76, 76]⟩]

theorem done123_1 : fullCheck d123 quad prior1 cert123_1 := by
  decide +kernel

def cert123_2 : List Step :=
  []

theorem done123_2 : fullCheck d123 fork4 prior2 cert123_2 := by
  decide +kernel

def cert123_3 : List Step :=
  [⟨[], .link hexagon 5 [a,c] 4, 1,
      [4354, 130, 45192, 4354, 130, 45192, 4354, 4168, 130, 4168, 130, 4168, 130,
       23239425133861937218, 4168, 4354, 4354, 4354]⟩]

theorem done123_3 : fullCheck d123 hexagon prior3 cert123_3 := by
  decide +kernel

def cert123_4 : List Step :=
  [⟨[], .link necklace 5 [a,c] 2, 1,
      [4354, 45125, 258, 45125, 130, 45125, 553091, 553091, 261, 258, 261, 258, 261, 258,
       258, 4226]⟩]

theorem done123_4 : fullCheck d123 necklace prior4 cert123_4 := by
  decide +kernel

def cert123_5 : List Step :=
  [⟨[], .link lastLoop 11 [b,c] 9, 0,
      [4290, 67, 66, 4184, 258, 4230, 4226, 4290, 67, 66, 4226, 4184, 258, 4230, 67, 212,
       4226, 4184, 4230, 4229, 212, 74, 77, 4184, 4229, 4226, 74, 77, 24707, 4184, 553091,
       4226, 74, 24707, 4184, 553091, 77, 74, 194, 4166, 4184, 77, 4354, 194, 4166, 4162,
       4184, 4354, 4166, 4162, 4184, 194, 4163, 4166, 4165, 4184, 4162, 4165, 141, 4184,
       24707, 141, 553091, 4184, 4184, 24707, 141, 553091, 4184, 141, 4230, 4162, 258, 4226,
       4162, 4170, 258, 4170, 67, 4290, 67, 66, 4290, 67, 67, 212, 212, 4226, 4226, 74, 74,
       4354]⟩]

theorem done123_5 : fullCheck d123 lastLoop prior5 cert123_5 := by
  decide +kernel

def cert124_1 : List Step :=
  [⟨[[a,b,c,a,b,c]], .triple [a,b] [b,a] [c,a,b,c], 310047162377,
      []⟩,
   ⟨[], .link quad 3 [c,b,a,c] 3, 1,
      [76, 76, 73804, 73804]⟩]

theorem done124_1 : fullCheck d124 quad prior1 cert124_1 := by
  decide +kernel

def cert124_2 : List Step :=
  []

theorem done124_2 : fullCheck d124 fork4 prior2 cert124_2 := by
  decide +kernel

def cert124_3 : List Step :=
  [⟨[], .link hexagon 5 [a,c] 4, 1,
      [74056, 74056, 4168, 4168, 4168, 4168]⟩]

theorem done124_3 : fullCheck d124 hexagon prior3 cert124_3 := by
  decide +kernel

def cert124_4 : List Step :=
  [⟨[], .link necklace 5 [a,c] 2, 1,
      [78021, 78021, 78021, 1263933632645, 1263933632645, 1263933632645]⟩]

theorem done124_4 : fullCheck d124 necklace prior4 cert124_4 := by
  decide +kernel

def cert124_5 : List Step :=
  [⟨[[c,a,b,a,b,c,a,c,a,c,a,c,b,a,c,b]], .link lastLoop 11 [b,c] 9, 0,
      [323, 4184, 326, 323, 4184, 326, 323, 160615000711237, 4184, 326, 4229,
       160615000711237, 74, 77, 4184, 4229, 74, 77, 4184, 74, 4184, 77, 74, 1289703936134,
       4184, 77, 1289703936134, 4184, 1289703936134, 4184, 4419, 1289703936134,
       2553152371441733, 4184, 2553152371441733, 3820863440834637, 4184, 3820863440834637,
       4184, 4184, 3820863440834637, 4184, 3820863440834637, 326, 4170, 4170, 323, 323, 323,
       323, 160615000711237, 160615000711237, 74, 74]⟩,
   ⟨[[c,a,b,a,b,c,a,c,a,b,a,b,a,c,a,c,b,a,c,b]], .link lastLoop 12 [b,c] 9, 0,
      [4419, 4184, 326, 4419, 77619270, 4184, 9465990, 326, 77619270, 606277, 9465990,
       2554251883073605, 326, 606277, 2554251883073605, 326, 606277, 326, 2554251883073605,
       606277, 326, 2554251883073605, 21131608801685592, 326, 21131608801685592, 323, 326,
       21131608801685592, 323, 326, 21131608801685592, 163681153094, 4229, 326,
       163681153094, 4229, 326, 326, 4229, 4184, 326, 4229, 4184, 326, 606277, 606277, 323,
       323, 323, 323, 78147654, 78147654, 610373, 610373]⟩,
   ⟨[[c,a,b,a,b,c,a,c,b,a,c,b]], .link lastLoop 13 [b,a] 10, 0,
      [4163, 9870815302, 610630, 67, 9870815302, 74, 610630, 67, 74, 67, 610630, 78157, 74,
       67, 610630, 164000312107224, 78157, 74, 164000312107224, 78157, 67, 67, 67,
       1485910349, 598360, 1485910349, 598360, 9803178054, 2975365040447555, 1485910349,
       598360, 9803178054, 2975365040447555, 598360, 2975365040447555, 9803178054, 4298,
       610630, 67, 4298, 67, 67, 67, 67, 160615271243846, 160615271243846, 202, 202, 202]⟩,
   ⟨[], .link lastLoop 12 [b,c] 8, 0,
      [4419, 4229, 77, 4419, 340, 4229, 77, 4184, 340, 4170, 326, 4229, 4184, 4170, 326,
       4229, 4170, 326, 4229, 4170, 108, 4229, 326, 108, 4229, 323, 108, 4229, 323, 108,
       106, 4229, 106, 107, 4229, 4229, 107, 4229, 107, 4229, 107, 77, 4229, 77, 74, 74, 74,
       4419, 4419, 4419, 4419, 340, 340, 4170]⟩]

theorem done124_5 : fullCheck d124 lastLoop prior5 cert124_5 := by
  decide +kernel

theorem finish1 (x : Setting s quad) (b : ∀ u ∈ prior1, forbid (down s) u) : False := by
  obtain ⟨d,m,g⟩ := splitSigns x.counter.1.2.2
  simp only [diagrams,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fullSound x g b done111_1
  · exact fullSound x g b done112_1
  · exact fullSound x g b done121_1
  · exact fullSound x g b done122_1
  · exact fullSound x g b done123_1
  · exact fullSound x g b done124_1
  · exact fullSound x g b done011_1
  · exact fullSound x g b done101_1
  · exact fullSound x g b done110_1
  · exact fullSound x g b done012_1
  · exact fullSound x g b done102_1
  · exact fullSound x g b done120_1
  · exact fullSound x g b done001_1
  · exact fullSound x g b done010_1
  · exact fullSound x g b done100_1
  · exact fullSound x g b done000_1

theorem finish2 (x : Setting s fork4) (b : ∀ u ∈ prior2, forbid (down s) u) : False := by
  obtain ⟨d,m,g⟩ := splitSigns x.counter.1.2.2
  simp only [diagrams,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fullSound x g b done111_2
  · exact fullSound x g b done112_2
  · exact fullSound x g b done121_2
  · exact fullSound x g b done122_2
  · exact fullSound x g b done123_2
  · exact fullSound x g b done124_2
  · exact fullSound x g b done011_2
  · exact fullSound x g b done101_2
  · exact fullSound x g b done110_2
  · exact fullSound x g b done012_2
  · exact fullSound x g b done102_2
  · exact fullSound x g b done120_2
  · exact fullSound x g b done001_2
  · exact fullSound x g b done010_2
  · exact fullSound x g b done100_2
  · exact fullSound x g b done000_2

theorem finish3 (x : Setting s hexagon) (b : ∀ u ∈ prior3, forbid (down s) u) : False := by
  obtain ⟨d,m,g⟩ := splitSigns x.counter.1.2.2
  simp only [diagrams,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fullSound x g b done111_3
  · exact fullSound x g b done112_3
  · exact fullSound x g b done121_3
  · exact fullSound x g b done122_3
  · exact fullSound x g b done123_3
  · exact fullSound x g b done124_3
  · exact fullSound x g b done011_3
  · exact fullSound x g b done101_3
  · exact fullSound x g b done110_3
  · exact fullSound x g b done012_3
  · exact fullSound x g b done102_3
  · exact fullSound x g b done120_3
  · exact fullSound x g b done001_3
  · exact fullSound x g b done010_3
  · exact fullSound x g b done100_3
  · exact fullSound x g b done000_3

theorem finish4 (x : Setting s necklace) (b : ∀ u ∈ prior4, forbid (down s) u) : False := by
  obtain ⟨d,m,g⟩ := splitSigns x.counter.1.2.2
  simp only [diagrams,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fullSound x g b done111_4
  · exact fullSound x g b done112_4
  · exact fullSound x g b done121_4
  · exact fullSound x g b done122_4
  · exact fullSound x g b done123_4
  · exact fullSound x g b done124_4
  · exact fullSound x g b done011_4
  · exact fullSound x g b done101_4
  · exact fullSound x g b done110_4
  · exact fullSound x g b done012_4
  · exact fullSound x g b done102_4
  · exact fullSound x g b done120_4
  · exact fullSound x g b done001_4
  · exact fullSound x g b done010_4
  · exact fullSound x g b done100_4
  · exact fullSound x g b done000_4

theorem finish5 (x : Setting s lastLoop) (b : ∀ u ∈ prior5, forbid (down s) u) : False := by
  obtain ⟨d,m,g⟩ := splitSigns x.counter.1.2.2
  simp only [diagrams,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fullSound x g b done111_5
  · exact fullSound x g b done112_5
  · exact fullSound x g b done121_5
  · exact fullSound x g b done122_5
  · exact fullSound x g b done123_5
  · exact fullSound x g b done124_5
  · exact fullSound x g b done011_5
  · exact fullSound x g b done101_5
  · exact fullSound x g b done110_5
  · exact fullSound x g b done012_5
  · exact fullSound x g b done102_5
  · exact fullSound x g b done120_5
  · exact fullSound x g b done001_5
  · exact fullSound x g b done010_5
  · exact fullSound x g b done100_5
  · exact fullSound x g b done000_5

end Cases

end Erdos64

namespace Erdos64
open Letter
variable {G : Type} [Group G] {s : Letter → G}

theorem priorOne (h : Counter s) : ∀ u ∈ prior1, forbid (down s) u := by
  intro u m p hp
  have k := h.perm p (permInj hp)
  simp only [prior1,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · exact noDead k
  exact noSame k

theorem noQuadDown (h : Counter s) : forbid (down s) quad := by
  intro p hp e
  have k := h.perm p (permInj hp)
  exact finish1 ⟨k,e,noFour k rfl (by decide),fun a => by contradiction⟩ (priorOne k)

theorem priorTwo (h : Counter s) : ∀ u ∈ prior2, forbid (down s) u := by
  have l := noQuadDown h
  obtain ⟨a,b,c⟩ := forbidDown h l
  intro u m
  simp only [prior2,smallForms,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with (rfl | rfl | rfl) | rfl
  · exact a
  · exact b
  · exact c
  exact l

theorem noForkDown (h : Counter s) : forbid (down s) fork4 := by
  intro p hp e
  have k := h.perm p (permInj hp)
  exact finish2 ⟨k,e,noFour k rfl (by decide),fun _ => noQuadDown k⟩ (priorTwo k)

theorem extendPrior {us : List Word} {w : Word}
    (h : ∀ u ∈ us, forbid s u) (a : forbid s w) :
    ∀ u ∈ us ++ [w], forbid s u := by
  intro u m
  rcases List.mem_append.mp m with k | k
  · exact h _ k
  rwa [List.mem_singleton.mp k]

theorem priorThree (h : Counter s) : ∀ u ∈ prior3, forbid (down s) u :=
  extendPrior (priorTwo h) (noForkDown h)

theorem noHexDown (h : Counter s) : forbid (down s) hexagon := by
  intro p hp e
  have k := h.perm p (permInj hp)
  exact finish3 ⟨k,e,noHex k,fun a => by contradiction⟩ (priorThree k)

theorem priorFour (h : Counter s) : ∀ u ∈ prior4, forbid (down s) u :=
  extendPrior (priorThree h) (noHexDown h)

theorem noNeckDown (h : Counter s) : forbid (down s) necklace := by
  intro p hp e
  have k := h.perm p (permInj hp)
  exact finish4 ⟨k,e,noNeck k,fun a => by contradiction⟩ (priorFour k)

theorem priorFive (h : Counter s) : ∀ u ∈ prior5, forbid (down s) u :=
  extendPrior (priorFour h) (noNeckDown h)

theorem mustClose (h : Counter s) : value s loopA = 1 := by
  have e : value (down s) lastLoop = 1 := turnOne (projLoop h.1.2.2) 12
  have v : value s lastLoop = 1 := by
    by_contra n
    exact finish5 ⟨h,e,n,fun a => by contradiction⟩ (priorFive h)
  exact turnOne v 2

public theorem upper64 : Upper64 := by
  intro G _ s t d
  by_contra n
  have h : Counter s := ⟨t,d,fun k l m a => n ⟨k,l,m,a⟩⟩
  have j : Function.Injective cyclePerm := by
    intro x y
    cases x <;> cases y <;> simp [cyclePerm]
  exact noSplice h (spliceOne t.2.2 (mustClose h) (mustClose (h.perm cyclePerm j)))

end Erdos64
