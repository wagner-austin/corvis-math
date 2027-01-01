module

public import problems.erdos_23.Statement

namespace Erdos23.Tripartite
noncomputable section

variable {V : Type} [Fintype V] (G : Tripartite V)

theorem constant (c : ℝ) : (G.mean fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, G.total, one_mul]

theorem plus (f g : V → ℝ) :
    (G.mean fun u => f u + g u) = G.mean f + G.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem minus (f g : V → ℝ) :
    (G.mean fun u => f u - g u) = G.mean f - G.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem scale (c : ℝ) (f : V → ℝ) :
    (G.mean fun u => c * f u) = c * G.mean f := by
  simp only [mean, Finset.mul_sum, mul_left_comm c]

theorem times (f : V → ℝ) (c : ℝ) :
    (G.mean fun u => f u * c) = G.mean f * c := by
  simp only [mean, Finset.sum_mul, mul_assoc]

theorem swap (f : V → V → ℝ) :
    (G.mean fun u => G.mean fun v => f u v) = G.mean fun v => G.mean fun u => f u v := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem bound {f g : V → ℝ} (h : ∀ u, f u ≤ g u) : G.mean f ≤ G.mean g :=
  Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (G.nonneg u)

theorem congr {f g : V → ℝ} (h : ∀ u, f u = g u) : G.mean f = G.mean g :=
  congrArg G.mean (funext h)

theorem positive {f : V → ℝ} (h : ∀ u, 0 ≤ f u) : 0 ≤ G.mean f :=
  Finset.sum_nonneg fun u _ => mul_nonneg (G.nonneg u) (h u)

theorem lower {f : V → ℝ} {c : ℝ} (h : ∀ u, c ≤ f u) : c ≤ G.mean f :=
  (G.constant c).symm.le.trans (G.bound h)

theorem upper {f : V → ℝ} {c : ℝ} (h : ∀ u, f u ≤ c) : G.mean f ≤ c :=
  (G.bound h).trans (G.constant c).le

theorem edge_nn (u v : V) : 0 ≤ G.edge u v := by
  rcases G.binary u v with h | h <;> simp [h]

def adj (u v : V) := G.edge u v + G.edge v u

theorem sides (u v : V) : G.adj u v = 0 ∨ G.adj u v = 1 := by
  unfold adj
  rcases G.binary u v with h | h <;> rcases G.binary v u with k | k <;> simp [h, k]
  have := G.cyclic u v h
  have := G.cyclic v u k
  omega

theorem back {u v : V} (h : G.edge u v = 1) : G.edge v u = 0 := by
  have := G.sides u v
  unfold adj at this
  rcases this with z | z <;> linarith [G.edge_nn v u]

theorem turn {u v : V} (h : G.adj u v = 1) :
    G.edge u v = 1 ∨ G.edge v u = 1 := by
  unfold adj at h
  rcases G.binary u v with z | z
  · exact Or.inr (by linarith)
  exact Or.inl z

theorem independent {u v r : V} (h : G.edge u v = 1)
    (hu : G.adj r u = 1) (hv : G.adj r v = 1) : False := by
  have hc := G.cyclic u v h
  rcases G.turn hu with a | a <;> rcases G.turn hv with b | b
  · have := G.cyclic r u a
    have := G.cyclic r v b
    omega
  · simpa [h,a,b] using G.free r u v
  · have := G.cyclic u r a
    have := G.cyclic r v b
    omega
  · have := G.cyclic u r a
    have := G.cyclic v r b
    omega

def half (u : V) := (G.outDeg u + G.inDeg u) / 2
def delta (u : V) := (G.outDeg u - G.inDeg u) / 2

theorem half_nn (u : V) : 0 ≤ G.half u :=
  div_nonneg (add_nonneg (G.positive (G.edge_nn u))
    (G.positive fun v => G.edge_nn v u)) (by norm_num)

theorem adj_mean (u : V) : G.mean (G.adj u) = 2 * G.half u := by
  unfold adj half outDeg inDeg
  rw [G.plus]
  ring

def Bad : Prop := ∀ cut, 1 / 25 < G.lost cut

def residual (r u : V) : ℝ := 1 - G.adj r u

theorem small_degree (bad : G.Bad) (r : V) : G.half r ≤ 3 / 10 := by
  let S := G.residual r
  let d (u : V) := G.mean fun v => G.adj u v * S v
  let A (u v : V) := S u * (G.adj u v * S v)
  have sn (u : V) : 0 ≤ S u := by
    unfold S residual
    rcases G.sides r u with h | h <;> simp [h]
  have sy (u v : V) : A u v = A v u := by unfold A adj; ring
  have de (u : V) : G.mean (A u) = S u * d u := G.scale _ _
  have localBound (u v : V) :
      A u v * d u + A u v * d v ≤ A u v * G.mean S := by
    rcases G.sides u v with z | z
    · simp [A, z]
    have ad (w : V) : G.adj u w + G.adj v w ≤ 1 := by
      rcases G.sides w u with h | h <;> rcases G.sides w v with k | k
      all_goals try unfold adj at h k ⊢; linarith
      rcases G.turn z with e | e
      · exact (G.independent e h k).elim
      · exact (G.independent e k h).elim
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · unfold d
      rw [← G.plus]
      apply G.bound
      intro w
      rw [← add_mul]
      exact mul_le_of_le_one_left (sn w) (ad w)
    · unfold A
      rw [z, one_mul]
      exact mul_nonneg (sn u) (sn v)
  have sqBound := G.bound fun u => G.bound (localBound u)
  simp only [G.plus, G.times, de] at sqBound
  have flip : (G.mean fun u => G.mean fun v => A u v * d v) =
      G.mean fun v => S v * d v * d v := by
    rw [G.swap]
    apply G.congr
    intro v
    rw [G.times]
    congr 1
    rw [← de]
    exact G.congr fun u => sy u v
  rw [flip] at sqBound
  let cut := fun u => decide (G.adj r u = 1)
  let E (u v : V) : ℝ := if cut u = cut v then G.edge u v else 0
  have pair (u v : V) : A u v = E u v + E v u := by
    unfold A S residual E cut
    rcases G.sides r u with a | a <;> rcases G.sides r v with b | b <;>
      simp [a,b]
    · rfl
    rcases G.binary u v with h | h <;> rcases G.binary v u with k | k
    · simp [h,k]
    · exact (G.independent k b a).elim
    · exact (G.independent h a b).elim
    · exact (G.independent h a b).elim
  have loss : (G.mean fun u => S u * d u) = 2 * G.lost cut := by
    simp only [← de, show ∀ u, A u = fun v => E u v + E v u from fun u => funext (pair u),
      G.plus]
    rw [← G.swap E, two_mul]
    rfl
  have tangent := G.bound (f := fun u => 2 / 5 * (S u * d u) - 1 / 25 * S u)
    (g := fun u => S u * d u * d u) fun u => by
      nlinarith only [mul_nonneg (sn u) (sq_nonneg (d u - 1 / 5))]
  rw [G.minus, G.scale, G.scale] at tangent
  have total : G.mean S = 1 - 2 * G.half r := by
    unfold S residual
    rw [G.minus, G.constant, G.adj_mean]
  by_contra! h
  rw [loss, total] at tangent sqBound
  nlinarith only [h, bad cut, tangent, sqBound]

def prefer (u : V) : ℝ := if G.outDeg u ≤ G.inDeg u then 1 else 0

def split (i : Fin 3) (u : V) : Bool :=
  if G.col u = i then decide (G.outDeg u ≤ G.inDeg u) else decide (G.col u = i + 1)

theorem cheap (bad : G.Bad) :
    3 / 25 ≤ G.mean fun u => G.half u - |G.delta u| := by
  let L (i : Fin 3) (u v : V) := if G.split i u = G.split i v then G.edge u v else 0
  have cost (u v : V) : L 0 u v + L 1 u v + L 2 u v =
      G.prefer u * G.edge u v + G.edge u v * (1 - G.prefer v) := by
    rcases G.binary u v with z | z
    · simp [L,z]
    have c := G.cyclic u v z
    unfold L split prefer
    rw [c,z]
    generalize G.col u = j
    fin_cases j <;> by_cases a : G.outDeg u ≤ G.inDeg u <;>
      by_cases b : G.outDeg v ≤ G.inDeg v <;> norm_num [a,b]
  have id (u : V) : G.half u - |G.delta u| =
      G.prefer u * G.outDeg u + G.inDeg u * (1 - G.prefer u) := by
    unfold half delta prefer
    split
    · rw [abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith)]
      ring
  have e : G.lost (G.split 0) + G.lost (G.split 1) + G.lost (G.split 2) =
      G.mean fun u => G.half u - |G.delta u| := by
    unfold lost
    simp only [← G.plus]
    change (G.mean fun u => G.mean fun v => L 0 u v + L 1 u v + L 2 u v) = _
    simp only [cost, id, G.plus, G.scale]
    rw [G.swap (fun u v => G.edge u v * (1 - G.prefer v))]
    simp only [G.times]
    rfl
  rw [← e]
  linarith [bad (G.split 0), bad (G.split 1), bad (G.split 2)]

def overlap (r u : V) := G.mean fun v => G.edge r v * G.edge u v
def reverseOverlap (r u : V) := G.mean fun v => G.edge v r * G.edge v u
def shared (r u : V) := G.overlap r u + G.reverseOverlap r u

def rootCut (r u : V) : Bool :=
  if G.col r = G.col u then decide (G.shared r u ≤ G.half u) else decide (G.adj r u = 1)

def charge (r u v : V) : ℝ :=
  if G.col r = G.col u then
    if G.shared r u ≤ G.half u then G.adj r v else 1 - G.adj r v
  else 0

def mark (i : Fin 3) (u : V) : ℝ := if G.col u = i then 1 else 0

theorem zero {u v : V} (h : G.col v ≠ G.col u + 1) : G.edge u v = 0 :=
  (G.binary u v).resolve_right (fun e => h (G.cyclic u v e))

theorem paid (r u v : V) :
    (if G.rootCut r u = G.rootCut r v then G.edge u v else 0) =
    G.mark (G.col u + 2) r * G.edge u v - G.edge r u * G.edge u v -
      G.edge u v * G.edge v r +
      (G.charge r u v * G.edge u v + G.charge r v u * G.edge u v) := by
  rcases G.binary u v with h | h
  · simp [h]
  have hc := G.cyclic u v h
  unfold rootCut charge mark
  by_cases a : G.col r = G.col u
  · have b : G.col r ≠ G.col v := by omega
    have c : G.col r ≠ G.col u + 2 := by omega
    rw [G.zero (u := r) (v := u) (by omega), G.zero (u := v) (v := r) (by omega)]
    simp only [ite_eq_left a, ite_eq_right b, ite_eq_right c]
    rcases G.sides r v with j | j <;> by_cases k : G.shared r u ≤ G.half u <;>
      norm_num [k,j,h]
  by_cases b : G.col r = G.col v
  · have c : G.col r ≠ G.col u + 2 := by omega
    rw [G.zero (u := r) (v := u) (by omega), G.zero (u := v) (v := r) (by omega)]
    simp only [ite_eq_right a, ite_eq_left b, ite_eq_right c]
    rcases G.sides r u with j | j <;> by_cases k : G.shared r v ≤ G.half v <;>
      norm_num [k,j,h]
  have c : G.col r = G.col u + 2 := by omega
  have e : G.adj r u = G.edge r u := by
    unfold adj
    rw [G.zero (u := u) (v := r) (by omega),add_zero]
  have f : G.adj r v = G.edge v r := by
    unfold adj
    rw [G.zero (u := r) (v := v) (by omega),zero_add]
  rcases G.sides r u with j | j <;> rcases G.sides r v with k | k
  · norm_num [ite_eq_right a,ite_eq_right b,ite_eq_left c,h,← e,← f,j,k]
  · norm_num [ite_eq_right a,ite_eq_right b,ite_eq_left c,h,← e,← f,j,k]
  · norm_num [ite_eq_right a,ite_eq_right b,ite_eq_left c,h,← e,← f,j,k]
  · exact (G.independent h j k).elim

def pay (r u : V) := G.mean fun v => G.charge r u v * G.adj u v
def mass (i : Fin 3) := G.mean (G.mark i)
def base := G.mean fun u => G.mass (G.col u + 2) * G.outDeg u
def product := G.mean fun u => G.outDeg u * G.inDeg u

theorem root_mean :
    (G.mean fun r => G.lost (G.rootCut r)) =
    G.base - 2 * G.product + G.mean fun r => G.mean (G.pay r) := by
  have sum (r : V) : G.lost (G.rootCut r) =
      (G.mean fun u => G.mark (G.col u + 2) r * G.outDeg u) -
      (G.mean fun u => G.edge r u * G.outDeg u) -
      (G.mean fun v => G.inDeg v * G.edge v r) + G.mean (G.pay r) := by
    unfold lost
    simp only [G.paid, G.plus, G.minus, G.scale]
    rw [G.swap (fun u v => G.edge u v * G.edge v r),
      G.swap (fun u v => G.charge r v u * G.edge u v)]
    simp only [G.times]
    unfold pay adj outDeg inDeg
    simp only [mul_add, G.plus]
  simp only [sum, G.plus, G.minus]
  rw [G.swap, G.swap (fun r u => G.edge r u * G.outDeg u),
    G.swap (fun r v => G.inDeg v * G.edge v r)]
  simp only [G.times, G.scale]
  have e : (G.mean fun u => G.inDeg u * G.outDeg u) = G.product :=
    G.congr fun _ => mul_comm _ _
  change G.base - (G.mean fun u => G.inDeg u * G.outDeg u) -
    (G.mean fun u => G.inDeg u * G.outDeg u) + _ = _
  rw [e]
  ring

theorem same_sum {r u : V} (hc : G.col r = G.col u) :
    (G.mean fun v => G.adj r v * G.adj u v) = G.shared r u := by
  unfold shared overlap reverseOverlap
  rw [← G.plus]
  apply G.congr
  intro v
  unfold adj
  by_cases h : G.col v = G.col u + 1
  · rw [G.zero (u := v) (v := r) (by omega), G.zero (u := v) (v := u) (by omega)]
    ring
  rw [G.zero (u := r) (v := v) (by omega), G.zero h]
  ring

theorem pay_both (r u : V) :
    G.pay r u ≤ G.shared r u ∧ G.pay r u ≤ 2 * G.half u - G.shared r u := by
  by_cases c : G.col r = G.col u
  · by_cases h : G.shared r u ≤ G.half u
    · simp only [pay, charge, c, h, ↓reduceIte, G.same_sum c]
      constructor <;> linarith
    · simp only [pay, charge, c, h, ↓reduceIte, sub_mul, one_mul, G.minus,
        G.adj_mean, G.same_sum c]
      constructor <;> linarith
  have z : G.shared r u = 0 := by
    unfold shared overlap reverseOverlap
    have f (v : V) : G.edge r v * G.edge u v = 0 := by
      by_cases h : G.col v = G.col u + 1
      · rw [G.zero (u := r) (v := v) (by omega), zero_mul]
      rw [G.zero h, mul_zero]
    have g (v : V) : G.edge v r * G.edge v u = 0 := by
      by_cases h : G.col u = G.col v + 1
      · rw [G.zero (u := v) (v := r) (by omega), zero_mul]
      rw [G.zero h, mul_zero]
    simp only [f,g,G.constant,add_zero]
  simp only [pay, charge, c, ↓reduceIte, zero_mul, G.constant, z]
  constructor <;> linarith [G.half_nn u]

def invRoot (u : V) := (Real.sqrt (G.half u))⁻¹
def joint (r u : V) := G.overlap r u * G.reverseOverlap r u
def correction := G.mean fun r => G.mean fun u => G.joint r u * G.invRoot u ^ 2

theorem pay_cap (r u : V) :
    G.pay r u ≤ 2 * G.shared r u - 4 * (G.joint r u * G.invRoot u ^ 2) := by
  have f := G.positive (f := fun v => G.edge r v * G.edge u v)
    fun v => mul_nonneg (G.edge_nn _ _) (G.edge_nn _ _)
  have g := G.positive (f := fun v => G.edge v r * G.edge v u)
    fun v => mul_nonneg (G.edge_nn _ _) (G.edge_nn _ _)
  have lo : 0 ≤ G.shared r u := add_nonneg f g
  have hi : G.shared r u ≤ 2 * G.half u := by
    rw [← G.adj_mean]
    unfold shared overlap reverseOverlap
    rw [← G.plus]
    apply G.bound
    intro v
    exact add_le_add
      (mul_le_of_le_one_left (G.edge_nn _ _) (by rcases G.binary r v with h|h <;> simp [h]))
      (mul_le_of_le_one_left (G.edge_nn _ _) (by rcases G.binary v r with h|h <;> simp [h]))
  obtain ⟨a,b⟩ := G.pay_both r u
  rcases (G.half_nn u).eq_or_lt with e | e
  · simp [invRoot, ← e]
    linarith
  have j : 4 * G.joint r u ≤ G.shared r u ^ 2 := by
    unfold joint shared
    nlinarith only [sq_nonneg (G.overlap r u - G.reverseOverlap r u)]
  have h : G.pay r u * G.half u ≤ 2 * G.shared r u * G.half u - 4 * G.joint r u := by
    rcases le_total (G.shared r u) (G.half u) with h | h
    · nlinarith only [j, mul_le_mul_of_nonneg_right a e.le, mul_le_mul_of_nonneg_left h lo]
    · nlinarith only [j, mul_le_mul_of_nonneg_right b e.le,
        mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hi)]
  unfold invRoot
  rw [inv_pow, Real.sq_sqrt e.le]
  apply (mul_le_mul_iff_left₀ e).mp
  rw [sub_mul, mul_assoc 4, mul_assoc (G.joint r u), inv_mul_cancel₀ e.ne', mul_one]
  exact h

def squares := G.mean fun u => G.outDeg u ^ 2 + G.inDeg u ^ 2

theorem shared_mean : (G.mean fun r => G.mean (G.shared r)) = G.squares := by
  have paths (e : V → V → ℝ) :
      (G.mean fun r => G.mean fun u => G.mean fun v => e r v * e u v) =
        G.mean fun v => (G.mean fun u => e u v) ^ 2 := by
    have inner (r : V) := G.swap (fun u v => e r v * e u v)
    simp_rw [inner]
    simp only [G.scale]
    rw [G.swap]
    simp only [G.times, sq]
  unfold shared overlap reverseOverlap squares outDeg inDeg
  simp only [G.plus]
  rw [paths G.edge, paths (fun u v => G.edge v u), add_comm]

theorem necessary (bad : G.Bad) :
    1 / 25 ≤ G.base - 2 * G.product + 2 * G.squares - 4 * G.correction := by
  have h := G.lower fun r => (bad (G.rootCut r)).le
  rw [G.root_mean] at h
  have k := G.bound fun r => G.bound (G.pay_cap r)
  simp only [G.minus, G.scale, G.shared_mean] at k
  unfold correction
  linarith only [h,k]

def path (b c u : V) := G.edge u b * G.edge c u * G.invRoot u
def potential (b c : V) := G.mean (G.path b c)
def room := G.mean fun b => G.mass (G.col b + 1)

theorem expand_square :
    (G.mean fun b => G.mean fun c => G.potential b c ^ 2) =
      G.mean fun r => G.mean fun u => G.joint r u * (G.invRoot r * G.invRoot u) := by
  have twice (f g : V → ℝ) :
      G.mean f * G.mean g = G.mean fun u => G.mean fun v => f u * g v := by
    simp only [G.scale, G.times]
  have rearrange (F : V → V → V → V → ℝ) :
      (G.mean fun b => G.mean fun c => G.mean fun r => G.mean fun u => F b c r u) =
      G.mean fun r => G.mean fun u => G.mean fun b => G.mean fun c => F b c r u := by
    have move (f : V → V → V → ℝ) :
        (G.mean fun b => G.mean fun c => G.mean fun r => f b c r) =
        G.mean fun r => G.mean fun b => G.mean fun c => f b c r := by
      rw [G.swap (fun r b => G.mean fun c => f b c r)]
      exact G.congr fun b => G.swap (f b)
    rw [move (fun b c r => G.mean fun u => F b c r u)]
    exact G.congr fun r => move (fun b c u => F b c r u)
  simp only [potential, sq, twice]
  rw [rearrange]
  apply G.congr
  intro r
  apply G.congr
  intro u
  unfold joint overlap reverseOverlap
  rw [twice, ← G.times]
  apply G.congr
  intro b
  rw [← G.times]
  apply G.congr
  intro c
  unfold path
  ring

theorem square_bound :
    (G.mean fun b => G.mean fun c => G.potential b c ^ 2) ≤ G.correction := by
  have flip (r u : V) : G.joint r u = G.joint u r := by
    unfold joint overlap reverseOverlap
    congr 1 <;> exact G.congr fun _ => mul_comm _ _
  have nn (r u : V) : 0 ≤ G.joint r u :=
    mul_nonneg (G.positive fun _ => mul_nonneg (G.edge_nn _ _) (G.edge_nn _ _))
      (G.positive fun _ => mul_nonneg (G.edge_nn _ _) (G.edge_nn _ _))
  have point (r u : V) : 2 * (G.joint r u * (G.invRoot r * G.invRoot u)) ≤
      G.joint r u * G.invRoot u ^ 2 + G.joint u r * G.invRoot r ^ 2 := by
    rw [flip u r]
    nlinarith only [mul_nonneg (nn r u) (sq_nonneg (G.invRoot r - G.invRoot u))]
  have h := G.bound fun r => G.bound (point r)
  simp only [G.scale, G.plus] at h
  rw [G.swap (fun r u => G.joint u r * G.invRoot r ^ 2)] at h
  rw [G.expand_square]
  unfold correction
  linarith only [h]

def density := G.mean G.outDeg
def moment := G.mean fun u => G.outDeg u * G.inDeg u * G.invRoot u

theorem path_mean :
    (G.mean fun b => G.mean (G.potential b)) = G.moment := by
  unfold potential path
  have inside (b : V) := G.swap (fun c u => G.edge u b * G.edge c u * G.invRoot u)
  simp_rw [inside]
  rw [G.swap]
  simp only [G.times, G.scale]
  rfl

theorem tangent (t : ℝ) :
    2 * t * G.moment - t ^ 2 * (G.room - G.density) ≤ G.correction := by
  have point (b c : V) : 2 * t * G.potential b c -
      t ^ 2 * (G.mark (G.col b + 1) c - G.edge b c) ≤ G.potential b c ^ 2 := by
    by_cases h : G.col c = G.col b + 1 ∧ G.edge b c = 0
    · rw [mark, ite_eq_left h.1, h.2]
      nlinarith only [sq_nonneg (t - G.potential b c)]
    have z : G.potential b c = 0 := by
      have p (u : V) : G.path b c u = 0 := by
        unfold path
        rcases G.binary u b with a | a <;> rcases G.binary c u with d | d <;>
          simp [a,d]
        have hu := G.cyclic u b a
        have hv := G.cyclic c u d
        have f := G.free b c u
        exact (h ⟨by omega, by simpa [a,d] using f⟩).elim
      unfold potential
      simp only [show G.path b c = fun _ => (0 : ℝ) from funext p, G.constant]
    rcases G.binary b c with a | a
    · have hc : G.col c ≠ G.col b + 1 := fun e => h ⟨e,a⟩
      simp [z,mark,hc,a]
    simp [z,mark,G.cyclic b c a,a]
  have k := G.bound fun b => G.bound (point b)
  simp only [G.minus, G.scale, G.path_mean] at k
  exact k.trans G.square_bound

theorem masses : G.mass 0 + G.mass 1 + G.mass 2 = 1 := by
  unfold mass
  rw [← G.plus, ← G.plus]
  have h (u : V) : G.mark 0 u + G.mark 1 u + G.mark 2 u = 1 := by
    unfold mark
    generalize G.col u = i
    fin_cases i <;> norm_num
  simp only [h, G.constant]

theorem room_formula : G.room = G.mass 0 * G.mass 1 + G.mass 1 * G.mass 2 +
    G.mass 2 * G.mass 0 := by
  have h (u : V) : G.mass (G.col u + 1) =
      G.mark 0 u * G.mass 1 + G.mark 1 u * G.mass 2 + G.mark 2 u * G.mass 0 := by
    unfold mark
    generalize G.col u = i
    fin_cases i <;> norm_num
  unfold room
  simp only [h, G.plus, G.times]
  rfl

def skew (u : V) := (G.mass (G.col u + 2) - G.mass (G.col u + 1)) / 3

theorem skew_bound (u : V) :
    (G.skew u) ^ 2 ≤ 4 / 9 * (1 / 3 - G.room) := by
  have numeric (a b c : ℝ) (h : a+b+c=1) :
      ((c-b)/3)^2 ≤ 4 / 9 * (1 / 3 - (a*b+b*c+c*a)) := by
    rw [show c = 1 - a - b by linarith]
    nlinarith only [sq_nonneg (3*a-1)]
  have perm (i : Fin 3) :
      G.mass i + G.mass (i + 1) + G.mass (i + 2) = 1 ∧
      G.room = G.mass i * G.mass (i + 1) + G.mass (i + 1) * G.mass (i + 2) +
        G.mass (i + 2) * G.mass i := by
    rw [G.room_formula]
    fin_cases i <;> constructor <;> norm_num <;> linarith [G.masses]
  obtain ⟨e,h⟩ := perm (G.col u)
  rw [skew, h]
  exact numeric _ _ _ e

theorem adjust : G.base = 1 / 3 * G.density +
    G.mean fun u => G.skew u * (G.outDeg u - G.inDeg u) := by
  have coeff (i : Fin 3) : G.mass (i + 2) = 1 / 3 +
      (G.mass (i + 2) - G.mass (i + 1)) / 3 -
      (G.mass (i + 1 + 2) - G.mass (i + 1 + 1)) / 3 := by
    fin_cases i <;> norm_num <;> linarith [G.masses]
  have point (u v : V) : G.mass (G.col u + 2) * G.edge u v =
      1 / 3 * G.edge u v +
      (G.skew u * G.edge u v - G.skew v * G.edge u v) := by
    rcases G.binary u v with z | z
    · simp [z]
    unfold skew
    rw [G.cyclic u v z, z]
    linarith only [coeff (G.col u)]
  unfold base outDeg
  simp only [← G.scale, point, G.plus, G.minus]
  rw [G.swap (fun u v => G.skew v * G.edge u v)]
  simp only [mul_sub, G.minus, G.scale]
  rfl

theorem adjust_bound : G.base ≤ 1 / 3 * G.density +
    4 * (19 / 80) ^ 2 * (1 / 3 - G.room) + 2 * G.mean fun u => G.delta u ^ 2 := by
  have point (u : V) : G.skew u * (G.outDeg u - G.inDeg u) ≤
      4 * (19 / 80) ^ 2 * (1 / 3 - G.room) + 2 * G.delta u ^ 2 := by
    rw [show G.outDeg u - G.inDeg u = 2 * G.delta u by unfold delta; ring]
    nlinarith only [sq_nonneg (G.skew u - 2 * G.delta u), G.skew_bound u,
      sq_nonneg (G.skew u)]
  have h := G.bound point
  rw [G.plus, G.constant, G.scale] at h
  rw [G.adjust]
  linarith only [h]

theorem scalar (m d : ℝ) (hm : 0 ≤ m) (hu : m ≤ 3 / 10) (hd : 10 * |d| ≤ m) :
    2 * m ^ 2 + 8 * d ^ 2 - 19 / 10 * ((m ^ 2 - d ^ 2) * (Real.sqrt m)⁻¹) ≤
      9 / 1280 - 37 / 80 * m + 7 / 20 * |d| := by
  let x := Real.sqrt m
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = m := Real.sq_sqrt hm
  have hx1 : x ≤ 11 / 20 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  have inv : m * x⁻¹ = x := by
    by_cases h : x = 0
    · rw [← hx2, h]; norm_num
    rw [← hx2, sq, mul_assoc, mul_inv_cancel₀ h, mul_one]
  have hq : 0 ≤ 9 + 72 * x - 160 * x ^ 2 := by
    nlinarith only [hx1, mul_nonneg hx (sub_nonneg.mpr hx1)]
  have main : 2 * m ^ 2 - 19 / 10 * (m ^ 2 * x⁻¹) ≤ 9 / 1280 - 37 / 80 * m := by
    rw [sq m, mul_assoc m m, inv, ← hx2]
    nlinarith only [mul_nonneg (sq_nonneg (4*x-1)) hq]
  have sec : (8 + 19 / 10 * x⁻¹) * |d| ≤ 7 / 20 := by
    have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ 8 + 19 / 10 * x⁻¹ by positivity)
    nlinarith only [h, inv, hu, hx1]
  have penalty := mul_le_mul_of_nonneg_right sec (abs_nonneg d)
  rw [mul_assoc, ← sq, sq_abs] at penalty
  change 2 * m ^ 2 + 8 * d ^ 2 - 19 / 10 * ((m ^ 2 - d ^ 2) * x⁻¹) ≤ _
  linarith only [main, penalty]

theorem avg_half : G.mean G.half = G.density := by
  have h : G.mean G.inDeg = G.mean G.outDeg := G.swap fun u v => G.edge v u
  unfold half density
  simp only [div_eq_mul_inv, G.times, G.plus, h]
  ring

theorem conclude (bad : G.Bad)
    (bal : ∀ u, 10 * |G.outDeg u - G.inDeg u| ≤ G.outDeg u + G.inDeg u) : False := by
  have point (u : V) :
      2 * G.delta u ^ 2 - 2 * (G.outDeg u * G.inDeg u) +
        2 * (G.outDeg u ^ 2 + G.inDeg u ^ 2) -
        19 / 10 * (G.outDeg u * G.inDeg u * G.invRoot u) ≤
        9 / 1280 - 37 / 80 * G.half u + 7 / 20 * |G.delta u| := by
    have d : 10 * |G.delta u| ≤ G.half u := by
      rw [delta, half, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [bal u]
    have h := scalar _ _ (G.half_nn u) (G.small_degree bad u) d
    unfold half delta at h
    unfold invRoot half delta
    linarith only [h]
  have num := G.bound point
  simp only [G.plus, G.minus, G.constant, G.scale, G.avg_half] at num
  have a := G.necessary bad
  have b := G.adjust_bound
  have c := G.tangent (19 / 80)
  have d := G.cheap bad
  rw [G.minus, G.avg_half] at d
  unfold product squares at a
  rw [G.plus] at a
  unfold moment at c
  have e := G.positive (f := fun u => |G.delta u|) fun _ => abs_nonneg _
  linarith only [num,a,b,c,d,e]

end
end Erdos23.Tripartite

namespace Erdos23

public theorem near_balance : NearBalance := by
  intro V inst G h
  by_contra! bad
  exact G.conclude bad h

end Erdos23
