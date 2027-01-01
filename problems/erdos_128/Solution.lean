module

public import problems.erdos_128.Statement

namespace Erdos128.Tripartite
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

def overlap (r u : V) := G.mean fun v => G.edge r v * G.edge u v
def reverseOverlap (r u : V) := G.mean fun v => G.edge v r * G.edge v u
def shared (r u : V) := G.overlap r u + G.reverseOverlap r u

def mark (i : Fin 3) (u : V) : ℝ := if G.col u = i then 1 else 0

theorem zero {u v : V} (h : G.col v ≠ G.col u + 1) : G.edge u v = 0 :=
  (G.binary u v).resolve_right (fun e => h (G.cyclic u v e))

def mass (i : Fin 3) := G.mean (G.mark i)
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

def joint (r u : V) := G.overlap r u * G.reverseOverlap r u
def correction (q : V → ℝ) := G.mean fun r => G.mean fun u => G.joint r u * q u ^ 2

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

def path (q : V → ℝ) (b c u : V) := G.edge u b * G.edge c u * q u
def potential (q : V → ℝ) (b c : V) := G.mean (G.path q b c)
def room := G.mean fun b => G.mass (G.col b + 1)

theorem expand_square (q : V → ℝ) :
    (G.mean fun b => G.mean fun c => G.potential q b c ^ 2) =
      G.mean fun r => G.mean fun u => G.joint r u * (q r * q u) := by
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

theorem square_bound (q : V → ℝ) :
    (G.mean fun b => G.mean fun c => G.potential q b c ^ 2) ≤ G.correction q := by
  have flip (r u : V) : G.joint r u = G.joint u r := by
    unfold joint overlap reverseOverlap
    congr 1 <;> exact G.congr fun _ => mul_comm _ _
  have nn (r u : V) : 0 ≤ G.joint r u :=
    mul_nonneg (G.positive fun _ => mul_nonneg (G.edge_nn _ _) (G.edge_nn _ _))
      (G.positive fun _ => mul_nonneg (G.edge_nn _ _) (G.edge_nn _ _))
  have point (r u : V) : 2 * (G.joint r u * (q r * q u)) ≤
      G.joint r u * q u ^ 2 + G.joint u r * q r ^ 2 := by
    rw [flip u r]
    nlinarith only [mul_nonneg (nn r u) (sq_nonneg (q r - q u))]
  have h := G.bound fun r => G.bound (point r)
  simp only [G.scale, G.plus] at h
  rw [G.swap (fun r u => G.joint u r * q r ^ 2)] at h
  rw [G.expand_square q]
  unfold correction
  linarith only [h]

def density := G.mean G.outDeg
def moment (q : V → ℝ) := G.mean fun u => G.outDeg u * G.inDeg u * q u

theorem path_mean (q : V → ℝ) :
    (G.mean fun b => G.mean (G.potential q b)) = G.moment q := by
  unfold potential path
  have inside (b : V) := G.swap (fun c u => G.edge u b * G.edge c u * q u)
  simp_rw [inside]
  rw [G.swap]
  simp only [G.times, G.scale]
  rfl

theorem tangent (q : V → ℝ) (t : ℝ) :
    2 * t * G.moment q - t ^ 2 * (G.room - G.density) ≤ G.correction q := by
  have point (b c : V) : 2 * t * G.potential q b c -
      t ^ 2 * (G.mark (G.col b + 1) c - G.edge b c) ≤ G.potential q b c ^ 2 := by
    by_cases h : G.col c = G.col b + 1 ∧ G.edge b c = 0
    · rw [mark, ite_eq_left h.1, h.2]
      nlinarith only [sq_nonneg (t - G.potential q b c)]
    have z : G.potential q b c = 0 := by
      have p (u : V) : G.path q b c u = 0 := by
        unfold path
        rcases G.binary u b with a | a <;> rcases G.binary c u with d | d <;>
          simp [a,d]
        have hu := G.cyclic u b a
        have hv := G.cyclic c u d
        have f := G.free b c u
        exact (h ⟨by omega, by simpa [a,d] using f⟩).elim
      unfold potential
      simp only [show G.path q b c = fun _ => (0 : ℝ) from funext p, G.constant]
    rcases G.binary b c with a | a
    · have hc : G.col c ≠ G.col b + 1 := fun e => h ⟨e,a⟩
      simp [z,mark,hc,a]
    simp [z,mark,G.cyclic b c a,a]
  have k := G.bound fun b => G.bound (point b)
  simp only [G.minus, G.scale, G.path_mean q] at k
  exact k.trans (G.square_bound q)

theorem avg_half : G.mean G.half = G.density := by
  have h : G.mean G.inDeg = G.mean G.outDeg := G.swap fun u v => G.edge v u
  unfold half density
  simp only [div_eq_mul_inv, G.times, G.plus, h]
  ring


structure Model (m : ℝ) : Prop where
  classes : ∀ i, G.mass i = 1 / 3
  reg : ∀ u, G.half u = m
  bal : ∀ u, 10 * |G.delta u| ≤ m

def Bad := ∀ f : V → ℝ, (∀ u, 0 ≤ f u ∧ f u ≤ 1) → 1 / 2 ≤ G.mean f →
  1 / 50 < G.inside f

variable {m : ℝ}

theorem edgeMass (M : G.Model m) : G.density = m := by
  rw [← G.avg_half]
  exact (G.congr M.reg).trans (G.constant m)

theorem dense (M : G.Model m) (bad : G.Bad) : 3 / 25 < m := by
  let f (i : Fin 3) (u : V) := G.mark i u + 1/2 * G.mark (i+1) u
  have test (i : Fin 3) : 1 / 50 < G.inside (f i) := by
    apply bad
    · intro u
      unfold f mark
      by_cases h : G.col u = i
      · have k : G.col u ≠ i + 1 := by omega
        simp only [ite_eq_left h, ite_eq_right k]
        norm_num
      simp only [ite_eq_right h]
      split <;> norm_num
    · unfold f
      rw [G.plus, G.scale]
      change 1 / 2 ≤ G.mass i + 1 / 2 * G.mass (i+1)
      rw [M.classes, M.classes]
      norm_num
  have cost (u v : V) :
      f 0 u * f 0 v * G.edge u v + f 1 u * f 1 v * G.edge u v +
      f 2 u * f 2 v * G.edge u v = 1 / 2 * G.edge u v := by
    rcases G.binary u v with h|h
    · simp [h]
    unfold f mark
    rw [G.cyclic u v h]
    generalize G.col u = i
    fin_cases i <;> norm_num [h]
  have e : G.inside (f 0) + G.inside (f 1) + G.inside (f 2) = 1 / 2 * m := by
    unfold inside
    simp only [← G.plus]
    simp only [cost, G.scale]
    rw [← G.edgeMass M]
    rfl
  linarith only [e,test 0,test 1,test 2]

theorem degree_bounds (M : G.Model m) (u : V) :
    9 / 10 * m ≤ G.outDeg u ∧ G.outDeg u ≤ 11 / 10 * m ∧
    9 / 10 * m ≤ G.inDeg u ∧ G.inDeg u ≤ 11 / 10 * m := by
  have a := M.reg u
  have b := M.bal u
  unfold half at a
  have c := le_abs_self (G.delta u)
  have d := neg_le_abs (G.delta u)
  unfold delta at b c d
  constructor <;> repeat' first | constructor | linarith

theorem deg_sq (M : G.Model m) (u : V) :
    G.outDeg u ^ 2 + G.inDeg u ^ 2 ≤ 101 / 50 * m ^ 2 ∧
    99 / 100 * m ^ 2 ≤ G.outDeg u * G.inDeg u := by
  have h : (10 * |G.delta u|) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by positivity) (M.bal u) 2
  rw [mul_pow, sq_abs] at h
  rw [← M.reg u] at h ⊢
  unfold half delta at *
  constructor <;> linarith only [h]

def row (r : V) := G.mean (G.shared r)

theorem row_avg (M : G.Model m) : G.mean G.row ≤ 101 / 50 * m ^ 2 := by
  unfold row
  rw [G.shared_mean]
  exact G.upper fun u => (G.deg_sq M u).1

theorem row_bounds (M : G.Model m) (r : V) :
    9 / 5 * m ^ 2 ≤ G.row r ∧ G.row r ≤ 11 / 5 * m ^ 2 := by
  have form : G.row r = G.mean fun u =>
      G.edge r u * G.inDeg u + G.edge u r * G.outDeg u := by
    unfold row shared overlap reverseOverlap inDeg outDeg
    rw [G.plus, G.swap, G.swap (fun u v => G.edge v r * G.edge v u)]
    simp only [G.scale, G.plus]
  have scaleRow (a : ℝ) :
      (G.mean fun u => G.edge r u * (a * m) + G.edge u r * (a * m)) = 2 * a * m ^ 2 := by
    simp only [← add_mul, G.times]
    change G.mean (G.adj r) * _ = _
    rw [G.adj_mean, M.reg]
    ring
  rw [form, show 9 / 5 * m ^ 2 = 2 * (9 / 10) * m ^ 2 by ring, ← scaleRow]
  constructor
  · apply G.bound
    intro u
    obtain ⟨a,_,c,_⟩ := G.degree_bounds M u
    exact add_le_add (mul_le_mul_of_nonneg_left c (G.edge_nn _ _))
      (mul_le_mul_of_nonneg_left a (G.edge_nn _ _))
  · rw [show 11 / 5 * m ^ 2 = 2 * (11 / 10) * m ^ 2 by ring, ← scaleRow]
    apply G.bound
    intro u
    obtain ⟨_,b,_,d⟩ := G.degree_bounds M u
    exact add_le_add (mul_le_mul_of_nonneg_left d (G.edge_nn _ _))
      (mul_le_mul_of_nonneg_left b (G.edge_nn _ _))

theorem other {r u : V} (h : G.col r ≠ G.col u) : G.shared r u = 0 := by
  unfold shared overlap reverseOverlap
  have f (v : V) : G.edge r v * G.edge u v = 0 := by
    by_cases a : G.col v = G.col u + 1
    · rw [G.zero (u := r) (v := v) (by omega), zero_mul]
    rw [G.zero a, mul_zero]
  have g (v : V) : G.edge v r * G.edge v u = 0 := by
    by_cases a : G.col u = G.col v + 1
    · rw [G.zero (u := v) (v := r) (by omega), zero_mul]
    rw [G.zero a, mul_zero]
  simp only [f,g,G.constant,add_zero]

def fill (r : V) (a : ℝ) (u : V) := G.mark (G.col r) u - a * G.shared r u
def selected (r : V) (a : ℝ) (u : V) := G.adj r u + G.fill r a u

theorem outside {r u : V} (a : ℝ) (h : G.col r ≠ G.col u) : G.fill r a u = 0 := by
  simp [fill,mark,G.other h,Ne.symm h]

theorem box (M : G.Model m) (r : V) (a : ℝ) (ha : 0 ≤ a) (cap : a * (2 * m) ≤ 1)
    (u : V) : 0 ≤ G.selected r a u ∧ G.selected r a u ≤ 1 := by
  unfold selected
  by_cases h : G.col r = G.col u
  · have e : G.adj r u = 0 := by
      unfold adj
      rw [G.zero (u := r) (v := u) (by omega),G.zero (u := u) (v := r) (by omega),zero_add]
    have k : 0 ≤ G.shared r u ∧ G.shared r u ≤ 2 * m := by
      rw [← G.same_sum h, ← M.reg u, ← G.adj_mean]
      constructor
      · apply G.positive
        intro v
        rcases G.sides r v with z|z <;> rcases G.sides u v with w|w <;> norm_num [z,w]
      · apply G.bound
        intro v
        rcases G.sides r v with z|z <;> rcases G.sides u v with w|w <;> norm_num [z,w]
    rw [e,zero_add,fill,mark,ite_eq_left h.symm]
    constructor <;> linarith only [cap,mul_nonneg ha k.1,mul_le_mul_of_nonneg_left k.2 ha]
  rw [G.outside a h,add_zero]
  rcases G.sides r u with z|z <;> norm_num [z]

theorem selected_cost (r : V) (a : ℝ) :
    G.inside (G.selected r a) =
      G.row r - a * G.mean fun u => G.shared r u ^ 2 := by
  have point (u v : V) :
      G.selected r a u * G.selected r a v * G.edge u v =
      G.fill r a u * (G.adj r v * G.edge u v) +
      G.fill r a v * (G.adj r u * G.edge u v) := by
    rcases G.binary u v with h|h
    · simp [h]
    have e : G.adj r u * G.adj r v = 0 := by
      rcases G.sides r u with z|z <;> rcases G.sides r v with w|w
      · simp [z]
      · simp [z]
      · simp [w]
      exact (G.independent h z w).elim
    have f : G.fill r a u * G.fill r a v = 0 := by
      by_cases c : G.col r = G.col u
      · have := G.cyclic u v h
        rw [G.outside a (show G.col r ≠ G.col v by omega),mul_zero]
      rw [G.outside a c,zero_mul]
    unfold selected
    rw [h]
    linarith only [e,f]
  have eq : G.inside (G.selected r a) =
      G.mean fun u => G.fill r a u * (G.mean fun v => G.adj r v * G.adj u v) := by
    unfold inside
    simp only [point, G.plus]
    rw [G.swap (fun u v => G.fill r a v * (G.adj r u * G.edge u v))]
    simp only [adj, mul_add, G.plus, G.scale]
  rw [eq, row, ← G.scale, ← G.minus]
  apply G.congr
  intro u
  by_cases h : G.col r = G.col u
  · rw [G.same_sum h, fill, mark, ite_eq_left h.symm]
    ring
  rw [G.outside a h, G.other h]
  ring

theorem lower_cost (M : G.Model m) (bad : G.Bad)
    (s : ℝ) (q : V → ℝ) (hs : 0 ≤ s)
    (cap : ∀ r, s * q r ^ 2 * (2 * m) ≤ 1)
    (size : ∀ r, s * q r ^ 2 * G.row r ≤ 2 * m - 1 / 6) :
    1 / 50 ≤ 101 / 50 * m ^ 2 - 4 * s * G.correction q := by
  have point (r : V) :
      1 / 50 ≤ G.row r - 4 * s * G.mean fun u => G.joint r u * q r ^ 2 := by
    have mass : 1 / 2 ≤ G.mean (G.selected r (s * q r ^ 2)) := by
      unfold selected fill
      rw [G.plus, G.minus, G.scale, G.adj_mean, M.reg]
      change 1 / 2 ≤ 2 * m + (G.mass (G.col r) - s * q r ^ 2 * G.row r)
      rw [M.classes]
      linarith only [size r]
    have cost := bad _ (G.box M r _ (mul_nonneg hs (sq_nonneg (q r))) (cap r)) mass
    rw [G.selected_cost] at cost
    apply cost.le.trans
    apply sub_le_sub_left
    rw [← G.scale, ← G.scale]
    apply G.bound
    intro u
    unfold joint shared
    nlinarith only [mul_nonneg (mul_nonneg hs (sq_nonneg (q r)))
      (sq_nonneg (G.overlap r u - G.reverseOverlap r u))]
  have flip (r u : V) : G.joint r u = G.joint u r := by
    unfold joint overlap reverseOverlap
    congr 1 <;> exact G.congr fun _ => mul_comm _ _
  have eq : (G.mean fun r => G.mean fun u => G.joint r u * q r ^ 2) = G.correction q := by
    rw [G.swap]
    exact G.congr fun u => G.congr fun r => by rw [flip]
  have h := G.lower point
  rw [G.minus, G.scale, eq] at h
  linarith only [G.row_avg M,h]

theorem inequality (M : G.Model m) (bad : G.Bad) (s t : ℝ) (q : V → ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (cap : ∀ r, s * q r ^ 2 * (2 * m) ≤ 1)
    (size : ∀ r, s * q r ^ 2 * G.row r ≤ 2 * m - 1 / 6)
    (paths : 49 / 50 * m ^ 2 ≤ G.moment q) :
    1 / 50 ≤ 101 / 50 * m ^ 2 -
      4 * s * (2 * t * (49 / 50 * m ^ 2) - t ^ 2 * (1 / 3 - m)) := by
  apply (G.lower_cost M bad s q hs cap size).trans
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have k := G.tangent q t
  have room_eq : G.room = 1 / 3 := by
    unfold room
    simp only [M.classes, G.constant]
  rw [room_eq, G.edgeMass M] at k
  exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left paths
    (show 0 ≤ 2 * t by positivity)) _) k

theorem high (M : G.Model m) (bad : G.Bad) (hi : 3 / 20 ≤ m) : False := by
  have hm : 0 < m := by linarith
  let s := 2 / 5 / m
  have hs : 0 ≤ s := by unfold s; positivity
  have se : s * m = 2 / 5 := div_mul_cancel₀ _ hm.ne'
  have cap (r : V) : s * (1 : ℝ) ^ 2 * (2 * m) ≤ 1 := by linarith only [se]
  have size (r : V) : s * (1 : ℝ) ^ 2 * G.row r ≤ 2 * m - 1 / 6 := by
    have a := mul_le_mul_of_nonneg_left (G.row_bounds M r).2 hs
    linarith only [a, congrArg (fun x : ℝ => x * m) se, hi]
  have paths : 49 / 50 * m ^ 2 ≤ G.moment (fun _ => 1) := by
    apply G.lower
    intro u
    linarith only [(G.deg_sq M u).2,sq_nonneg m]
  have h := G.inequality M bad s m (fun _ => 1) hs hm.le cap size paths
  rw [show 4 * s * (2 * m * (49 / 50 * m ^ 2) - m ^ 2 * (1 / 3 - m)) =
      4 * (s * m) * (2 * (49 / 50 * m ^ 2) - m * (1 / 3 - m)) by ring, se] at h
  nlinarith only [h,hi,sq_nonneg (m - 3 / 20)]

theorem medium (M : G.Model m) (bad : G.Bad) (hi : m ≤ 3 / 20) : False := by
  have lo := G.dense M bad
  have hm : 0 < m := by linarith
  let s := (m - 1 / 12) / m ^ 2
  let x (r : V) := G.row r / (2 * m ^ 2)
  let q (r : V) := (3 - x r) / 2
  have hs : 0 ≤ s := div_nonneg (by linarith) (sq_nonneg m)
  have se : s * m ^ 2 = m - 1 / 12 := div_mul_cancel₀ _ (by positivity)
  have xe (r : V) : x r * (2 * m ^ 2) = G.row r := div_mul_cancel₀ _ (by positivity)
  have range (r : V) : 9 / 10 ≤ x r ∧ x r ≤ 11 / 10 := by
    obtain ⟨a,b⟩ := G.row_bounds M r
    constructor
    · apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * m ^ 2)).mp
      rw [xe]
      linarith
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * m ^ 2)).mp
    rw [xe]
    linarith
  have cap (r : V) : s * q r ^ 2 * (2 * m) ≤ 1 := by
    have a : q r ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := by
      unfold q
      obtain ⟨a,b⟩ := range r
      nlinarith
    apply (mul_le_mul_iff_left₀ hm).mp
    have k := mul_le_mul_of_nonneg_left a (mul_nonneg hs (sq_nonneg m))
    linarith only [k,se,hi]
  have size (r : V) : s * q r ^ 2 * G.row r ≤ 2 * m - 1 / 6 := by
    have a : q r ^ 2 * x r ≤ 1 := by
      unfold q
      nlinarith only [mul_nonneg (sq_nonneg (x r - 1))
        (show 0 ≤ 4 - x r by linarith [(range r).2])]
    rw [← xe]
    linarith only [mul_le_mul_of_nonneg_left a (mul_nonneg hs (sq_nonneg m)),se]
  have avg : G.mean x ≤ 101 / 100 := by
    have b := G.row_avg M
    have a := G.congr xe
    rw [G.times] at a
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * m ^ 2)).mp
    linarith only [a,b]
  have paths : 49 / 50 * m ^ 2 ≤ G.moment q := by
    have b : 99 / 100 ≤ G.mean q := by
      unfold q
      simp only [div_eq_mul_inv, G.times, G.minus, G.constant]
      linarith only [avg]
    have k : 99 / 100 * m ^ 2 * G.mean q ≤ G.moment q := by
      rw [← G.scale]
      apply G.bound
      intro u
      apply mul_le_mul_of_nonneg_right (G.deg_sq M u).2
      unfold q
      linarith [(range u).2]
    linarith only [k,mul_le_mul_of_nonneg_left b (sq_nonneg m), sq_nonneg m]
  have h := G.inequality M bad s (3 / 5 * m) q hs (by positivity) cap size paths
  rw [show 4 * s * (2 * (3 / 5 * m) * (49 / 50 * m ^ 2) -
        (3 / 5 * m) ^ 2 * (1 / 3 - m)) =
      4 * (s * m ^ 2) * (192 / 125 * m - 3 / 25) by ring, se] at h
  nlinarith only [h,sq_nonneg (1031 * m - 124)]

theorem feasible (h : G.Eligible) :
    ∃ f : V → ℝ, (∀ u, 0 ≤ f u ∧ f u ≤ 1) ∧ 1 / 2 ≤ G.mean f ∧ G.inside f ≤ 1 / 50 := by
  obtain ⟨h₁,⟨D,h₂⟩,h₃⟩ := h
  have M : G.Model (D / 2) := by
    refine ⟨h₁, fun u => by rw [half,h₂], fun u => ?_⟩
    rw [delta,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h₂ u,h₃ u]
  by_contra! bad
  have b : G.Bad := fun f box mass => bad f box mass
  rcases le_total (D / 2) (3 / 20) with e|e
  · exact G.medium M b e
  exact G.high M b e

open scoped Classical

def bill (f g : V → ℝ) := ∑ u, ∑ v, f u * g v * G.edge u v

def move (a b : V) (t : ℝ) (f : V → ℝ) (u : V) :=
  f u + (if u = a then t else 0) - (if u = b then t else 0)

def price (f : V → ℝ) (u : V) := ∑ v, f v * (G.edge u v + G.edge v u)

theorem transfer (a b : V) (t : ℝ) (f : V → ℝ) (p : G.price f a ≤ G.price f b)
    (ht : 0 ≤ t) : G.bill (move a b t f) (move a b t f) ≤ G.bill f f := by
  let R (f : V → ℝ) (u : V) := ∑ v, f v * G.edge u v
  let C (f : V → ℝ) (u : V) := ∑ v, f v * G.edge v u
  have left (g : V → ℝ) :
      G.bill (move a b t f) g = G.bill f g + t * R g a - t * R g b := by
    have e (i : V) : (∑ u, ∑ v, if u = i then t * (g v * G.edge u v) else 0) = t * R g i := by
      rw [Finset.sum_comm]
      simp [R, Finset.mul_sum]
    simp only [bill, move, sub_mul, add_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc, e]
  have right : G.bill f (move a b t f) = G.bill f f + t * C f a - t * C f b := by
    simp only [bill, move, C, add_mul, sub_mul, mul_sub, mul_add, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum, mul_assoc, mul_left_comm t]
  have diag (i : V) : G.edge i i = 0 := G.zero (by omega)
  have rowChange (i : V) :
      R (move a b t f) i = R f i + t * G.edge i a - t * G.edge i b := by
    simp [R, move, sub_mul, add_mul, ite_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e (u : V) : G.price f u = R f u + C f u := by
    simp only [price, R, C, mul_add, Finset.sum_add_distrib]
  rw [e, e] at p
  rw [left, right, rowChange, rowChange, diag, diag]
  nlinarith only [mul_le_mul_of_nonneg_left p ht, mul_nonneg (sq_nonneg t) (G.edge_nn a b),
    mul_nonneg (sq_nonneg t) (G.edge_nn b a)]

def partials (f : V → ℝ) := Finset.univ.filter fun u => 0 < f u ∧ f u < 1

def Good (f : V → ℝ) :=
  (∀ u, 0 ≤ f u ∧ f u ≤ 1) ∧ (Fintype.card V : ℝ) / 2 ≤ ∑ u, f u ∧
    50 * G.bill f f ≤ (Fintype.card V : ℝ) ^ 2

theorem integralize {f : V → ℝ} (ok : G.Good f) :
    ∃ g, G.Good g ∧ (partials g).card ≤ 1 := by
  have ex : ∃ n, ∃ g, G.Good g ∧ (partials g).card = n := ⟨_,f,ok,rfl⟩
  obtain ⟨g, valid, eq⟩ := Nat.find_spec ex
  refine ⟨g,valid,?_⟩
  have never (a b : V) (ha : a ∈ partials g) (hb : b ∈ partials g) (hne : a ≠ b)
      (h : G.price g a ≤ G.price g b) : False := by
    simp only [partials, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    let t := min (1 - g a) (g b)
    have ht : 0 < t := lt_min (by linarith [ha.2]) hb.1
    have ua : t ≤ 1 - g a := min_le_left _ _
    have ub : t ≤ g b := min_le_right _ _
    let y := move a b t g
    have ea : y a = g a + t := by simp [y,move,hne]
    have eb : y b = g b - t := by simp [y,move,Ne.symm hne]
    have other (u : V) (p : u ≠ a) (q : u ≠ b) : y u = g u := by simp [y,move,p,q]
    have fy : G.Good y := by
      refine ⟨?_,?_,?_⟩
      · intro u
        by_cases p : u = a
        · rw [p,ea]
          constructor <;> linarith [ha.1]
        by_cases q : u = b
        · rw [q,eb]
          constructor <;> linarith [hb.2]
        rw [other u p q]
        exact valid.1 u
      · have s : ∑ u, y u = ∑ u, g u := by
          simp [y,move,Finset.sum_sub_distrib,Finset.sum_add_distrib]
        rw [s]
        exact valid.2.1
      · exact le_trans (mul_le_mul_of_nonneg_left (G.transfer a b t g h ht.le)
          (by norm_num)) valid.2.2
    have lt : partials y ⊂ partials g := by
      constructor
      · intro u hu
        by_cases p : u = a
        · simpa [partials,p] using ha
        by_cases q : u = b
        · simpa [partials,q] using hb
        simpa [partials,other u p q] using hu
      · intro sub
        have aa := sub (show a ∈ partials g by simp [partials,ha])
        have bb := sub (show b ∈ partials g by simp [partials,hb])
        simp only [partials,Finset.mem_filter,ea,eb] at aa bb
        rcases le_total (1 - g a) (g b) with z|z
        · have : t = 1 - g a := min_eq_left z
          linarith [aa.2.2]
        · have : t = g b := min_eq_right z
          linarith [bb.2.1]
    have k := Nat.find_min' ex (m := (partials y).card) ⟨y,fy,rfl⟩
    exact (Finset.card_lt_card lt).not_ge (eq.le.trans k)
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra h
  rcases le_total (G.price g a) (G.price g b) with p|p
  · exact never a b ha hb h p
  exact never b a hb ha (Ne.symm h) p

theorem take_full {g : V → ℝ} (ok : G.Good g) (one : (partials g).card ≤ 1) :
    ∃ S : Finset V, Fintype.card V / 2 ≤ S.card ∧
      50 * (∑ u ∈ S, ∑ v ∈ S, G.edge u v) ≤ (Fintype.card V : ℝ) ^ 2 := by
  let S := Finset.univ.filter fun u => g u = 1
  refine ⟨S,?_,?_⟩
  · have rem : (∑ u ∈ partials g, g u) < 1 := by
      rcases (partials g).eq_empty_or_nonempty with h|h
      · simp [h]
      obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (le_antisymm one (Finset.card_pos.mpr h))
      have a : u ∈ partials g := by simp [hu]
      rw [hu, Finset.sum_singleton]
      exact (Finset.mem_filter.mp a).2.2
    have total : ∑ u, g u ≤ (S.card : ℝ) + ∑ u ∈ partials g, g u := by
      rw [show (S.card : ℝ) = ∑ _u ∈ S, (1 : ℝ) by simp]
      unfold S partials
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      obtain ⟨a,b⟩ := ok.1 u
      split_ifs <;> grind
    have strict : (Fintype.card V : ℝ) < 2 * (S.card : ℝ) + 2 := by
      linarith only [ok.2.1,total,rem]
    have k : Fintype.card V < 2 * S.card + 2 := by exact_mod_cast strict
    omega
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 50)) ok.2.2
    unfold S bill
    simp only [Finset.sum_filter]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [show (if g u = 1 then ∑ v, (if g v = 1 then G.edge u v else 0) else 0) =
        ∑ v, (if g u = 1 then (if g v = 1 then G.edge u v else 0) else 0) by
          by_cases e : g u = 1 <;> simp [e]]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := mul_nonneg (mul_nonneg (ok.1 u).1 (ok.1 v).1) (G.edge_nn u v)
    split_ifs with a b
    · simp [a,b]
    · exact h
    · exact h

theorem uniform (h : G.Eligible) (hw : ∀ u, G.w u = (Fintype.card V : ℝ)⁻¹) :
    ∃ S : Finset V, Fintype.card V / 2 ≤ S.card ∧
      50 * (∑ u ∈ S, ∑ v ∈ S, G.edge u v) ≤ (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨f,box,volume,cost⟩ := G.feasible h
  let N : ℝ := Fintype.card V
  have hn : 0 < N := by
    have e := G.total
    simp only [hw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
    change N * N⁻¹ = 1 at e
    have z : N ≠ 0 := by intro k; simp [k] at e
    exact lt_of_le_of_ne (by unfold N; positivity) (Ne.symm z)
  have ok : G.Good f := by
    refine ⟨box,?_,?_⟩
    · simp only [mean,hw,← Finset.mul_sum] at volume
      change 1 / 2 ≤ N⁻¹ * ∑ u, f u at volume
      change N / 2 ≤ _
      field_simp at volume
      linarith
    · simp only [inside,mean,hw,← Finset.mul_sum] at cost
      change N⁻¹ * (N⁻¹ * G.bill f f) ≤ 1 / 50 at cost
      change _ ≤ N ^ 2
      field_simp at cost
      linarith
  obtain ⟨g,good,one⟩ := G.integralize ok
  exact G.take_full good one

end
end Erdos128.Tripartite

namespace Erdos128

public theorem weighted_half : WeightedHalf := by
  intro V inst G h
  exact G.feasible h

public theorem uniform_half : UniformHalf := by
  intro V inst G h hw
  exact G.uniform h hw

end Erdos128
