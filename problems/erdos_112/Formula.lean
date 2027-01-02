import problems.erdos_112.RemovedStatement

namespace Ramsey112

structure Draft where
  last : Nat
  clauses : List (List Int)

abbrev Emit := StateM Draft

def each {α : Type} (l : List α) (f : α → Emit Unit) : Emit Unit :=
  match l with
  | [] => pure ()
  | a :: r => do f a; each r f

def gather {α β : Type} (l : List α) (f : α → Emit β) : Emit (List β) :=
  match l with
  | [] => pure []
  | a :: r => do
    let b ← f a
    let s ← gather r f
    pure (b :: s)

def along {α β : Type} (l : List α) (b : β) (f : β → α → Emit β) : Emit β :=
  match l with
  | [] => pure b
  | a :: r => do
    let c ← f b a
    along r c f

def fresh : Emit Int := fun s => ((s.last + 1 : Nat), { s with last := s.last + 1 })

def clause (row : List Int) : Emit Unit := fun s =>
  if 1 ∈ row then ((), s)
  else ((), { s with clauses := row.filter (fun x => x ≠ -1) :: s.clauses })

def both (x y : Int) : Emit Int :=
  if x = -1 ∨ y = -1 then pure (-1)
  else if x = 1 then pure y
  else if y = 1 then pure x
  else do
    let p ← fresh
    clause [-p, x]
    clause [-p, y]
    clause [p, -x, -y]
    pure p

def either (x y : Int) : Emit Int := do
  let p ← both (-x) (-y)
  pure (-p)

def raise (x : Int) : List Int → Emit (List Int)
  | a :: b :: r => do
    let t ← both b x
    let c ← either a t
    let s ← raise x (b :: r)
    pure (c :: s)
  | r => pure r

def thresholds (row : List Int) (top : Nat) : Emit (List Int) :=
  along row (List.replicate top (-1) ++ [1]) (fun p x => raise x p)

def threshold (p : List Int) (top j : Nat) : Int := p.getD (top - j) 0

def between (row : List Int) (low high : Int) : Emit Unit :=
  let sure : Int := (row.filter (fun x => x = 1)).length
  let free := row.filter (fun x => x ≠ 1 ∧ x ≠ -1)
  let l := low - sure
  let u := high - sure
  if u < 0 ∨ l > free.length then clause []
  else if u = 0 then each free fun x => clause [-x]
  else if l = free.length then each free fun x => clause [x]
  else if l ≤ 0 ∧ u ≥ free.length then pure ()
  else do
    let top := u.toNat + 1
    let p ← thresholds free top
    if l > 0 then clause [threshold p top l.toNat]
    clause [-threshold p top top]

def written : List (Fin 30) := (List.finRange 30).filter fun x => x.val < 29
def outers : List (Fin 30) := (List.finRange 30).filter fun x => 10 ≤ x.val ∧ x.val < 29
def members (s : Side) : List (Fin 30) := (List.finRange 5).map (member s)
def pairs : List (Fin 30 × Fin 30) :=
  outers.flatMap fun i => (written.filter fun j => j < i).map fun j => (i, j)
def place (i j : Fin 30) : Nat := (i.val * (i.val - 1) - 90) / 2 + j.val

structure Names where
  arc : Fin 30 → Fin 30 → Int
  adj : Fin 30 → Fin 30 → Int

def crossing (M : Matrix55) (i j : Fin 30) : Bool :=
  if h : i.val < 5 ∧ 5 ≤ j.val ∧ j.val < 10 then M ⟨i.val, h.1⟩ ⟨j.val - 5, by omega⟩ else false

def names (M : Matrix55) (t : Array (Int × Int × Int)) : Names where
  arc i j :=
    if i.val < 10 ∧ j.val < 10 then (if crossing M i j then 1 else -1)
    else if j < i then (t.getD (place i j) (0, 0, 0)).1 else (t.getD (place j i) (0, 0, 0)).2.1
  adj i j :=
    if i.val < 10 ∧ j.val < 10 then (if crossing M i j || crossing M j i then 1 else -1)
    else if j < i then (t.getD (place i j) (0, 0, 0)).2.2
    else (t.getD (place j i) (0, 0, 0)).2.2

def arcs : Emit (List (Int × Int × Int)) := gather pairs fun _ => do
  let x ← fresh
  let y ← fresh
  clause [-x, -y]
  let z ← either x y
  pure (x, y, z)

def triples (N : Names) : Emit Unit :=
  each written fun i => each written fun j =>
    if i = j then pure () else each written fun k =>
      if i = k ∨ j = k then pure ()
      else clause [-N.arc i j, -N.arc j k, -N.arc i k]

def degrees (N : Names) : Emit Unit := each written fun i => do
  let rest := written.filter fun j => i ≠ j
  let a : Int := if i.val < 5 then 1 else 0
  let b : Int := if 5 ≤ i.val ∧ i.val < 10 then 1 else 0
  between (rest.map fun j => N.arc i j) (3 - b) (5 - b)
  between (rest.map fun j => N.arc j i) (3 - a) (5 - a)
  between (rest.map fun j => N.adj i j) (8 - (a + b)) (10 - (a + b))
  if 10 ≤ i.val then
    between ((rest.filter fun j => 10 ≤ j.val).map fun j => N.adj i j) 4 8

structure Tally where
  single : Int
  triple : Int
  excess : List Int

def tally (N : Names) (s : Side) (x : Fin 30) : Emit Tally := do
  let p ← thresholds ((members s).map fun j => N.adj x j) 5
  clause [threshold p 5 1]
  if s = .A ∧ 20 ≤ x.val then clause [threshold p 5 2]
  pure ⟨-threshold p 5 2, threshold p 5 3, [threshold p 5 3, threshold p 5 4, threshold p 5 5]⟩

def toward (N : Names) : Side → Sign → Fin 5 → Fin 30 → Int
  | .A, .forward, i, x => N.arc (member .A i) x
  | .A, .backward, i, x => N.arc x (member .A i)
  | .B, .forward, i, x => N.arc x (member .B i)
  | .B, .backward, i, x => N.arc (member .B i) x

def usedUp (M : Matrix55) (s : Side) (i : Fin 5) : Bool :=
  (List.finRange 5).any fun j => meets M s i j && crossDegree M (opposite s) j == 1

def signs : List Sign := [.backward, .forward]

def role (M : Matrix55) (N : Names) (s : Side) (T : List (Fin 30 × Tally)) (i : Fin 5)
    (d : Sign) : Emit (List Int) := do
  let missing ← fresh
  let one ← gather T fun (x, t) => do
    let v ← both t.single (toward N s d i x)
    if s = .A ∧ x ≠ slot d i then clause [-v]
    pure v
  if d = .forward ∧ usedUp M s i then clause [missing]
  if s = .A then
    let here := ((T.find? fun p => p.1 = slot d i).map fun p => p.2.single).getD 0
    clause [-missing, -here]
    clause [missing, here]
  between (one ++ [missing]) 1 1
  let first ← fresh
  let second ← fresh
  clause [-second, first]
  let target := capacity M s d i
  between ((T.map fun p => toward N s d i p.1) ++ [first, second]) target target
  if target = 0 then clause [missing]
  if target = 1 then clause [-first, missing]
  if target = 2 then clause [-second, missing]
  each ((List.finRange 5).filter fun j => i ≠ j) fun j => do
    let sub ← gather T fun (x, t) => do
      let u ← both (toward N s d i x) (N.adj x (member s j))
      both u (-t.triple)
    between (sub ++ [-missing]) 0 2
  pure [missing, first, second]

def side (M : Matrix55) (N : Names) (s : Side) : Emit (List (Fin 30 × Tally)) := do
  let T ← gather outers fun x => do
    let t ← tally N s x
    pure (x, t)
  let parts ← gather (List.finRange 5) fun i => gather signs fun d => role M N s T i d
  let slack : Int := 17 - (triangles M : Int)
  between ((T.flatMap fun p => p.2.excess) ++ parts.flatten.flatten) slack slack
  pure T

def key (N : Names) (x y z : Fin 30) : List Int :=
  ((members .A).map fun j => N.adj z j) ++ ((members .A).map fun j => N.arc z j) ++
  ((members .B).map fun j => N.adj z j) ++ ((members .B).map fun j => N.arc z j) ++
  ((outers.filter fun j => j ≠ x ∧ j ≠ y).map fun j => N.adj z j)

def notBelow (N : Names) (x y : Fin 30) (condition : Int) : Emit Unit := do
  let _ ← along ((key N x y x).zip (key N x y y)) condition fun pre (p, q) => do
    clause [-pre, p, -q]
    let u ← either (-p) q
    both pre u
  pure ()

def vacancy (T : List (Fin 30 × Tally)) (x : Fin 30) : Int :=
  -((T.find? fun p => p.1 = x).map fun p => p.2.single).getD 0

def ordering (M : Matrix55) (N : Names) (T : List (Fin 30 × Tally)) : Emit Unit := do
  each (outers.filter fun x => 20 ≤ x.val ∧ x.val < 28) fun x => notBelow N x (x + 1) 1
  each (outers.filter fun x => x.val < 20) fun x => do
    if triangles M ≤ 15 then
      each (outers.filter fun y => x < y ∧ y.val < 20) fun y => do
        let c ← both (vacancy T x) (vacancy T y)
        notBelow N x y c
    if triangles M < 17 then notBelow N x 20 (vacancy T x)

def nears : List (Fin 30) := (List.finRange 30).filter fun x => x.val < 10

def chosen (m : Nat) : List (Fin 30) := nears.filter fun x => m.testBit x.val

def crossed (M : Matrix55) (x y : Fin 30) : Bool := crossing M x y || crossing M y x

def apartNear (M : Matrix55) (s : List (Fin 30)) : Bool :=
  s.all fun x => s.all fun y => !crossed M x y

def choices {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, a :: r => (choices k r).map (a :: ·) ++ choices (k + 1) r

def laterPairs (f : Fin 30 → Fin 30 → Int) (g : Fin 30 → List Int) : List (Fin 30) → List Int
  | [] => []
  | a :: r => g a ++ r.map (f a) ++ laterPairs f g r

def sixes (M : Matrix55) (N : Names) : Emit Unit :=
  each [0, 2, 3, 4, 5] fun k =>
    each (((List.range 1024).map chosen).filter fun s => apartNear M s ∧ s.length = k) fun s => do
      let hit ← gather outers fun x => along s (-1) fun h j => either h (N.adj x j)
      let look (x : Fin 30) : Int := ((outers.zip hit).find? fun p => p.1 = x).map (·.2) |>.getD 0
      each (choices (if k = 0 then 5 else 6 - k) outers) fun t =>
        clause (laterPairs N.adj (fun x => if k = 0 then [] else [look x]) t)
      if k = 5 then
        each (nears.filter fun j => j ∉ s ∧ s.all fun i => !crossed M i j) fun _ => clause []

def emit (M : Matrix55) : Emit Unit := do
  let t ← arcs
  let N := names M t.toArray
  triples N
  degrees N
  let T ← side M N .A
  let _ ← side M N .B
  ordering M N T
  sixes M N

def draft (M : Matrix55) : Draft := (emit M ⟨1, [[1]]⟩).2

def formula (M : Matrix55) : List (List Int) := (draft M).clauses.reverse

def decode (mask : Nat) : Matrix55 := fun i j => mask.testBit (5 * i.val + j.val)

def holds (v : Nat → Bool) (x : Int) : Bool := if 0 < x then v x.natAbs else !v x.natAbs

def Satisfies (v : Nat → Bool) (f : List (List Int)) : Prop :=
  ∀ c ∈ f, ∃ x ∈ c, holds v x = true

def ClauseStatement : Prop :=
  ∀ (M : Matrix55) (G : Oriented 30), NoTransitive G → Rooted M G → Labelled G M → Removed G →
    ∃ v, Satisfies v (formula M)

end Ramsey112
