import problems.erdos_112.ElevenStatement

namespace Ramsey112

inductive Trait
  | present (d : Sign) (i : Fin 5)
  | touch (d : Sign) (i j : Fin 5)
  | leaving (d : Sign) (i j : Fin 5)
  | joined (d : Sign) (i : Fin 5) (e : Sign) (k : Fin 5)
  deriving DecidableEq

def posts : List (Sign × Fin 5) := signs.flatMap fun d => (List.finRange 5).map fun i => (d, i)

def laterTwo {α : Type} : List α → List (α × α)
  | [] => []
  | a :: r => r.map (fun b => (a, b)) ++ laterTwo r

def traits : List Trait :=
  posts.map (fun r => .present r.1 r.2) ++
  posts.flatMap (fun r => (List.finRange 5).map fun j => .touch r.1 r.2 j) ++
  posts.flatMap (fun r => (List.finRange 5).map fun j => .leaving r.1 r.2 j) ++
  (laterTwo posts).map fun r => .joined r.1.1 r.1.2 r.2.1 r.2.2

def Trait.move (p q : Fin 5 → Fin 5) : Trait → Trait
  | .present d i => .present d (p i)
  | .touch d i j => .touch d (p i) (q j)
  | .leaving d i j => .leaving d (p i) (q j)
  | .joined d i e k =>
    if slot d (p i) < slot e (p k) then .joined d (p i) e (p k) else .joined e (p k) d (p i)

def orders : Nat → List (Fin 5) → List (List (Fin 5))
  | 0, _ => [[]]
  | n + 1, l => l.flatMap fun a => (orders n (l.erase a)).map (a :: ·)

def pick (o : List (Fin 5)) (i : Fin 5) : Fin 5 := o.getD i.val 0

def symmetries (M : Matrix55) : List (List (Fin 5) × List (Fin 5)) :=
  ((orders 5 (List.finRange 5)).flatMap fun p =>
    (orders 5 (List.finRange 5)).map fun q => (p, q)).filter fun s =>
      s ≠ (List.finRange 5, List.finRange 5) ∧ ∀ i j, M (pick s.1 i) (pick s.2 j) = M i j

def sideParts (M : Matrix55) (N : Names) (s : Side) :
    Emit (List (Fin 30 × Tally) × List (List (List Int))) := do
  let T ← gather outers fun x => do
    let t ← tally N s x
    pure (x, t)
  let parts ← gather (List.finRange 5) fun i => gather signs fun d => role M N s T i d
  let slack : Int := 17 - (triangles M : Int)
  between ((T.flatMap fun p => p.2.excess) ++ parts.flatten.flatten) slack slack
  pure (T, parts)

def missing (parts : List (List (List Int))) (d : Sign) (i : Fin 5) : Int :=
  ((parts.getD i.val []).getD (match d with | .backward => 0 | .forward => 1) []).getD 0 0

def express (N : Names) (parts : List (List (List Int))) : Trait → Emit Int
  | .present d i => pure (-missing parts d i)
  | .touch d i j => both (-missing parts d i) (N.adj (slot d i) (member .B j))
  | .leaving d i j => both (-missing parts d i) (N.arc (slot d i) (member .B j))
  | .joined d i e k => do
    let b ← both (-missing parts d i) (-missing parts e k)
    both b (N.adj (slot d i) (slot e k))

def notLess (l : List (Int × Int)) : Emit Unit := do
  let _ ← along l 1 fun pre (x, y) =>
    if x = y then pure pre
    else do
      clause [-pre, x, -y]
      let u ← either (-x) y
      both pre u
  pure ()

def foremost (M : Matrix55) (N : Names) (parts : List (List (List Int))) : Emit Unit :=
  if symmetries M = [] then pure ()
  else do
    let row ← gather traits (express N parts)
    let look (x : Trait) : Int := (((traits.zip row).find? fun p => p.1 = x).map (·.2)).getD 0
    each (symmetries M) fun s =>
      notLess (traits.map fun x => (look x, look (x.move (pick s.1) (pick s.2))))

def emitParts (M : Matrix55) : Emit (Names × List (List (List Int))) := do
  let t ← arcs
  let N := names M t.toArray
  triples N
  degrees N
  let S ← sideParts M N .A
  let _ ← side M N .B
  ordering M N S.1
  sixes M N
  pure (N, S.2)

def emitKept (M : Matrix55) : Emit Unit := do
  let r ← emitParts M
  foremost M r.1 r.2

def draftKept (M : Matrix55) : Draft := (emitKept M ⟨1, [[1]]⟩).2

def formulaKept (M : Matrix55) : List (List Int) := (draftKept M).clauses.reverse

def RefutedKept (m : Nat) : Prop := ¬ ∃ w, Satisfies w (formulaKept (decode m))

def SymmetryStatement : Prop :=
  FourInFifteen → GoodRoot → (∀ m ∈ masksFromEleven, Refuted m ∨ RefutedKept m) →
    ∀ G : Oriented 30, ¬ Candidate G

def SubsetStatement : Prop := ∀ M : Matrix55, ∀ c ∈ formula M, c ∈ formulaKept M

end Ramsey112
