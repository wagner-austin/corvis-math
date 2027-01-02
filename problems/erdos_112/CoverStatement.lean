import problems.erdos_112.SymmetryStatement

namespace Ramsey112

def leafFormula (f : List (List Int)) (p : List Int) : List (List Int) := p.map (fun x => [x]) ++ f

def LeafRefuted (f : List (List Int)) (p : List Int) : Prop := ¬ ∃ w, Satisfies w (leafFormula f p)

def assume (x : Int) (l : List (List Int)) : List (List Int) :=
  (l.filter fun p => !p.contains (-x)).map fun p => p.filter fun y => y != x

def covers : Nat → List (List Int) → Bool
  | _, [] => false
  | _, [] :: _ => true
  | 0, _ => false
  | n + 1, (x :: p) :: r =>
    if x = 0 then false
    else covers n (assume x ((x :: p) :: r)) && covers n (assume (-x) ((x :: p) :: r))

def CoverStatement : Prop :=
  ∀ (m depth : Nat) (leaves : List (List Int)), covers depth leaves = true →
    (∀ p ∈ leaves, LeafRefuted (formula (decode m)) p ∨ LeafRefuted (formulaKept (decode m)) p) →
      RefutedKept m

end Ramsey112
