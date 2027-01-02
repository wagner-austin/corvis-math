import problems.erdos_112.Clauses
import problems.erdos_112.Table

namespace Ramsey112

def masks : List Nat :=
  level5 ++ level6 ++ level7 ++ level8 ++ level9 ++ level10 ++ level11 ++ level12 ++ level13 ++
  level14 ++ level15 ++ level16 ++ level17

def reverse (G : Oriented 30) : Oriented 30 where
  arc x y := G.arc y x
  asymmetric x y := G.asymmetric y x

def PatternStatement : Prop :=
  FourInFifteen → ∀ G : Oriented 30, Candidate G → (∀ v, 8 ≤ degree G v) →
    ∀ v, degree G v = 10 →
      ∃ H, (H = G ∨ H = reverse G) ∧ ∃ (name : Equiv.Perm (Fin 30)) (m : Nat), m ∈ masks ∧
        name root = v ∧ Rooted (decode m) (rename H name) ∧ triangles (decode m) ≤ 17 ∧
          ∃ w, Satisfies w (formula (decode m))

end Ramsey112
