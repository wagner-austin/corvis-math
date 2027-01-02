import problems.erdos_112.PatternStatement

namespace Ramsey112

def masksFromEleven : List Nat :=
  level11 ++ level12 ++ level13 ++ level14 ++ level15 ++ level16 ++ level17

def through (G : Oriented 30) (v : Fin 30) : Nat :=
  (Finset.univ.filter fun p : Fin 30 × Fin 30 =>
    G.arc v p.1 = true ∧ G.arc p.1 p.2 = true ∧ G.arc p.2 v = true).card

def GoodRoot : Prop :=
  ∀ G : Oriented 30, Candidate G →
    (∀ v, 8 ≤ degree G v) ∧ ∃ v, degree G v = 10 ∧ 11 ≤ through G v

def Refuted (m : Nat) : Prop := ¬ ∃ w, Satisfies w (formula (decode m))

def ElevenStatement : Prop :=
  FourInFifteen → GoodRoot → (∀ m ∈ masksFromEleven, Refuted m) → ∀ G : Oriented 30, ¬ Candidate G

end Ramsey112
