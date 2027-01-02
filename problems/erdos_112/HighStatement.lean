import problems.erdos_112.ElevenStatement

namespace Ramsey112

def Few {n : Nat} (H : Oriented n) (k : Nat) : Prop :=
  ∀ s : List (Fin n), s.Nodup → Independent H s → s.length ≤ k

def arcCount {n : Nat} (H : Oriented n) : Nat :=
  (Finset.univ.filter fun p : Fin n × Fin n => H.arc p.1 p.2 = true).card

def Least (n k e : Nat) : Prop :=
  ∀ H : Oriented n, NoTransitive H → Few H k → e ≤ arcCount H

def NoGraph (n k : Nat) : Prop := ∀ H : Oriented n, NoTransitive H → ¬ Few H k

def NoSeven : Prop := ∀ G : Oriented 30, Candidate G → ∀ v, degree G v ≠ 7

def HighStatement : Prop :=
  NoGraph 23 4 → NoSeven → Least 21 4 77 → Least 20 4 68 →
    ∀ G : Oriented 30, Candidate G →
      (∀ v, 8 ≤ degree G v) ∧ 8 ≤ (Finset.univ.filter fun v => degree G v = 10).card

end Ramsey112
