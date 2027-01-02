import problems.nine_quarters.Requests
open SimpleGraph Finset
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

def FitsPair5 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 5) ∧
  (x1 ≠ x2) ∧
  (x1 ≠ x3) ∧
  (x1 ≠ x4) ∧
  (x2 ≠ x3) ∧
  (x2 ≠ x4) ∧
  (x3 ≠ x4) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x2 t → G.degree t ≠ 3)

def FitsPair5FF (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 x6 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 5) ∧
  (G.degree x5 = 4) ∧
  (G.degree x6 = 4) ∧
  (x0 ≠ x5) ∧
  (x0 ≠ x6) ∧
  (x1 ≠ x2) ∧
  (x1 ≠ x3) ∧
  (x1 ≠ x4) ∧
  (x2 ≠ x3) ∧
  (x2 ≠ x4) ∧
  (x3 ≠ x4) ∧
  (x3 ≠ x5) ∧
  (x3 ≠ x6) ∧
  (x4 ≠ x5) ∧
  (x4 ≠ x6) ∧
  (x5 ≠ x6) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x1 x5) ∧
  (G.Adj x1 x6) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x2 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x5 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x6 t → G.degree t ≠ 3)

def FitsPair6 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 6) ∧
  (x1 ≠ x3) ∧
  (x1 ≠ x4) ∧
  (x2 ≠ x3) ∧
  (x2 ≠ x4) ∧
  (x3 ≠ x4) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (¬ G.Adj x1 x2) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3)

def FitsTwoOut (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 x6 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 5) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (x0 ≠ x5) ∧
  (x0 ≠ x6) ∧
  (x1 ≠ x2) ∧
  (x1 ≠ x5) ∧
  (x1 ≠ x6) ∧
  (x2 ≠ x5) ∧
  (x2 ≠ x6) ∧
  (x3 ≠ x4) ∧
  (x3 ≠ x6) ∧
  (x4 ≠ x5) ∧
  (x5 ≠ x6) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x3 x5) ∧
  (G.Adj x4 x6) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x2 t → G.degree t ≠ 3)

def FitsBothOut (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 x6 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 5) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (x0 ≠ x5) ∧
  (x0 ≠ x6) ∧
  (x1 ≠ x2) ∧
  (x1 ≠ x5) ∧
  (x1 ≠ x6) ∧
  (x2 ≠ x5) ∧
  (x2 ≠ x6) ∧
  (x3 ≠ x4) ∧
  (x4 ≠ x5) ∧
  (x4 ≠ x6) ∧
  (x5 ≠ x6) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x3 x5) ∧
  (G.Adj x3 x6) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x2 t → G.degree t ≠ 3)

def FitsOut3 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 5) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (G.degree x5 = 3) ∧
  (x1 ≠ x2) ∧
  (x3 ≠ x4) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x3 x5) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x2 t → G.degree t ≠ 3)

def FitsOut4 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 5) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (G.degree x5 = 4) ∧
  (x0 ≠ x5) ∧
  (x1 ≠ x2) ∧
  (x3 ≠ x4) ∧
  (x4 ≠ x5) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x3 x5) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x2 t → G.degree t ≠ 3)

def FitsTwist (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 6) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (x3 ≠ x4) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (¬ G.Adj x1 x2) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3)

def FitsNear (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 6) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (x0 ≠ x5) ∧
  (x1 ≠ x5) ∧
  (x2 ≠ x5) ∧
  (x3 ≠ x4) ∧
  (x4 ≠ x5) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x1 x3) ∧
  (G.Adj x1 x4) ∧
  (G.Adj x2 x3) ∧
  (G.Adj x2 x4) ∧
  (G.Adj x3 x5) ∧
  (¬ G.Adj x1 x2) ∧
  (¬ G.Adj x1 x5) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3)

def FitsOuter4 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 6) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (G.degree x5 = 4) ∧
  (x0 ≠ x5) ∧
  (x3 ≠ x4) ∧
  (x4 ≠ x5) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x1 x3) ∧
  (G.Adj x1 x4) ∧
  (G.Adj x2 x3) ∧
  (G.Adj x2 x4) ∧
  (G.Adj x3 x5) ∧
  (¬ G.Adj x1 x2) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3)

def FitsTw (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 6) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (x0 ≠ x5) ∧
  (x1 ≠ x5) ∧
  (x2 ≠ x5) ∧
  (x3 ≠ x4) ∧
  (x4 ≠ x5) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x1 x3) ∧
  (G.Adj x1 x4) ∧
  (G.Adj x2 x3) ∧
  (G.Adj x2 x4) ∧
  (G.Adj x3 x5) ∧
  (¬ G.Adj x1 x2) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x3 t → G.degree t ≠ 3)

def FitsLFaway (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 6) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 5) ∧
  (G.degree x5 = 3) ∧
  (G.degree x6 = 4) ∧
  (G.degree x7 = 4) ∧
  (x0 ≠ x6) ∧
  (x0 ≠ x7) ∧
  (x1 ≠ x4) ∧
  (x3 ≠ x6) ∧
  (x3 ≠ x7) ∧
  (x6 ≠ x7) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x1 x6) ∧
  (G.Adj x1 x7) ∧
  (G.Adj x4 x5) ∧
  (¬ G.Adj x1 x2) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x6 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x7 t → G.degree t ≠ 3)

def FitsLFedge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 x6 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 6) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 5) ∧
  (G.degree x5 = 3) ∧
  (G.degree x6 = 4) ∧
  (x0 ≠ x6) ∧
  (x1 ≠ x4) ∧
  (x3 ≠ x6) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x1 x3) ∧
  (G.Adj x1 x6) ∧
  (G.Adj x4 x5) ∧
  (¬ G.Adj x1 x2) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x3 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x6 t → G.degree t ≠ 3)

def FitsLFmore (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 6) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 5) ∧
  (G.degree x5 = 3) ∧
  (G.degree x6 = 4) ∧
  (x0 ≠ x6) ∧
  (x0 ≠ x7) ∧
  (x1 ≠ x4) ∧
  (x1 ≠ x7) ∧
  (x2 ≠ x7) ∧
  (x3 ≠ x6) ∧
  (x4 ≠ x7) ∧
  (x5 ≠ x7) ∧
  (x6 ≠ x7) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x1 x3) ∧
  (G.Adj x1 x6) ∧
  (G.Adj x3 x7) ∧
  (G.Adj x4 x5) ∧
  (¬ G.Adj x1 x2) ∧
  (¬ G.Adj x1 x7) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x3 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x6 t → G.degree t ≠ 3)

def FitsLF5 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 6) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 5) ∧
  (G.degree x5 = 3) ∧
  (G.degree x6 = 4) ∧
  (G.degree x7 = 5) ∧
  (x0 ≠ x6) ∧
  (x1 ≠ x4) ∧
  (x1 ≠ x7) ∧
  (x3 ≠ x6) ∧
  (x4 ≠ x7) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x1 x3) ∧
  (G.Adj x1 x6) ∧
  (G.Adj x3 x7) ∧
  (G.Adj x4 x5) ∧
  (¬ G.Adj x1 x2) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x3 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x6 t → G.degree t ≠ 3)

def FitsLFat (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) : Prop :=
  (G.degree x0 = 4) ∧
  (G.degree x1 = 5) ∧
  (G.degree x2 = 6) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 5) ∧
  (G.degree x5 = 3) ∧
  (G.degree x6 = 4) ∧
  (x0 ≠ x6) ∧
  (x0 ≠ x7) ∧
  (x1 ≠ x4) ∧
  (x1 ≠ x7) ∧
  (x2 ≠ x7) ∧
  (x3 ≠ x6) ∧
  (x4 ≠ x7) ∧
  (x5 ≠ x7) ∧
  (x6 ≠ x7) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x1 x3) ∧
  (G.Adj x1 x6) ∧
  (G.Adj x3 x7) ∧
  (G.Adj x4 x5) ∧
  (¬ G.Adj x1 x2) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x3 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x6 t → G.degree t ≠ 3)

def FitsLinks (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 : Fin n) : Prop :=
  (G.degree x0 = 5) ∧
  (G.degree x1 = 4) ∧
  (G.degree x2 = 4) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (x1 ≠ x2) ∧
  (x1 ≠ x3) ∧
  (x1 ≠ x4) ∧
  (x1 ≠ x5) ∧
  (x2 ≠ x3) ∧
  (x2 ≠ x4) ∧
  (x2 ≠ x5) ∧
  (x3 ≠ x4) ∧
  (x3 ≠ x5) ∧
  (x4 ≠ x5) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x0 x5) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x2 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x3 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x4 t → G.degree t ≠ 3)

def LinkOne (G : SimpleGraph (Fin n)) (x1 x2 x3 x4 x5 : Fin n) : Prop :=
  G.Adj x1 x2 ∧ G.Adj x1 x3 ∧ G.Adj x2 x5 ∧ G.Adj x3 x5 ∧ ¬ G.Adj x1 x4 ∧ ¬ G.Adj x1 x5 ∧ ¬ G.Adj x2 x3 ∧ ¬ G.Adj x2 x4 ∧ ¬ G.Adj x3 x4

def LinkTwo (G : SimpleGraph (Fin n)) (x1 x2 x3 x4 x5 : Fin n) : Prop :=
  G.Adj x1 x2 ∧ G.Adj x1 x5 ∧ G.Adj x2 x5 ∧ G.Adj x3 x5 ∧ ¬ G.Adj x1 x3 ∧ ¬ G.Adj x1 x4 ∧ ¬ G.Adj x2 x3 ∧ ¬ G.Adj x2 x4 ∧ ¬ G.Adj x3 x4 ∧ ¬ G.Adj x4 x5

def FitsFiveL2 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 : Fin n) : Prop :=
  (G.degree x0 = 5) ∧
  (G.degree x1 = 4) ∧
  (G.degree x2 = 4) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (G.degree x5 = 5) ∧
  (x1 ≠ x3) ∧
  (x1 ≠ x4) ∧
  (x2 ≠ x3) ∧
  (x2 ≠ x4) ∧
  (x3 ≠ x4) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x0 x5) ∧
  (G.Adj x1 x2) ∧
  (G.Adj x1 x5) ∧
  (G.Adj x2 x5) ∧
  (G.Adj x3 x5) ∧
  (¬ G.Adj x1 x3) ∧
  (¬ G.Adj x1 x4) ∧
  (¬ G.Adj x2 x3) ∧
  (¬ G.Adj x2 x4) ∧
  (¬ G.Adj x3 x4) ∧
  (¬ G.Adj x4 x5) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x2 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x3 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x4 t → G.degree t ≠ 3)

def FitsFiveAll (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 : Fin n) : Prop :=
  (G.degree x0 = 5) ∧
  (G.degree x1 = 4) ∧
  (G.degree x2 = 4) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (G.degree x5 = 5) ∧
  (x1 ≠ x2) ∧
  (x1 ≠ x3) ∧
  (x1 ≠ x4) ∧
  (x2 ≠ x3) ∧
  (x2 ≠ x4) ∧
  (x3 ≠ x4) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x0 x5) ∧
  (G.Adj x1 x5) ∧
  (G.Adj x2 x5) ∧
  (G.Adj x3 x5) ∧
  (G.Adj x4 x5) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x2 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x3 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x4 t → G.degree t ≠ 3)

def FitsSixAll (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 : Fin n) : Prop :=
  (G.degree x0 = 5) ∧
  (G.degree x1 = 4) ∧
  (G.degree x2 = 4) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (G.degree x5 = 6) ∧
  (x1 ≠ x2) ∧
  (x1 ≠ x3) ∧
  (x1 ≠ x4) ∧
  (x2 ≠ x3) ∧
  (x2 ≠ x4) ∧
  (x3 ≠ x4) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x0 x5) ∧
  (G.Adj x1 x5) ∧
  (G.Adj x2 x5) ∧
  (G.Adj x3 x5) ∧
  (G.Adj x4 x5) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x2 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x3 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x4 t → G.degree t ≠ 3)

def FitsFirst (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 x6 : Fin n) : Prop :=
  (G.degree x0 = 5) ∧
  (G.degree x1 = 4) ∧
  (G.degree x2 = 4) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (x0 ≠ x6) ∧
  (x1 ≠ x4) ∧
  (x1 ≠ x5) ∧
  (x1 ≠ x6) ∧
  (x2 ≠ x3) ∧
  (x2 ≠ x4) ∧
  (x3 ≠ x4) ∧
  (x3 ≠ x6) ∧
  (x4 ≠ x5) ∧
  (x4 ≠ x6) ∧
  (x5 ≠ x6) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x0 x5) ∧
  (G.Adj x1 x2) ∧
  (G.Adj x1 x3) ∧
  (G.Adj x2 x5) ∧
  (G.Adj x2 x6) ∧
  (G.Adj x3 x5) ∧
  (¬ G.Adj x1 x4) ∧
  (¬ G.Adj x1 x5) ∧
  (¬ G.Adj x2 x3) ∧
  (¬ G.Adj x2 x4) ∧
  (¬ G.Adj x3 x4) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x2 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x3 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x4 t → G.degree t ≠ 3)

def FitsBoth (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) : Prop :=
  (G.degree x0 = 5) ∧
  (G.degree x1 = 4) ∧
  (G.degree x2 = 4) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (x0 ≠ x6) ∧
  (x0 ≠ x7) ∧
  (x1 ≠ x3) ∧
  (x1 ≠ x4) ∧
  (x1 ≠ x7) ∧
  (x2 ≠ x3) ∧
  (x2 ≠ x4) ∧
  (x2 ≠ x6) ∧
  (x3 ≠ x4) ∧
  (x3 ≠ x6) ∧
  (x3 ≠ x7) ∧
  (x4 ≠ x5) ∧
  (x4 ≠ x6) ∧
  (x4 ≠ x7) ∧
  (x5 ≠ x6) ∧
  (x5 ≠ x7) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x0 x5) ∧
  (G.Adj x1 x2) ∧
  (G.Adj x1 x5) ∧
  (G.Adj x1 x6) ∧
  (G.Adj x2 x5) ∧
  (G.Adj x2 x7) ∧
  (G.Adj x3 x5) ∧
  (¬ G.Adj x1 x3) ∧
  (¬ G.Adj x1 x4) ∧
  (¬ G.Adj x2 x3) ∧
  (¬ G.Adj x2 x4) ∧
  (¬ G.Adj x3 x4) ∧
  (¬ G.Adj x4 x5) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x2 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x3 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x4 t → G.degree t ≠ 3)

def FitsThird (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n) : Prop :=
  (G.degree x0 = 5) ∧
  (G.degree x1 = 4) ∧
  (G.degree x2 = 4) ∧
  (G.degree x3 = 4) ∧
  (G.degree x4 = 4) ∧
  (x0 ≠ x6) ∧
  (x0 ≠ x7) ∧
  (x1 ≠ x3) ∧
  (x1 ≠ x4) ∧
  (x1 ≠ x6) ∧
  (x1 ≠ x7) ∧
  (x2 ≠ x3) ∧
  (x2 ≠ x4) ∧
  (x2 ≠ x6) ∧
  (x2 ≠ x7) ∧
  (x3 ≠ x4) ∧
  (x4 ≠ x5) ∧
  (x4 ≠ x6) ∧
  (x4 ≠ x7) ∧
  (x5 ≠ x6) ∧
  (x5 ≠ x7) ∧
  (x6 ≠ x7) ∧
  (G.Adj x0 x1) ∧
  (G.Adj x0 x2) ∧
  (G.Adj x0 x3) ∧
  (G.Adj x0 x4) ∧
  (G.Adj x0 x5) ∧
  (G.Adj x1 x2) ∧
  (G.Adj x1 x5) ∧
  (G.Adj x2 x5) ∧
  (G.Adj x3 x5) ∧
  (G.Adj x3 x6) ∧
  (G.Adj x3 x7) ∧
  (¬ G.Adj x1 x3) ∧
  (¬ G.Adj x1 x4) ∧
  (¬ G.Adj x2 x3) ∧
  (¬ G.Adj x2 x4) ∧
  (¬ G.Adj x3 x4) ∧
  (¬ G.Adj x4 x5) ∧
  (∀ t, G.Adj x0 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x1 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x2 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x3 t → G.degree t ≠ 3) ∧
  (∀ t, G.Adj x4 t → G.degree t ≠ 3)

end NineQuarters.Rule
