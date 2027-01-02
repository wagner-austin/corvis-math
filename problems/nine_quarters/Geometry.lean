import problems.nine_quarters.Rule
open SimpleGraph Finset
namespace NineQuarters
variable {n : ℕ} (G : SimpleGraph (Fin n))

def Matched (a b c d e f : Fin n) : Prop :=
  ¬ G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj a e ∧ G.Adj a f ∧
  G.Adj b c ∧ G.Adj b d ∧ G.Adj b e ∧ G.Adj b f ∧
  ¬ G.Adj c d ∧ G.Adj c e ∧ G.Adj c f ∧ G.Adj d e ∧ G.Adj d f ∧ ¬ G.Adj e f

variable [DecidableRel G.Adj]
def Region (S : Finset (Fin n)) := Octa G S ∨ Rule.Block G S

def Classified (S : Finset (Fin n)) : Prop :=
  ∃ a b c u v z, S = {a,b,c} ∧ boundary G S = {u,v,z} ∧
    G.degree u = 5 ∧ G.degree v = 5 ∧ 5 ≤ G.degree z ∧
    (Matched G a b c u v z ∨ Matched G a b c z u v ∨ Matched G a u b v c z)

end NineQuarters
