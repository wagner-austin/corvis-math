import Mathlib.Algebra.Group.Defs

namespace HN67953691

/-- A magma is a type equipped with a single binary operation `◇`. -/
class Magma (α : Type) where
  op : α → α → α

infixl:65 " ◇ " => Magma.op

/-- Equation 67953691 from `teorth/equational_theories` (`data/Higman-Neumann.json`,
`id = 67953691`, `parent = 67958395`, `class = "finite-equivalent"`):
`x = (y ◇ y) ◇ (y ◇ ((x ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z)))`. -/
def Equation67953691 (G : Type) [Magma G] : Prop :=
  ∀ x y z : G, x = (y ◇ y) ◇ (y ◇ ((x ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z)))

/-- Equation 42323216 (`E_HN`, the Higman–Neumann single law characterizing Ward quasigroups):
`x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z))`. -/
def Equation42323216 (G : Type) [Magma G] : Prop :=
  ∀ x y z : G, x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z))

/-- Equation 40 (unipotence: all squares are equal). -/
def Equation40 (G : Type) [Magma G] : Prop :=
  ∀ x y : G, x ◇ x = y ◇ y

/-- Canonical resolution of open Higman–Neumann candidate law #67953691:
there exists a (necessarily infinite) magma satisfying `Equation67953691` that is
not a Ward quasigroup — violating `Equation42323216` (`E_HN`), unipotence `Equation40`,
and group-division representability `x ◇ y = x * y⁻¹`. -/
def TargetProp : Prop :=
  ∃ (G : Type) (_ : Magma G),
    Equation67953691 G ∧
    ¬ Equation42323216 G ∧
    ¬ Equation40 G ∧
    ¬ (∃ (_ : Group G), ∀ x y : G, x ◇ y = x * y⁻¹)

end HN67953691
