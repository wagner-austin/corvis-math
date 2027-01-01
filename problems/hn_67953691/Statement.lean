import Mathlib.Algebra.Group.Defs

namespace HN67953691

class Magma (α : Type) where
  op : α → α → α

infixl:65 " ◇ " => Magma.op

def Equation67953691 (G : Type) [Magma G] : Prop :=
  ∀ x y z : G, x = (y ◇ y) ◇ (y ◇ ((x ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z)))

def Equation42323216 (G : Type) [Magma G] : Prop :=
  ∀ x y z : G, x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z))

def Equation40 (G : Type) [Magma G] : Prop :=
  ∀ x y : G, x ◇ x = y ◇ y

def TargetProp : Prop :=
  ∃ (G : Type) (_ : Magma G),
    Equation67953691 G ∧
    ¬ Equation42323216 G ∧
    ¬ Equation40 G ∧
    ¬ (∃ (_ : Group G), ∀ x y : G, x ◇ y = x * y⁻¹)

end HN67953691
