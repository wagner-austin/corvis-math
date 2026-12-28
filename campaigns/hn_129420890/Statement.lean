namespace EquationalTheoriesHN129420890

universe u

/-- Higman--Neumann candidate law #129420890 from
`teorth/equational_theories/data/Higman-Neumann.json`
(pinned commit `6f6814bdea928079dafad061ee84ca65c7746791`,
`x = (((y ◇ y) ◇ (((y ◇ y) ◇ y) ◇ x)) ◇ z) ◇ (y ◇ z)`, class `finite-equivalent`,
specialization of `HN-equivalent` parent #129428374). -/
def Eq129420890 {M : Type u} (op : M → M → M) : Prop :=
  ∀ x y z : M,
    x = op (op (op (op y y) (op (op (op y y) y) x)) z) (op y z)

/-- The Higman--Neumann single axiom `E_HN` (Equation #42323216) characterizing
Ward quasigroups (groups under right division `x ◇ y = x * y⁻¹`):
`x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z))`. -/
def EqHN {M : Type u} (op : M → M → M) : Prop :=
  ∀ x y z : M,
    x = op y (op (op (op (op y y) x) z) (op (op (op y y) y) z))

/-- Canonical refutation of `Eq129420890 → EqHN` over all magmas:
there exists a magma `(M, op)` satisfying `Eq129420890` that fails `EqHN`. -/
def TargetProp : Prop :=
  ¬ (∀ (M : Type) (op : M → M → M), Eq129420890 op → EqHN op)

end EquationalTheoriesHN129420890
