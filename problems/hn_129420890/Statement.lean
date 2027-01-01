namespace EquationalTheoriesHN129420890

universe u

def Eq129420890 {M : Type u} (op : M → M → M) : Prop :=
  ∀ x y z : M,
    x = op (op (op (op y y) (op (op (op y y) y) x)) z) (op y z)

def EqHN {M : Type u} (op : M → M → M) : Prop :=
  ∀ x y z : M,
    x = op y (op (op (op (op y y) x) z) (op (op (op y y) y) z))

def TargetProp : Prop :=
  ¬ (∀ (M : Type) (op : M → M → M), Eq129420890 op → EqHN op)

end EquationalTheoriesHN129420890
