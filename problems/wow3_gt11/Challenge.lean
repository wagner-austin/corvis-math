import problems.wow3_gt11.Statement

namespace WoW3GT11

theorem target_proof : TargetProp := by sorry

theorem gt11_holds_for_order_lt_8 (n : Nat) (G : FinGraph n) (g k s : Nat)
    (hn8 : n < 8)
    (hc : IsConnected G)
    (hg : IsDominationNumber G g)
    (hk : IsSlaterNumber G k)
    (hs : IsKSlaterNumber G k s) : g ≤ s := by sorry

theorem gt11_unbounded_corona_family (m : Nat) (hm : 4 ≤ m) :
    ∃ (G : FinGraph (2 * m)) (s : Nat),
      IsConnected G ∧
      IsDominationNumber G m ∧
      IsSlaterNumber G 2 ∧
      IsKSlaterNumber G 2 s ∧
      s ≤ 4 ∧
      s < m := by sorry

end WoW3GT11
