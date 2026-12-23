import Mathlib

theorem GroupTheoryExtra.isCyclic_or_nonempty_mulEquiv_dihedralGroup {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hG : Nat.card G = 2 * p) :
    IsCyclic G ∨ Nonempty (G ≃* DihedralGroup p) := by sorry
