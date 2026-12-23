import Mathlib

theorem GroupTheoryExtra.frobenius_gcd {G : Type*} [Group G] [Finite G] (n : ℕ) :
    n.gcd (Nat.card G) ∣ Nat.card {x : G // x ^ n = 1} := by sorry
