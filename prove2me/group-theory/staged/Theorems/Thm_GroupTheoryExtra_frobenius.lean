import Mathlib

theorem GroupTheoryExtra.frobenius {G : Type*} [Group G] [Finite G] {n : ℕ} (hn : n ∣ Nat.card G) :
    n ∣ Nat.card {x : G // x ^ n = 1} := by sorry
