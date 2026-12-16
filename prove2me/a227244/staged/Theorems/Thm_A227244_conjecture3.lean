import Mathlib.Data.Nat.Prime.Basic

theorem A227244.conjecture3 (n : ℕ)
    (h1 : ∀ j : ℕ, 72 * n + 32 ≠ 20 * j + 16)
    (h2 : ∀ j : ℕ, 72 * n + 32 ≠ 220 * j + 8) :
    ((2 ^ (2 ^ (72 * n + 32)) + 1) * 2 ^ (2 ^ (2 ^ (72 * n + 32))) - 1 : ℕ).minFac = 149 := by sorry
