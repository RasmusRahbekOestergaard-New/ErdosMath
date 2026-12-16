import Mathlib.Data.Nat.Prime.Basic

theorem A227244.conjecture4 (n : ℕ) (hn : n % 55 ≠ 26) :
    ((2 ^ (2 ^ (168 * n + 43)) + 1) * 2 ^ (2 ^ (2 ^ (168 * n + 43))) - 1 : ℕ).minFac = 59 := by sorry
