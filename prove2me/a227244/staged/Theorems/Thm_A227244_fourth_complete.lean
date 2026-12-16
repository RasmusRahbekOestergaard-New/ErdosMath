import Mathlib.Data.Nat.Prime.Basic

theorem A227244.fourth_complete (n : ℕ) :
    ((2 ^ (2 ^ (168 * n + 43)) + 1) * 2 ^ (2 ^ (2 ^ (168 * n + 43))) - 1 : ℕ).minFac = if n % 55 = 26 then 47 else 59 := by sorry
