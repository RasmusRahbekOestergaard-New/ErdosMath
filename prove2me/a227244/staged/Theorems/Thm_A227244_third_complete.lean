import Mathlib.Data.Nat.Prime.Basic

theorem A227244.third_complete (n : ℕ) :
    ((2 ^ (2 ^ (72 * n + 32)) + 1) * 2 ^ (2 ^ (2 ^ (72 * n + 32))) - 1 : ℕ).minFac =
      if n % 5 = 2 then 101 else if n % 55 = 18 then 47 else 149 := by sorry
