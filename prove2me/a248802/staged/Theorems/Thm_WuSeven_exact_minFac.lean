import Mathlib.Data.Nat.Prime.Basic

theorem WuSeven.exact_minFac (n : ℕ) :
    (2 ^ (2 ^ (300 * n + 68) + 2) + 3 : ℕ).minFac = if n % 29 = 19 then 1399 else 2251 := by sorry
