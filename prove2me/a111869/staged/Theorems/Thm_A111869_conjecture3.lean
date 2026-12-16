import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Prime.Basic

theorem A111869.conjecture3 (r : ℕ) (hr : 0 < r) :
    IsLeast {k : ℕ | 0 < k ∧ (2 ^ r) ^ 2 ∣ k.centralBinom} (4 ^ r - 1) := by sorry
