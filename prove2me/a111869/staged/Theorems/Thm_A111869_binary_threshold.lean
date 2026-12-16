import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Prime.Basic

theorem A111869.binary_threshold (r : ℕ) (hr : 0 < r) :
    IsLeast {k : ℕ | 0 < k ∧ 2 ^ r ∣ k.centralBinom} (2 ^ r - 1) := by sorry
