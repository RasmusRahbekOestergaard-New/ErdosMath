import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Prime.Basic

theorem A111869.odd_prime_power_threshold (p r : ℕ) (hp : p.Prime) (ho : p ≠ 2) :
    IsLeast {k : ℕ | 0 < k ∧ p ^ r ∣ k.centralBinom} (p ^ r / 2 + 1) := by sorry
