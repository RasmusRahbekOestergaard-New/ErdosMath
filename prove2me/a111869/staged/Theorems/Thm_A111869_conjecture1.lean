import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Prime.Basic

theorem A111869.conjecture1 (p : ℕ) (hp : p.Prime) (ho : p ≠ 2) :
    IsLeast {k : ℕ | 0 < k ∧ p ^ 2 ∣ k.centralBinom} ((p ^ 2 - 1) / 2 + 1) := by sorry
