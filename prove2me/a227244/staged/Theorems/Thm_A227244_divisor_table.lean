import Mathlib.Data.Nat.Prime.Basic

theorem A227244.divisor_table (k d : ℕ) (hk : 8 ≤ k) (lo : 1 < d) (hi : d ≤ 149) (odd : d % 2 = 1) :
    d ∣ ((2 ^ (2 ^ (k)) + 1) * 2 ^ (2 ^ (2 ^ (k))) - 1 : ℕ) ↔
      (d = 11 ∧ k % 4 = 1) ∨ (d = 23 ∧ k % 20 = 5) ∨
      (d = 47 ∧ (k % 110 = 8 ∨ k % 110 = 11)) ∨
      (d = 59 ∧ (k % 84 = 21 ∨ k % 84 = 43)) ∨
      (d = 101 ∧ k % 20 = 16) ∨ (d = 107 ∧ k % 156 = 43) ∨
      (d = 139 ∧ k % 110 = 7) ∨ (d = 149 ∧ k % 36 = 32) := by sorry
