import Mathlib

open Finset
theorem solution (b u k : ℕ) : (b + u) ^ k ≤ b ^ k + u * k * (b + u) ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have e : (b + u) ^ (k - 1) * (b + u) = (b + u) ^ k := by
      rw [← pow_succ]; congr 1; omega
    have hb : b ^ k ≤ (b + u) ^ k := Nat.pow_le_pow_left (by omega) k
    calc (b + u) ^ (k + 1) = (b + u) ^ k * (b + u) := pow_succ _ _
      _ ≤ (b ^ k + u * k * (b + u) ^ (k - 1)) * (b + u) := Nat.mul_le_mul_right _ ih
      _ = b ^ (k + 1) + u * b ^ k + u * k * ((b + u) ^ (k - 1) * (b + u)) := by ring
      _ ≤ b ^ (k + 1) + u * (b + u) ^ k + u * k * (b + u) ^ k := by
          rw [e]; gcongr
      _ = b ^ (k + 1) + u * (k + 1) * (b + u) ^ (k + 1 - 1) := by
          rw [Nat.add_sub_cancel]; ring
