import Mathlib
import Definitions.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes
theorem solution (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
      (if a + b + c = N ∧ P a then (1 : ℝ) else 0) ≤ ((Icc 1 N).filter P).card * N := by
  have hc : ∀ a b, ∑ c ∈ Icc 1 N, (if a + b + c = N ∧ P a then (1 : ℝ) else 0) ≤
      if P a then 1 else 0 := by
    intro a b
    rw [sum_boole]
    split_ifs with hP
    · norm_cast
      apply card_le_one.2
      intro x hx y hy
      simp only [mem_filter] at hx hy
      omega
    · simp [hP]
  calc ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
        (if a + b + c = N ∧ P a then (1 : ℝ) else 0)
      ≤ ∑ a ∈ Icc 1 N, ∑ _b ∈ Icc 1 N, (if P a then (1 : ℝ) else 0) :=
        sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ hc a b
    _ = ((Icc 1 N).filter P).card * N := by
        simp only [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
        rw [← mul_sum, sum_boole]
        ring
