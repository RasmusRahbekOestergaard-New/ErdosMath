import Mathlib
import Definitions.Def_TP_ThreePrimes_TypeII

open Finset Complex ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_normSq_inner_eq (α : ℝ) (N M₁ M₂ : ℕ) (hM1 : 1 ≤ M₁) (b : ℕ → ℂ) :
    ((∑ m ∈ Ioc M₁ M₂, ‖∑ k ∈ Ioc 0 (N / m), b k * e (((m * k : ℕ) : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Ioc 0 (N / M₁), ∑ k' ∈ Ioc 0 (N / M₁),
        b k * (starRingEnd ℂ) (b k') * innerII α N M₁ M₂ k k' := by sorry
