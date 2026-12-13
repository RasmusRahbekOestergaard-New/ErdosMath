import Mathlib
import Definitions.Def_TP_ThreePrimes_TypeII

open Finset Complex ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.typeII_sq_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (N M₁ M₂ : ℕ) (hM1 : 1 ≤ M₁) {A B : ℝ}
    (am b : ℕ → ℂ) (ha : ∀ m, ‖am m‖ ≤ A) (hb : ∀ k, ‖b k‖ ≤ B) :
    ‖∑ m ∈ Ioc M₁ M₂, am m * ∑ k ∈ Ioc 0 (N / m), b k * e (((m * k : ℕ) : ℝ) * α)‖ ^ 2 ≤
      ((M₂ - M₁ : ℕ) * A ^ 2) * (B ^ 2 * (N / M₁ : ℕ) * ((4 * (N / M₁ : ℕ) / q + 1) *
        (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q))))) := by sorry
