import Mathlib
import Definitions.Def_TP_ThreePrimes_TypeII

open Finset Complex ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_norm_innerII_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (N M₁ M₂ K k : ℕ) (hk : 0 < k) :
    ∑ k' ∈ Ioc 0 K, ‖innerII α N M₁ M₂ k k'‖ ≤
      (4 * K / q + 1) * (2 * (M₂ - M₁ : ℕ) + 4 * q * (1 + Real.log (2 * q))) := by sorry
