import Mathlib

open Finset Real ArithmeticFunction

theorem ElliottHalberstam.exists_polylog_le_rpow {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ B ≤ K * x ^ δ := by sorry
