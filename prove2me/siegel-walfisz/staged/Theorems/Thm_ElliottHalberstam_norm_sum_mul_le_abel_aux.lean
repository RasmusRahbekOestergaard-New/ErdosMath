import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_EH_SiegelWalfiszReduction

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.norm_sum_mul_le_abel_aux (c g : ℕ → ℂ) (B : ℝ) (a b : ℕ) (hab : a ≤ b)
    (hB : ∀ m, a ≤ m → m ≤ b → ‖∑ n ∈ Ico a m, c n‖ ≤ B) :
    ‖∑ n ∈ Ico a b, c n * g n‖ ≤ B * (‖g b‖ + ∑ n ∈ Ico a b, ‖g (n + 1) - g n‖) := by sorry
