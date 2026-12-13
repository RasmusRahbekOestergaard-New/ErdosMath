import Mathlib
import Definitions.Def_EH_UnsmoothedSums

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.norm_sum_le_of_smooth (b : ℕ → ℂ) {y h β : ℝ} (hy : 0 < y) (hh : 0 < h) (hβ0 : 0 ≤ β)
    (hβ : ∀ n ∈ Ioc ⌊y⌋₊ ⌊y + h⌋₊, ‖b n‖ ≤ β) :
    ‖∑ n ∈ Ioc 0 ⌊y⌋₊, b n‖
      ≤ ((y + h) * ‖smoothSum b (y + h)‖ + y * ‖smoothSum b y‖) / h + (h + 1) * β := by sorry
