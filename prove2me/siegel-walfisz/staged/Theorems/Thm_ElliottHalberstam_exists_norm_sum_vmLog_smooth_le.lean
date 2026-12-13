import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds
import Definitions.Def_EH_SmoothedSums

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

theorem ElliottHalberstam.exists_norm_sum_vmLog_smooth_le (hS : SiegelStatement) (k : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q), χ ≠ 1 → (q : ℝ) ≤ Real.log y ^ A →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, vmLog k χ n * ((1 - n / y : ℝ) : ℂ)‖
        ≤ C * y * (Real.log y ^ (7 / 8 : ℝ)) ^ (k + 1) := by sorry
