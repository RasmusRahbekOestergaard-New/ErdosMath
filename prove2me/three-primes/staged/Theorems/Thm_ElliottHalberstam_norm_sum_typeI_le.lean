import Mathlib
import Definitions.Def_EH_TypeI

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
variable {q : ℕ}

theorem ElliottHalberstam.norm_sum_typeI_le [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (U N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * log) n : ℂ) * χ (n : ZMod q)‖ ≤
      U * (q * Real.log N) := by sorry
