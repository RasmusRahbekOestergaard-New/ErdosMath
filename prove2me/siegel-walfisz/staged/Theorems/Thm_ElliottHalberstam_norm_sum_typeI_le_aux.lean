import Mathlib
import Definitions.Def_EH_TypeI

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
variable {q : ℕ}

theorem ElliottHalberstam.norm_sum_typeI_le_aux [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (U V N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, ((low (μ : ArithmeticFunction ℝ) U * low Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q)‖ ≤
      U * (q * ∑ e ∈ Ioc 0 V, Λ e) := by sorry
