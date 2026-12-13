import Mathlib
import Definitions.Def_EH_TypeIIEstimate

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam

theorem ElliottHalberstam.norm_psi_twist_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (U V N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
      ∑ e ∈ Ioc 0 V, Λ e + U * (q * Real.log N) + U * (q * ∑ e ∈ Ioc 0 V, Λ e) +
        ‖∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
          (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q)‖ := by sorry
