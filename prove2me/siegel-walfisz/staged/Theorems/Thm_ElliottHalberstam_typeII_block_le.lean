import Mathlib
import Definitions.Def_EH_TypeIIEstimate
import Definitions.Def_EH_Vaughan

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open scoped Classical

theorem ElliottHalberstam.typeII_block_le {Q : ℕ} (hQ : 1 ≤ Q) {U V M : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hM : U ≤ M) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ Ioc M (2 * M), (high (μ : ArithmeticFunction ℝ) U d : ℂ) * χ (d : ZMod q) *
            ∑ k ∈ Ioc 0 (N / d), ((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ) *
              χ (k : ZMod q)‖ ≤ typeIIBlockBound Q U V N := by sorry
