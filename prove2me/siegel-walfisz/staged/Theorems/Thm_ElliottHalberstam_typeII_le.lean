import Mathlib
import Definitions.Def_EH_TypeIIEstimate
import Definitions.Def_EH_Vaughan

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open scoped Classical

theorem ElliottHalberstam.typeII_le {Q : ℕ} (hQ : 1 ≤ Q) {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
            (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q)‖ ≤
      (Nat.log 2 N + 1 : ℕ) * typeIIBlockBound Q U V N := by sorry
