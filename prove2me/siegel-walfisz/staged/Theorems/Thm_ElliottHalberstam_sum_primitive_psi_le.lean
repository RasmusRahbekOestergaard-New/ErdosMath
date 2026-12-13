import Mathlib
import Definitions.Def_EH_TypeIIEstimate

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_primitive_psi_le {Q : ℕ} (hQ : 1 ≤ Q) {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℕ) :
    ∑ q ∈ Icc 2 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
      (Q : ℝ) ^ 2 * ∑ e ∈ Ioc 0 V, Λ e +
        (Q : ℝ) ^ 3 * (U * (Real.log N + ∑ e ∈ Ioc 0 V, Λ e)) +
        (Nat.log 2 N + 1 : ℕ) * typeIIBlockBound Q U V N := by sorry
