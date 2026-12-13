import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_ThetaForm

open Finset Real ArithmeticFunction

theorem ElliottHalberstam.sum_abs_EPsi_sub_ETheta_le {x : ℝ} (hx : 1 ≤ x) (Q : ℕ) {T : ℝ} (hT : 0 < T) :
    ∑ q ∈ Icc 1 Q, |EPsi x q - ETheta x q| ≤
      2 * (2 + Real.log x) ^ 2 * (Q * (T + 1) + 8 * x * (2 + Real.log x) ^ 2 / T) +
        2 * √x * Real.log x * (((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q)) := by sorry
