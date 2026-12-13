import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_ThetaForm

open Finset Real ArithmeticFunction

theorem ElliottHalberstam.sum_abs_EPsi_sub_ETheta_isSmall {θ : ℝ} (hθ : θ < 1) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, |EPsi x q - ETheta x q| ≤ C * x / Real.log x ^ A := by sorry
