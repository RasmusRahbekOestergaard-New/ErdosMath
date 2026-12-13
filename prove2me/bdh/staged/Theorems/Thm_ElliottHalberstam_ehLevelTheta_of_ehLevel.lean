import Mathlib
import Definitions.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.ehLevelTheta_of_ehLevel {θ θ' : ℝ} (hθ : 0 < θ) (hθθ' : θ < θ') (hθ'1 : θ' ≤ 1)
    (h : EHLevel θ') : EHLevelTheta θ := by sorry
