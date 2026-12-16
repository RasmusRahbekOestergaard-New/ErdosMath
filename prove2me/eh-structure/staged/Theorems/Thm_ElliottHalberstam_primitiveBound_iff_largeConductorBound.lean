import Mathlib
import Definitions.Def_EH_LargeConductor

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primitiveBound_iff_largeConductorBound {θ A B : ℝ}
    (hθ : θ < 1) (hA : 0 < A) (hB : 0 ≤ B) :
    (∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPrimitive x q ≤ C * x / Real.log x ^ A) ↔
      LargeConductorBound θ A B := by sorry
