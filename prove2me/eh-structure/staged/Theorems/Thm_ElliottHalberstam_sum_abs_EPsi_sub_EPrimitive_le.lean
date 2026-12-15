import Mathlib
import Definitions.Def_EH_PrimitiveCancellation

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.sum_abs_EPsi_sub_EPrimitive_le {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : (Q : ℝ) ≤ x) :
    ∑ q ∈ Icc 1 Q, |EPsi x q - EPrimitive x q| ≤ 3 * Real.log x ^ 2 * Q := by sorry
