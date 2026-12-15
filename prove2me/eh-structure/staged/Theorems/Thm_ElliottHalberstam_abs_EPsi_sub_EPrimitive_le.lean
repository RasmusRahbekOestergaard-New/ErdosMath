import Mathlib
import Definitions.Def_EH_PrimitiveCancellation

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.abs_EPsi_sub_EPrimitive_le (x : ℝ) {q : ℕ} [NeZero q] :
    |EPsi x q - EPrimitive x q| ≤
      (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) := by sorry
