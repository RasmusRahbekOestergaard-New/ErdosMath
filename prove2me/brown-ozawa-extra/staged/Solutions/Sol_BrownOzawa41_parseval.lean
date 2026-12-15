import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.Def_BrownOzawa_BrownOzawa41

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
theorem solution (x y : SkewMonoidAlgebra A G) :
    expect (x * adj y) = ∑ g ∈ x.support, x.coeff g * star (y.coeff g) := by
  simp [expect, coeff_mul_left, sum_def']
