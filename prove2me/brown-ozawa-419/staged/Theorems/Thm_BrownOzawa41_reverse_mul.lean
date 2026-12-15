import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.Def_BrownOzawa_BrownOzawa41

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]

theorem BrownOzawa41.reverse_mul (hs : ∀ (g : G) (a : A), star (g • a) = g • star a)
    (x y : SkewMonoidAlgebra A G) : adj (x * y) = adj y * adj x := by sorry
