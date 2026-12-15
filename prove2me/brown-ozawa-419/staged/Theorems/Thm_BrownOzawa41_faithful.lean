import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Definitions.Def_BrownOzawa_BrownOzawa41

open BrownOzawa41
open SkewMonoidAlgebra
variable {G A : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
variable [PartialOrder A] [StarOrderedRing A]

theorem BrownOzawa41.faithful (x : SkewMonoidAlgebra A G) : expect (x * adj x) = 0 ↔ x = 0 := by sorry
