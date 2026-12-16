import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Definitions.Def_BrownOzawa_BrownOzawa419

open BrownOzawa41
open scoped CStarAlgebra
open CStarMatrix
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {n : Type*} [Fintype n] [DecidableEq n]

theorem BrownOzawa41.MatrixTest.amplify (E : B →L[ℂ] A) (ι : A → B) (hs : ∀ a, ι (star a) = star (ι a))
    (he : ∀ b, E (star b) = star (E b)) (hp : ∀ b, 0 ≤ b → 0 ≤ E b)
    (hb : ∀ b a c, E (ι a * b * ι c) = a * E b * c)
    (M : CStarMatrix n n B) (hm : 0 ≤ M) : 0 ≤ M.map E := by sorry
