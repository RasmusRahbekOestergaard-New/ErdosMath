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

attribute [local instance] BrownOzawa41.Regular.crossOrder BrownOzawa41.Regular.crossStarOrder

open BrownOzawa41
open BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)
variable [PartialOrder A] [StarOrderedRing A]
set_option maxHeartbeats 1500000
include hρ

theorem BrownOzawa41.Regular.proposition419 :
    ∃! E : Cross ρ G →CP A,
      (∀ x : SkewMonoidAlgebra A G, E (embed ρ x) = x.coeff 1) ∧
      E 1 = 1 ∧
      (∀ a, E (incl (G := G) ρ a) = a) ∧
      (∀ x a b, E (incl (G := G) ρ a * x * incl (G := G) ρ b) = a * E x * b) ∧
      (∀ x, ‖E x‖ ≤ ‖x‖) ∧
      (∀ x, E (star x * x) = 0 ↔ x = 0) ∧
      (∀ x g, E (unitaryAt ρ g * x * star (unitaryAt ρ g)) = g • E x) := by sorry
