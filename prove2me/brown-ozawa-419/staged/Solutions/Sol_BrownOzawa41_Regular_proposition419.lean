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
import Theorems.Thm_BrownOzawa41_FourierModel_bimodular
import Theorems.Thm_BrownOzawa41_FourierModel_positive
import Theorems.Thm_BrownOzawa41_FourierModel_unital
import Theorems.Thm_BrownOzawa41_FourierModel_norm_coeff_le
import Theorems.Thm_BrownOzawa41_MatrixTest_amplify
import Theorems.Thm_BrownOzawa41_Regular_faithful
import Theorems.Thm_BrownOzawa41_Regular_expectation_star
import Theorems.Thm_BrownOzawa41_Regular_equivariant

attribute [local instance] BrownOzawa41.Regular.crossOrder BrownOzawa41.Regular.crossStarOrder

section
noncomputable section
namespace BrownOzawa41.MatrixTest
open scoped CStarAlgebra
open CStarMatrix

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {n : Type*} [Fintype n] [DecidableEq n]

end BrownOzawa41.MatrixTest
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [StarAction G A]

variable (ρ : A →⋆ₐ[ℂ] Op H)

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

variable [PartialOrder A] [StarOrderedRing A]

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

theorem expectation_embed (x : SkewMonoidAlgebra A G) :
    expectation (G := G) ρ hρ (embed ρ x) = x.coeff 1 := fourier_embed ρ hρ 1 x

variable [PartialOrder A] [StarOrderedRing A]

set_option maxHeartbeats 1500000

/-- The coefficient at the identity, bundled with positivity at every matrix level. -/
def cpExpectation : Cross ρ G →CP A where
  toLinearMap := (expectation (G := G) ρ hρ).toLinearMap
  map_cstarMatrix_nonneg' _ M hm :=
    MatrixTest.amplify (expectation (G := G) ρ hρ) (incl (G := G) ρ) (map_star (incl (G := G) ρ))
      (expectation_star ρ hρ) (fun _ hx => (concrete (G := G) ρ hρ).positive hx)
      ((concrete (G := G) ρ hρ).bimodular) M hm

include hρ

end BrownOzawa41.Regular
end
end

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
theorem solution :
    ∃! E : Cross ρ G →CP A,
      (∀ x : SkewMonoidAlgebra A G, E (embed ρ x) = x.coeff 1) ∧
      E 1 = 1 ∧
      (∀ a, E (incl (G := G) ρ a) = a) ∧
      (∀ x a b, E (incl (G := G) ρ a * x * incl (G := G) ρ b) = a * E x * b) ∧
      (∀ x, ‖E x‖ ≤ ‖x‖) ∧
      (∀ x, E (star x * x) = 0 ↔ x = 0) ∧
      (∀ x g, E (unitaryAt ρ g * x * star (unitaryAt ρ g)) = g • E x) := by
  refine ⟨cpExpectation (G := G) ρ hρ, ⟨expectation_embed ρ hρ, (concrete (G := G) ρ hρ).unital,
    (concrete (G := G) ρ hρ).retract, (concrete (G := G) ρ hρ).bimodular,
    fun x => (concrete (G := G) ρ hρ).norm_coeff_le x 1, faithful ρ hρ, equivariant ρ hρ⟩, ?_⟩
  intro E he
  apply DFunLike.coe_injective
  exact (dense (G := G) ρ).equalizer (map_continuous E) (expectation (G := G) ρ hρ).continuous
    (funext fun x => (he.1 x).trans (expectation_embed ρ hρ x).symm)
