import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Definitions.Def_BrownOzawa_BrownOzawa337

open BrownOzawa337
open scoped TensorProduct CStarAlgebra
open Topology
universe u
variable {A B D C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra C]
variable {j : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (h : IsMaxCompletion j)
include h

theorem BrownOzawa337.commuting (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C)
    (hc : ∀ a b, Commute (α a) (β b)) :
    ∃! ψ : D →⋆ₙₐ[ℂ] C, ∀ a b, ψ (j (a ⊗ₜ[ℂ] b)) = α a * β b := by sorry
