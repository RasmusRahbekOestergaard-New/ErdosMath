import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.UniformSpace.UniformEmbedding

noncomputable section
namespace BrownOzawa337
open scoped TensorProduct CStarAlgebra
open Topology
universe u

variable {A B D C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra C]

def values (x : A ⊗[ℂ] B) : Set ℝ :=
  {r | ∃ (E : Type u) (_ : NonUnitalCStarAlgebra E)
    (ρ : A ⊗[ℂ] B →⋆ₙₐ[ℂ] E), r = ‖ρ x‖}

structure IsMaxCompletion (j : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D) : Prop where
  dense : DenseRange j
  norm_lub : ∀ x, IsLUB (values x) ‖j x‖

variable {j : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (h : IsMaxCompletion j)
include h

end BrownOzawa337
