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
omit h in

theorem BrownOzawa337.characterization (hd : DenseRange j) :
    IsMaxCompletion j ↔ ∀ (E : Type u) [NonUnitalCStarAlgebra E]
      (π : A ⊗[ℂ] B →⋆ₙₐ[ℂ] E), ∃! ψ : D →⋆ₙₐ[ℂ] E, ∀ x, ψ (j x) = π x := by sorry
