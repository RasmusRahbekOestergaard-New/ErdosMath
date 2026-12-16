import Mathlib
import Definitions.Def_WF_Balance

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedDigraph
variable {V : Type*} (D : SignedDigraph V)
variable {D}

theorem WassermanFaust.SignedDigraph.isBalanced_iff_exists_bipartition (hD : D.SignsAgree) :
    D.IsBalanced ↔ ∃ A : Set V,
      ∀ u v, u ≠ v → D.arc u v → (D.negative u v = true ↔ (u ∈ A ↔ v ∉ A)) := by sorry
