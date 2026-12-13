import Mathlib
import Definitions.Def_Rudin_Continuum_Chart

open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

section generic

variable {Z : Type*} [TopologicalSpace Z]

end generic

namespace Plane

open Chains
open RudinSeq (Section)

/-- `X`, in the coordinates of the stage of `Γ t`. -/
def pre (X : Set E) (t : ℕ) : Set (ℝ × ℝ) := {p | p ∈ rect (stage t).L ∧ (stage t).φ p ∈ X}

end Plane

end

end Erdos910.Rudin
