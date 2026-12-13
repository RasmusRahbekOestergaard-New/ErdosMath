import Mathlib
import Definitions.Def_Rudin_Continuum_Existence
import Definitions.Def_Rudin_Continuum_Indec

open Set Metric Topology

namespace Erdos910.Rudin

namespace Chains

variable {E : Type} [MetricSpace E]

/-- The vertical cut `{x₀} × [0, 1]`, in the coordinates of a stage. -/
def Stage.cut (S : Stage E) (x₀ : ℝ) : Set E := S.φ '' ({x₀} ×ˢ Icc 0 1)

end Chains

namespace Plane

open Chains

end Plane

end Erdos910.Rudin
