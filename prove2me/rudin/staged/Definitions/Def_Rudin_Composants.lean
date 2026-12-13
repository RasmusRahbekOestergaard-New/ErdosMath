import Mathlib
import Definitions.Def_Rudin_Continua

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type*} [MetricSpace E] {K : Set E}

/-- The closed pieces from which composants are built. -/
def piece (K : Set E) (q : E) (r : ℝ) (p : E) : Set E :=
  closure (connectedComponentIn (K \ ball q r) p)

end Erdos910.Rudin
