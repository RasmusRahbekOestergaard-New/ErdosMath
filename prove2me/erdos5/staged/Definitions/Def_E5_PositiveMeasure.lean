import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_DistinctGaps

open Finset Filter Real MeasureTheory
open scoped Topology

namespace Erdos5

/-- The compact set `S ∩ [1/393216, 64]`. -/
def limitPointsWindow : Set ℝ := limitPointSet ∩ Set.Icc (1 / 393216 : ℝ) 64

end Erdos5
