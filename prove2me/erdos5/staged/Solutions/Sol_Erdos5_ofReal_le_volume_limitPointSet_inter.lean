import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_PositiveMeasure
import Theorems.Thm_Erdos5_isClosed_limitPointSet
import Theorems.Thm_Erdos5_ofReal_le_volume_cthickening

section
open Finset Filter Real MeasureTheory
open scoped Topology

namespace Erdos5

theorem isCompact_limitPointsWindow : IsCompact limitPointsWindow :=
  isCompact_Icc.inter_left isClosed_limitPointSet

end Erdos5
end

open Finset Filter Real MeasureTheory
open scoped Topology
open Erdos5
theorem solution :
    ENNReal.ofReal (1 / (32 * 1769472 ^ 2)) ≤
      volume (limitPointSet ∩ Set.Icc (1 / 393216 : ℝ) 64) := by
  have htend := (tendsto_measure_cthickening_of_isCompact (μ := volume)
    isCompact_limitPointsWindow).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have := ofReal_le_volume_cthickening (ρ := r / 3) (by rw [Set.mem_Ioi] at hr; positivity)
  rwa [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at this
