import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_PositiveMeasure

open Finset Filter Real MeasureTheory
open scoped Topology
open Erdos5

theorem Erdos5.ofReal_le_volume_cthickening {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.ofReal (1 / (32 * 1769472 ^ 2)) ≤
      volume (Metric.cthickening (3 * ρ) limitPointsWindow) := by sorry
