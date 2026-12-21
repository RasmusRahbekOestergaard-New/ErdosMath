import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_PositiveMeasure

open Finset Filter Real MeasureTheory
open scoped Topology
open Erdos5

theorem Erdos5.ofReal_le_volume_limitPointSet_inter :
    ENNReal.ofReal (1 / (32 * 1769472 ^ 2)) ≤
      volume (limitPointSet ∩ Set.Icc (1 / 393216 : ℝ) 64) := by sorry
