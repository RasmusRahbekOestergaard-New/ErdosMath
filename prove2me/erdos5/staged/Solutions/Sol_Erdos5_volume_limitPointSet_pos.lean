import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_PositiveMeasure
import Theorems.Thm_Erdos5_ofReal_le_volume_limitPointSet_inter

open Finset Filter Real MeasureTheory
open scoped Topology
open Erdos5
theorem solution : 0 < volume limitPointSet :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num))
    (ofReal_le_volume_limitPointSet_inter.trans (measure_mono Set.inter_subset_left))
