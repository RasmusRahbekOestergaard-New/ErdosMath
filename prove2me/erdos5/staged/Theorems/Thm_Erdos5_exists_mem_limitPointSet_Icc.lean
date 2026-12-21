import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Definitions.Def_E5_TwinSieve

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.exists_mem_limitPointSet_Icc :
    ∃ c ∈ limitPointSet, (1 / 98304 : ℝ) ≤ c ∧ c ≤ 16 := by sorry
