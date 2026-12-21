import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Definitions.Def_E5_TwinSieve

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.frequently_normalizedGap_mem_Icc :
    ∃ᶠ n in atTop, normalizedGap n ∈ Set.Icc (1 / 98304 : ℝ) 16 := by sorry
