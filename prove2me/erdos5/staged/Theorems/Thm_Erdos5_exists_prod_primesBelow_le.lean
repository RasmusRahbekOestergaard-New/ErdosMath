import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.exists_prod_primesBelow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℕ, ∏ p ∈ (z + 1).primesBelow, (1 - 1 / (p : ℝ)) ≤ ε := by sorry
