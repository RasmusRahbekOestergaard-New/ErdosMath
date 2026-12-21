import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.frequently_large_gap (C : ℕ) (hC : 1 ≤ C) :
    ∃ᶠ n : ℕ in atTop, (C : ℝ) * log n ≤ 64 * primeGap n := by sorry
