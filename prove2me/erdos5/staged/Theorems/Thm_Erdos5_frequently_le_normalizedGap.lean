import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.frequently_le_normalizedGap (A : ℝ) : ∃ᶠ n in atTop, A ≤ normalizedGap n := by sorry
