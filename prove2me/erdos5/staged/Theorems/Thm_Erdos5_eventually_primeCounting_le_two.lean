import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.eventually_primeCounting_le_two :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ 2 * n / log n := by sorry
