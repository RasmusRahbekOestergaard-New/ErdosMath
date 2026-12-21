import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.eventually_le_primeCounting :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / (2 * log n) ≤ Nat.primeCounting n := by sorry
