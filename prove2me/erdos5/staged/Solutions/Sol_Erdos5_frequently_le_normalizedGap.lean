import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Theorems.Thm_Erdos5_frequently_large_gap

open Finset Filter Real
open scoped Topology
open Erdos5
theorem solution (A : ℝ) : ∃ᶠ n in atTop, A ≤ normalizedGap n := by
  set C := max 1 ⌈64 * A⌉₊ with hC
  have h := (frequently_large_gap C (le_max_left _ _)).and_eventually (eventually_ge_atTop 2)
  refine h.mono fun n ⟨hn, hn2⟩ => ?_
  have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn2)
  have hCA : 64 * A ≤ C := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  rw [normalizedGap, le_div_iff₀ hlog]
  nlinarith
