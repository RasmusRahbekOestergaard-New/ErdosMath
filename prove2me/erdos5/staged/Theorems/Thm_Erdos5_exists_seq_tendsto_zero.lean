import Mathlib
import Theorems.Thm_BoundedPrimeGap_bounded_prime_gap_246_v2
import Definitions.Def_E5_Defs

open Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.exists_seq_tendsto_zero :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 0) := by sorry
