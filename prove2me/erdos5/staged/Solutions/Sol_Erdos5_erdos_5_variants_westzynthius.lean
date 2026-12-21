import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_BoundedPrimeGap_bounded_prime_gap_246_v2
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_PositiveMeasure
import Theorems.Thm_Erdos5_inftyMem

open Filter MeasureTheory Real Set
open scoped Topology
open Erdos5
theorem solution :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop atTop :=
  inftyMem
