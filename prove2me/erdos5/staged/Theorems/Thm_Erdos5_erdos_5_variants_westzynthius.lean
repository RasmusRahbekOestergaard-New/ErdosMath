import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_BoundedPrimeGap_bounded_prime_gap_246_v2
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_PositiveMeasure

open Filter MeasureTheory Real Set
open scoped Topology
open Erdos5

theorem Erdos5.erdos_5.variants.westzynthius :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop atTop := by sorry
