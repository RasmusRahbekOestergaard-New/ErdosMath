import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_DistinctGaps

open Finset Filter Real
open scoped Topology
open Erdos5
open Classical

theorem Erdos5.card_gap_mem_le (x : ℕ) (hx : 2 ^ 64 ≤ x) (E : Finset ℕ) (hE : ∀ g ∈ E, 1 ≤ g)
    (T : Finset ℕ) (hT : T ⊆ gapIndices x) (hTE : ∀ n ∈ T, primeGap n ∈ E) :
    (#T : ℝ) ≤ #E * (1 + 2 * √(x : ℝ)) + 4096 * (x / log x ^ 2) *
      ∑ g ∈ E, ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by sorry
