import Mathlib
import Theorems.Thm_BoundedPrimeGap_bounded_prime_gap_246_v2
import Definitions.Def_E5_Defs
import Theorems.Thm_Erdos5_mem_limitPointSet_iff_frequently
import Theorems.Thm_Erdos5_frequently_normalizedGap_lt

section
open Filter MeasureTheory Real Set
open scoped Topology

namespace Erdos5

/-- The normalised prime gaps are nonnegative. -/
theorem normalizedGap_nonneg (n : ℕ) : 0 ≤ normalizedGap n :=
  div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)

end Erdos5
end

open Filter Real
open scoped Topology
open Erdos5
theorem solution : (0 : ℝ) ∈ limitPointSet := by
  rw [mem_limitPointSet_iff_frequently]
  intro ε hε
  refine (frequently_normalizedGap_lt hε).mono fun n hn => ?_
  rwa [sub_zero, abs_of_nonneg (normalizedGap_nonneg n)]
