import Mathlib
import Theorems.Thm_BoundedPrimeGap_bounded_prime_gap_246_v2
import Definitions.Def_E5_Defs
import Theorems.Thm_Erdos5_zero_mem_limitPointSet

section
open Filter MeasureTheory Real Set
open scoped Topology

namespace Erdos5

/-- Membership in `limitPointSet` is the existence of a sequence of indices along which the
normalised gaps converge. -/
theorem mem_limitPointSet_iff (x : ℝ) : x ∈ limitPointSet ↔
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 x) :=
  ⟨fun hx => hx.tendsto_subseq, fun ⟨_n, hn, h⟩ => h.mapClusterPt.of_comp hn.tendsto_atTop⟩

end Erdos5
end

open Filter Real
open scoped Topology
open Erdos5
theorem solution :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 0) :=
  (mem_limitPointSet_iff 0).1 zero_mem_limitPointSet
