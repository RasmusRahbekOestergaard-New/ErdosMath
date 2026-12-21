import Mathlib
import Definitions.Def_E5_Defs
import Theorems.Thm_Erdos5_isClosed_limitPointSet

section
open Filter MeasureTheory Real Set
open scoped Topology

namespace Erdos5

/-- Membership in `limitPointSet` is the existence of a sequence of indices along which the
normalised gaps converge. -/
theorem mem_limitPointSet_iff (x : ℝ) : x ∈ limitPointSet ↔
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 x) :=
  ⟨fun hx => hx.tendsto_subseq, fun ⟨_n, hn, h⟩ => h.mapClusterPt.of_comp hn.tendsto_atTop⟩

/-- The normalised prime gaps are nonnegative. -/
theorem normalizedGap_nonneg (n : ℕ) : 0 ≤ normalizedGap n :=
  div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)

/-- Every limit point of the normalised prime gaps is nonnegative. -/
theorem limitPointSet_subset_Ici : limitPointSet ⊆ Ici 0 := by
  intro x hx
  obtain ⟨n, -, h⟩ := (mem_limitPointSet_iff x).1 hx
  exact ge_of_tendsto' h fun i => normalizedGap_nonneg (n i)

end Erdos5
end

open Filter MeasureTheory Real Set
open scoped Topology
open Erdos5
theorem solution :
    Ici (0 : ℝ) ⊆ closure limitPointSet ↔ ConjectureSet := by
  rw [isClosed_limitPointSet.closure_eq]
  exact ⟨fun h => limitPointSet_subset_Ici.antisymm h, fun h => h.ge⟩
