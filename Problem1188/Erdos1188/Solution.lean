import Erdos1188.Statement
import Research.SparseAsymptotic

/-!
# Erdős Problem 1188: bridge to the formal-conjectures statement

`Research.coveringCount` (from the copied proof) and `Erdos1188.coveringCount` (from
formal-conjectures) are the same number: the definitions agree term for term, and the only
difference is how the classical decidability instance of the filter is introduced.
-/

namespace Erdos1188

open Filter
open scoped Topology

theorem isMinimal_iff (S : Finset CongruenceClass) :
    IsMinimalDistinctCoveringSystem S ↔ Research.IsMinimalDistinctCoveringSystem S :=
  Iff.rfl

theorem classesUpTo_eq (x : ℕ) : ClassesUpTo x = Research.ClassesUpTo x := rfl

/-- The two counting functions agree. -/
theorem coveringCount_eq (x : ℕ) : coveringCount x = Research.coveringCount x := by
  classical
  unfold coveringCount Research.coveringCount Research.MinimalDistinctCoveringSystemsUpTo
  congr 1

/-- **Erdős Problem 1188**, in the exact form `erdos_1188` of formal-conjectures:
`log log F(x) / log x → 1`. -/
theorem erdos_1188 :
    Tendsto (fun x : ℕ => Real.log (Real.log (coveringCount x : ℝ)) / Real.log (x : ℝ))
      atTop (𝓝 1) := by
  simpa only [coveringCount_eq] using Research.erdos1188_loglog_ratio_tendsto_one

theorem statement : Statement := erdos_1188

end Erdos1188
