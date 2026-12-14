import Erdos5.Zero
import Erdos5.Westzynthius
import Erdos5.PositiveMeasure

/-!
# The solved variants of `erdos_5` in formal-conjectures

The three statements below are copied verbatim from
`FormalConjectures/ErdosProblems/5.lean` of google-deepmind/formal-conjectures (Apache 2.0),
where they are stated with `sorry`; here they are proved.  The definitions `primeGap`,
`normalizedGap` and `limitPointSet` they refer to are the copies in `Erdos5.Defs`.
-/

open Filter MeasureTheory Real Set
open scoped Topology

namespace Erdos5

/-- `∞ ∈ S` by Westzynthius' result on large prime gaps. -/
theorem erdos_5.variants.westzynthius :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop atTop :=
  inftyMem

/-- `0 ∈ S` by the work of Goldston, Pintz, and Yıldırım on small prime gaps. -/
theorem erdos_5.variants.goldston_pintz_yildirim : (0 : ℝ) ∈ limitPointSet :=
  zero_mem_limitPointSet

/-- Erdős and Ricci independently showed that `S` has positive Lebesgue measure. -/
theorem erdos_5.variants.erdos_ricci : 0 < volume limitPointSet :=
  volume_limitPointSet_pos

end Erdos5
