import Mathlib

open Filter MeasureTheory Real Set
open scoped Topology

/-- The prime gap: the difference between the `n+1`-th and `n`-th prime
(0-indexed: `primeGap 0 = 3 - 2`).  Same definition as in formal-conjectures. -/
noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

namespace Erdos5

/-- The normalised prime gap `(p (n+1) - p n) / log n`. -/
noncomputable def normalizedGap (n : ℕ) : ℝ := primeGap n / log n

/-- The set `S` of (finite) limit points of `(p (n+1) - p n) / log n`. -/
def limitPointSet : Set ℝ := {x : ℝ | MapClusterPt x atTop normalizedGap}

/-- **Erdős Problem 5** (open), as stated in formal-conjectures (`erdos_5`): for every
`C ≥ 0` there is an infinite sequence `n_i` with `(p (n_i+1) - p (n_i)) / log n_i → C`. -/
def Conjecture : Prop :=
  ∀ C : ℝ, 0 ≤ C →
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 C)

/-- The set form of the problem (`erdos_5.variants.limit_point_set`): `S = [0, ∞)`. -/
def ConjectureSet : Prop := limitPointSet = Ici 0

/-- The statement of Westzynthius' theorem `∞ ∈ S` (`erdos_5.variants.westzynthius`). -/
def InftyMem : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop atTop

end Erdos5
