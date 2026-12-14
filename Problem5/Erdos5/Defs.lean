import Mathlib

/-!
# Erdős Problem 5: the statement

Let `p n` be the `n`-th prime and let `S` be the set of limit points of
`(p (n+1) - p n) / log n`.  Erdős asked whether `S = [0, ∞]`.

The definitions `primeGap`, `normalizedGap` and `limitPointSet` and the statements
`Erdos5.Conjecture`, `Erdos5.ConjectureSet` are copied from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/5.lean` and
`FormalConjecturesForMathlib/NumberTheory/PrimeGap.lean`, Apache 2.0, © The Formal Conjectures
Authors), so that the theorems proved in this folder are about exactly the objects of the
formalised statement.  The short lemmas in this file are the `category test` lemmas of that
file, with their proofs.
-/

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

/-- Membership in `limitPointSet` is the existence of a sequence of indices along which the
normalised gaps converge. -/
theorem mem_limitPointSet_iff (x : ℝ) : x ∈ limitPointSet ↔
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => normalizedGap (n i)) atTop (𝓝 x) :=
  ⟨fun hx => hx.tendsto_subseq, fun ⟨_n, hn, h⟩ => h.mapClusterPt.of_comp hn.tendsto_atTop⟩

/-- A criterion that is convenient for proofs: `x ∈ S` iff for every `ε > 0` there are
infinitely many `n` with `|normalizedGap n - x| < ε`. -/
theorem mem_limitPointSet_iff_frequently (x : ℝ) : x ∈ limitPointSet ↔
    ∀ ε > 0, ∃ᶠ n in atTop, |normalizedGap n - x| < ε := by
  rw [limitPointSet, Set.mem_ofPred_eq, mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε
    exact (h _ (Metric.ball_mem_nhds x hε)).mono fun n hn => by
      simpa [Real.dist_eq] using hn
  · intro h s hs
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
    exact (h ε hε).mono fun n hn => hεs (by simpa [Real.dist_eq] using hn)

/-- The normalised prime gaps are nonnegative. -/
theorem normalizedGap_nonneg (n : ℕ) : 0 ≤ normalizedGap n :=
  div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)

/-- Every limit point of the normalised prime gaps is nonnegative. -/
theorem limitPointSet_subset_Ici : limitPointSet ⊆ Ici 0 := by
  intro x hx
  obtain ⟨n, -, h⟩ := (mem_limitPointSet_iff x).1 hx
  exact ge_of_tendsto' h fun i => normalizedGap_nonneg (n i)

/-- The two forms of the problem are equivalent. -/
theorem conjecture_iff_conjectureSet : Conjecture ↔ ConjectureSet := by
  unfold Conjecture ConjectureSet
  simp_rw [← mem_limitPointSet_iff]
  exact ⟨fun h => limitPointSet_subset_Ici.antisymm h, fun h _ hC => h ▸ hC⟩

/-- `S` is closed (Weisenberg's remark on erdosproblems.com/5). -/
theorem isClosed_limitPointSet : IsClosed limitPointSet := isClosed_setOfPred_clusterPt

/-- Since `S` is closed, "`S` is dense in `[0, ∞)`" (the form in which Erdős asked the question
in 1965, 1985 and 1997) is the same as `S = [0, ∞)`. -/
theorem dense_iff_conjectureSet :
    Ici (0 : ℝ) ⊆ closure limitPointSet ↔ ConjectureSet := by
  rw [isClosed_limitPointSet.closure_eq]
  exact ⟨fun h => limitPointSet_subset_Ici.antisymm h, fun h => h.ge⟩

end Erdos5
