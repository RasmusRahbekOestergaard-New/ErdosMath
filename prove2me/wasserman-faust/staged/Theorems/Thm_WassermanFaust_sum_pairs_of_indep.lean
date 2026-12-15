import Mathlib
import Definitions.Def_WF_Bernoulli

open Finset MeasureTheory ProbabilityTheory
open WassermanFaust
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
omit [IsProbabilityMeasure μ] in

theorem WassermanFaust.sum_pairs_of_indep (q : ι → ℝ)
    (hP₂ : ∀ K ∈ subsets V k, ∀ L ∈ subsets V k, K ≠ L → ∀ u v,
      P2 μ cls K L u v = q u * q v) (u v : ι) :
    ∑ p ∈ subsets V k ×ˢ subsets V k, P2 μ cls p.1 p.2 u v =
      ∑ K ∈ subsets V k, P2 μ cls K K u v +
        (Fintype.card V).choose k * (((Fintype.card V).choose k - 1 : ℕ) * (q u * q v)) := by sorry
