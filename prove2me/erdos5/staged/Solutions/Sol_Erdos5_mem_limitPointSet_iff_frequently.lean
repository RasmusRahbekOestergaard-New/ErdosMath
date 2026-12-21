import Mathlib
import Definitions.Def_E5_Defs

open Filter MeasureTheory Real Set
open scoped Topology
open Erdos5
theorem solution (x : ℝ) : x ∈ limitPointSet ↔
    ∀ ε > 0, ∃ᶠ n in atTop, |normalizedGap n - x| < ε := by
  rw [limitPointSet, Set.mem_ofPred_eq, mapClusterPt_iff_frequently]
  constructor
  · intro h ε hε
    exact (h _ (Metric.ball_mem_nhds x hε)).mono fun n hn => by
      simpa [Real.dist_eq] using hn
  · intro h s hs
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
    exact (h ε hε).mono fun n hn => hεs (by simpa [Real.dist_eq] using hn)
