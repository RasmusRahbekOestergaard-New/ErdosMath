import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_PositiveMeasure

open Finset Filter Real MeasureTheory
open scoped Topology
open Erdos5

theorem Erdos5.eventually_mem_thickening {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, normalizedGap n ∈ Set.Icc (1 / 393216 : ℝ) 64 →
      normalizedGap n ∈ Metric.thickening ρ limitPointsWindow := by sorry
