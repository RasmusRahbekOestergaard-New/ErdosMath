import Mathlib
import Definitions.Def_E5_Defs

open Filter MeasureTheory Real Set
open scoped Topology
open Erdos5

theorem Erdos5.mem_limitPointSet_iff_frequently (x : ℝ) : x ∈ limitPointSet ↔
    ∀ ε > 0, ∃ᶠ n in atTop, |normalizedGap n - x| < ε := by sorry
