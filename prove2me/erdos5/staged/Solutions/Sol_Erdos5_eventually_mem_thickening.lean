import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_PositiveMeasure

open Finset Filter Real MeasureTheory
open scoped Topology
open Erdos5
theorem solution {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, normalizedGap n ∈ Set.Icc (1 / 393216 : ℝ) 64 →
      normalizedGap n ∈ Metric.thickening ρ limitPointsWindow := by
  by_contra h
  rw [not_eventually] at h
  have hf : ∃ᶠ n in atTop, normalizedGap n ∈
      Set.Icc (1 / 393216 : ℝ) 64 \ Metric.thickening ρ limitPointsWindow :=
    h.mono fun n hn => by
      rw [Classical.not_imp] at hn
      exact ⟨hn.1, hn.2⟩
  obtain ⟨a, ha, hcl⟩ :=
    (isCompact_Icc.diff Metric.isOpen_thickening).exists_mapClusterPt_of_frequently hf
  exact ha.2 (Metric.self_subset_thickening hρ _ ⟨hcl, ha.1⟩)
