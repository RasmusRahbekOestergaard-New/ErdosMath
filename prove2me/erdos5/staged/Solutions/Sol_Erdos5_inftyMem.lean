import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs
import Theorems.Thm_Erdos5_frequently_le_normalizedGap

open Finset Filter Real
open scoped Topology
open Erdos5
theorem solution : InftyMem := by
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_frequently
    (P := fun i n => (i : ℝ) ≤ normalizedGap n) fun i => frequently_le_normalizedGap i
  exact ⟨φ, hφ, tendsto_atTop_mono h tendsto_natCast_atTop_atTop⟩
