import Mathlib
import Definitions.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
variable {Z : Type*} [TopologicalSpace Z]

theorem Erdos910.Rudin.exists_countable_cover {g : ℝ → Z} {α β : ℝ} (hg : ContinuousOn g (Icc α β))
    {Y O : Set Z} (hY : g '' Icc α β ⊆ Y) (hO : IsOpen O) :
    ∃ T : Set Z, T.Countable ∧ T ⊆ Y ∩ O ∧
      ∀ x ∈ Icc α β, g x ∈ O → ∃ t ∈ T, g x ∈ connectedComponentIn (Y ∩ O) t := by sorry
