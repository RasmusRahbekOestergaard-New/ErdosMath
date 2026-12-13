import Mathlib
import Definitions.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {X : Type} [TopologicalSpace X]

theorem Erdos910.Rudin.exit_point {g : ℝ → X} {a b : ℝ} (hg : ContinuousOn g (uIcc a b))
    {U O Sc : Set X} (hO : IsOpen O) (hUO : ∀ x ∈ uIcc a b, g x ∈ U ↔ g x ∈ O)
    (hSc : IsClosed Sc) (hcl : ∀ x ∈ uIcc a b, g x ∈ closure U → g x ∈ Sc → g x ∈ U)
    (ha : g a ∈ U) (haS : g a ∈ Sc) (hb : ¬ (g b ∈ U ∧ g b ∈ Sc)) :
    ∃ p ∈ uIcc a b, g p ∈ U ∧ g p ∉ Sc ∧ ∀ x ∈ uIcc a p, g x ∈ U := by sorry
