import Mathlib
import Definitions.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {X : Type} [TopologicalSpace X]

theorem Erdos910.Rudin.exit_core {g : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    {U O Sc : Set X} (hO : IsOpen O) (hUO : ∀ x ∈ Icc a b, g x ∈ U ↔ g x ∈ O)
    (hSc : IsClosed Sc) (hcl : ∀ x ∈ Icc a b, g x ∈ closure U → g x ∈ Sc → g x ∈ U)
    (ha : g a ∈ U) (haS : g a ∈ Sc) (hb : ¬ (g b ∈ U ∧ g b ∈ Sc)) :
    ∃ p ∈ Icc a b, g p ∈ U ∧ g p ∉ Sc ∧ ∀ x ∈ Icc a p, g x ∈ U := by sorry
