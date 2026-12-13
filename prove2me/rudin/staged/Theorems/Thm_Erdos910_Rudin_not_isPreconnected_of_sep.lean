import Mathlib
import Definitions.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {X : Type} [TopologicalSpace X]

theorem Erdos910.Rudin.not_isPreconnected_of_sep {Y P₁ P₂ : Set X} (hY : Y = P₁ ∪ P₂)
    (h1 : Disjoint (closure P₁) P₂) (h2 : Disjoint P₁ (closure P₂)) (n1 : P₁.Nonempty)
    (n2 : P₂.Nonempty) : ¬ IsPreconnected Y := by sorry
