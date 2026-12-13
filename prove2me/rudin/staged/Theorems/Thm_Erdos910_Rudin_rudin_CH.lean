import Mathlib
import Definitions.Def_Rudin_Construction
import Definitions.Def_Rudin_Continuum_Case2Tools
import Definitions.Def_Rudin_Continuum_Lemma4

open Set Metric Topology Cardinal
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]

theorem Erdos910.Rudin.rudin_CH : (ℵ₁ = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧
    M.Nontrivial ∧ ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable := by sorry
