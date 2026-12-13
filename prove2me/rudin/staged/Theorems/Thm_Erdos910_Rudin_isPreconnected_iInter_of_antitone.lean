import Mathlib
import Definitions.Def_Rudin_Continuum_Indec

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type} [MetricSpace E]

theorem Erdos910.Rudin.isPreconnected_iInter_of_antitone {K : ℕ → Set E} (hK : Antitone K)
    (hc : ∀ n, IsCompact (K n)) (hp : ∀ n, IsPreconnected (K n)) : IsPreconnected (⋂ n, K n) := by sorry
