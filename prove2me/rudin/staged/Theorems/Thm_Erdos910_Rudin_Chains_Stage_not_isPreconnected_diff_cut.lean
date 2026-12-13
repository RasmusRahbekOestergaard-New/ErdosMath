import Mathlib
import Definitions.Def_Rudin_Continuum_Separation

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E]

theorem Erdos910.Rudin.Chains.Stage.not_isPreconnected_diff_cut (S : Stage E) {K : Set E}
    (hK : K ⊆ S.φ '' rect S.L) {x₀ : ℝ} (h1 : 1 < x₀) (h2 : x₀ + 1 < S.L) {p q : E}
    (hp : p ∈ K) (hp0 : p ∈ S.φ '' slink 0) (hq : q ∈ K) (hq1 : q ∈ S.φ '' slink (S.L - 1)) :
    ¬ IsPreconnected (K \ (K ∩ S.cut x₀)) := by sorry
