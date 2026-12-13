import Mathlib
import Definitions.Def_Rudin_Continua

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [MetricSpace E]
variable {K : Set E} {p q : E}

theorem Erdos910.Rudin.closure_eq_of_countable_inter_composant (hK : IsContinuum K) {M N : Set E}
    (hMK : M ⊆ K) (hcount : ∀ p, (M ∩ composant K p).Countable) (hNM : N ⊆ M)
    (hN : IsPreconnected N) (hNt : N.Nontrivial) : closure N = K := by sorry
