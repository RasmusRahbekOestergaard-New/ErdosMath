import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] {S₀ : Stage E}

theorem Erdos910.Rudin.Chains.J_eq_of_inter {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) :
    ∀ d, ∀ pc ∈ pieces S₀ s a b d, ∀ pc' ∈ pieces S₀ s a b d,
      (pc.J ∩ pc'.J).Nonempty → pc = pc' := by sorry
