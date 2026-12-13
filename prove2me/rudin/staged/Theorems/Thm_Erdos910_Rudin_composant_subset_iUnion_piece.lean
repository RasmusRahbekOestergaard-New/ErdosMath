import Mathlib
import Definitions.Def_Rudin_Composants

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [MetricSpace E] {K : Set E}

theorem Erdos910.Rudin.composant_subset_iUnion_piece (q : ℕ → E) (hqd : K ⊆ closure (range q)) (p : E) :
    composant K p ⊆ ⋃ (m : ℕ) (n : ℕ), piece K (q m) (1 / ((n : ℝ) + 1)) p := by sorry
