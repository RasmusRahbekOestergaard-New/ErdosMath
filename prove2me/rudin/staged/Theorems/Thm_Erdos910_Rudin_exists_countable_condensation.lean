import Mathlib
import Definitions.Def_Rudin_Construction

open Set Metric Topology Cardinal Ordinal Order
open Erdos910
open Erdos910.Rudin

theorem Erdos910.Rudin.exists_countable_condensation {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (Y : Set X) :
    ∃ C ⊆ Y, C.Countable ∧ ∀ y ∈ Y \ C, ∀ U, IsOpen U → y ∈ U → ¬ (U ∩ Y).Countable := by sorry
