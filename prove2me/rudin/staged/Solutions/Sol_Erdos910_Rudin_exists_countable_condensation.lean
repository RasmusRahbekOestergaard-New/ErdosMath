import Mathlib
import Definitions.Def_Rudin_Construction

open Set Metric Topology Cardinal Ordinal Order
open Erdos910
open Erdos910.Rudin
theorem solution {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (Y : Set X) :
    ∃ C ⊆ Y, C.Countable ∧ ∀ y ∈ Y \ C, ∀ U, IsOpen U → y ∈ U → ¬ (U ∩ Y).Countable := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis X
  set v := {U ∈ b | (U ∩ Y).Countable}
  refine ⟨⋃ U ∈ v, U ∩ Y, iUnion₂_subset fun _ _ => inter_subset_right,
    (hbc.mono (sep_subset _ _)).biUnion fun U hU => hU.2, ?_⟩
  rintro y ⟨hyY, hyC⟩ U hU hyU hUc
  obtain ⟨U', hU'b, hyU', hU'U⟩ := hb.exists_subset_of_mem_open hyU hU
  exact hyC (mem_iUnion₂.2 ⟨U', ⟨hU'b, hUc.mono (inter_subset_inter_left _ hU'U)⟩, hyU', hyY⟩)
