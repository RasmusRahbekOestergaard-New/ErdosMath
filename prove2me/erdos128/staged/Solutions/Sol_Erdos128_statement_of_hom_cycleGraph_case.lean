import Mathlib
import Definitions.Def_E128_Blowup
import Theorems.Thm_Erdos128_not_denseOnHalves_of_hom_cycleGraph

open Erdos128
open SimpleGraph Finset
theorem solution :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), DenseOnHalves G → IsEmpty (G →g cycleGraph 5) :=
  fun _ _ _ hG => ⟨fun f => not_denseOnHalves_of_hom_cycleGraph f hG⟩
