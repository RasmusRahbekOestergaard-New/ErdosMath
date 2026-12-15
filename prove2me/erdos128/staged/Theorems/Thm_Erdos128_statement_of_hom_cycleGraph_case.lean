import Mathlib
import Definitions.Def_E128_Blowup

open Erdos128
open SimpleGraph Finset

theorem Erdos128.statement_of_hom_cycleGraph_case :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), DenseOnHalves G → IsEmpty (G →g cycleGraph 5) := by sorry
