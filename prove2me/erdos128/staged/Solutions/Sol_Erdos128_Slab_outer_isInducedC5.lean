import Mathlib
import Definitions.Def_E128_Grotzsch

open Erdos128
open Erdos128.Slab
open Finset
theorem solution : IsInducedC5 grotzsch outer where
  inj := Fin.castLE_injective (by norm_num)
  adj := by decide
