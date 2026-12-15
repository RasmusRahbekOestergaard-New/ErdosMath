import Mathlib
import Definitions.Def_E307_Basic

open Erdos307
open Finset
theorem solution {S : Finset ℕ} (hS : ∀ s ∈ S, 0 < s) : 0 < ∏ t ∈ S, t :=
  prod_pos hS
