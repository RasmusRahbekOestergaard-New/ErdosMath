import Mathlib
import Definitions.Def_E307_Basic

open Erdos307
open Finset

theorem Erdos307.prod_pos_of {S : Finset ℕ} (hS : ∀ s ∈ S, 0 < s) : 0 < ∏ t ∈ S, t := by sorry
