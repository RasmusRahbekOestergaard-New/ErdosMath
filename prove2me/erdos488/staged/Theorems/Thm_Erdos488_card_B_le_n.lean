import Mathlib
import Definitions.Def_E488_Counting

open Finset
open scoped Classical
open Erdos488
variable (T : ℕ)

theorem Erdos488.card_B_le_n (hT : 1 ≤ T) :
    #{k ∈ Icc 1 (67 * T - 1) | k ∈ Bset (Aset T)} = #(Aset T) := by sorry
