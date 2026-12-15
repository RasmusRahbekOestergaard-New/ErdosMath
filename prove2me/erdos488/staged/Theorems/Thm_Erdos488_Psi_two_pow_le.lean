import Mathlib
import Definitions.Def_E488_Smooth

open Finset Filter Topology
open scoped Classical
open Erdos488

theorem Erdos488.Psi_two_pow_le (L : ℕ) : Psi (2 ^ L) ≤ (L + 1) ^ (Nat.primesBelow 62).card := by sorry
