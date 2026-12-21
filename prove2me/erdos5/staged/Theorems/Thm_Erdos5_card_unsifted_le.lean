import Mathlib
import Definitions.Def_E5_Covering

open Finset
open Erdos5

theorem Erdos5.card_unsifted_le (C z y : ℕ) :
    (unsifted (C * y) z y).card ≤
      2 ^ (z + 1).primesBelow.card * (C * y).sqrt + C * Nat.primeCounting (C * y) := by sorry
