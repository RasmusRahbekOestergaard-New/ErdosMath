import Mathlib
import Definitions.Def_E5_Covering
import Definitions.Def_E5_Defs

open Finset Filter Real
open scoped Topology
open Erdos5

theorem Erdos5.card_primes_Ioc (y w : ℕ) (hyw : y ≤ w) :
    ((Ioc y w).filter Nat.Prime).card = Nat.primeCounting w - Nat.primeCounting y := by sorry
