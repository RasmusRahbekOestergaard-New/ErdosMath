import Mathlib
import Definitions.Def_HL_Counting

open Finset
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem HollandLeinhardt.pairsWith_self (k : ℕ) :
    pairsWith V k k = (subsets V k).map ⟨fun K => (K, K), fun _ _ h => (Prod.mk.inj h).1⟩ := by sorry
