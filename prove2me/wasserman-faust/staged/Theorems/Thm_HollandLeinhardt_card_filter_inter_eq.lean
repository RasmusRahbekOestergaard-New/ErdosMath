import Mathlib
import Definitions.Def_HL_Counting

open Finset
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem HollandLeinhardt.card_filter_inter_eq {k : ℕ} (K : Finset V) (hK : #K = k) (j : ℕ) :
    #{L ∈ subsets V k | #(K ∩ L) = j} = k.choose j * (Fintype.card V - k).choose (k - j) := by sorry
