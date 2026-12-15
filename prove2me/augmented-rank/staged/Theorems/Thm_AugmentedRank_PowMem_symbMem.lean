import Mathlib
import Definitions.Def_AR_Basic

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}

theorem AugmentedRank.PowMem.symbMem {t : ℕ} {a : Fin n → ℕ} (h : PowMem E t a) : SymbMem E t a := by sorry
