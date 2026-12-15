import Mathlib
import Definitions.Def_AR_Basic

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}

theorem AugmentedRank.Halving.homogeneous (hH : Halving E) {a : Fin n → ℕ} {m N : ℕ} (_hN : 0 < N)
    (h₁ : PowMem E m a) (h₂ : PowMem E (N * m + 1) (N • a)) : PowMem E (m + 1) a := by sorry
