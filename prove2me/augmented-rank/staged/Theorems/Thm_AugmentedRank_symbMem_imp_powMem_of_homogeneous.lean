import Mathlib
import Definitions.Def_AR_Basic

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}

theorem AugmentedRank.symbMem_imp_powMem_of_homogeneous
    (hom : ∀ (a : Fin n → ℕ) (m N : ℕ), 0 < N → PowMem E m a → PowMem E (N * m + 1) (N • a) →
      PowMem E (m + 1) a) :
    ∀ (a : Fin n → ℕ) (k : ℕ), SymbMem E k a → PowMem E k a := by sorry
