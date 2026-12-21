import Mathlib
import Definitions.Def_E5_Rho

open Finset
open Erdos5
open Classical

theorem Erdos5.rho_of_squarefree (d : ℕ) {m : ℕ} (hm : Squarefree m) :
    rho d m = 2 ^ #{p ∈ m.primeFactors | ¬ p ∣ d} := by sorry
