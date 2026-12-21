import Mathlib
import Definitions.Def_Sieve_SelbergBounds_defs
import Theorems.Thm_SelbergSieve_selberg_bound_simple
import Definitions.Def_E5_TwinSieve

open Finset
open scoped ArithmeticFunction.omega
open Erdos5
variable (d x Y : ℕ) (hd : Even d) (hY : 1 ≤ Y)

theorem Erdos5.six_pow_card_primeFactors_le {m : ℕ} (hm : Squarefree m) :
    (6 : ℝ) ^ #m.primeFactors ≤ (m : ℝ) ^ 3 := by sorry
