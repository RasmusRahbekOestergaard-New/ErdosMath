import Mathlib
import Definitions.Def_EH_LargeSieve
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_inv_le_one_add_log (J : ℕ) : ∑ j ∈ Icc 1 J, (1 : ℝ) / j ≤ 1 + Real.log J := by sorry
