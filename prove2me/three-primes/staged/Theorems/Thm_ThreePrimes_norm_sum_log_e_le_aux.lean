import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_EH_SiegelWalfiszReduction
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.norm_sum_log_e_le_aux (X : ℕ) (β : ℝ) {B : ℝ}
    (hB : ∀ m, m ≤ X + 1 → ‖∑ n ∈ range m, eC (n * β)‖ ≤ B) :
    ‖∑ n ∈ Ioc 0 X, (Real.log n : ℂ) * e (n * β)‖ ≤ B * (2 * Real.log (X + 1)) := by sorry
