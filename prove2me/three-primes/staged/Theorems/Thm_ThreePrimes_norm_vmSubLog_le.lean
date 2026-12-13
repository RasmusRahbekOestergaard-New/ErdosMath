import Mathlib
import Definitions.Def_EH_UnsmoothedSums
import Definitions.Def_TP_ThreePrimes_ZetaDBound

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.norm_vmSubLog_le (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖vmSubLog k n‖ ≤ (1 + Real.log n) ^ (k + 1) := by sorry
