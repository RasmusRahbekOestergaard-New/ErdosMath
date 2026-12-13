import Mathlib
import Definitions.Def_TP_ThreePrimes_Arcs

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical
open ThreePrimes

theorem ThreePrimes.one_div_le_distInt {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : ¬ (n : ℤ) ∣ m) :
    1 / (n : ℝ) ≤ distInt ((m : ℝ) / n) := by sorry
