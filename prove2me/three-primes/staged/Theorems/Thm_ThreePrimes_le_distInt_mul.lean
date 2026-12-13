import Mathlib
import Definitions.Def_EH_LargeSieve
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.le_distInt_mul {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {d : ℤ} (hd0 : d ≠ 0) (hdq : 2 * |d| ≤ q) :
    1 / (2 * q) ≤ distInt (α * d) := by sorry
