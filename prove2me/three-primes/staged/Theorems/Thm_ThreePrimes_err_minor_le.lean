import Mathlib
import Definitions.Def_TP_ThreePrimes_Assembly
import Definitions.Def_TP_ThreePrimes_PsiBounds
import Definitions.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.err_minor_le {lam n m P Q2 : ℝ} (hlam : 100000 ≤ lam) (hP : lam ^ 12 / 2 ≤ P)
    (hn : 0 < n) (hm : 0 < m) (hQ2 : Q2 ≤ n * lam ^ 2) :
    173 * lam ^ 3 * n / Real.sqrt P * (m * Q2) ≤ m * n ^ 2 / 192 := by sorry
