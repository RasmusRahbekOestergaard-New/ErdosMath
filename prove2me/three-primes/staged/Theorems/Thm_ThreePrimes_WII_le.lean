import Mathlib
import Definitions.Def_TP_ThreePrimes_Assembly
import Definitions.Def_TP_ThreePrimes_PsiBounds
import Definitions.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.WII_le {q N U V : ℕ} {p : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : 1 ≤ q) (hqN : q ≤ N)
    (hU : 1 ≤ U) (hV : 1 ≤ V) :
    WII q N U V ≤ (1 + Real.log (2 * N)) * (8 * N / p + 16 * N / U + 2 * N / V + 4 * q) := by sorry
