import Mathlib
import Definitions.Def_TP_ThreePrimes_Assembly
import Definitions.Def_TP_ThreePrimes_PsiBounds
import Definitions.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.norm_S_minor_le {M N P j : ℕ} (hP : 2 ≤ P) (hPN : 2 * P ^ 5 < N)
    (hj : j ∈ minor M N (P ^ 3) P) :
    ‖S N (j / M)‖ ≤ 173 * (1 + Real.log (2 * N)) ^ 3 * N / Real.sqrt P := by sorry
