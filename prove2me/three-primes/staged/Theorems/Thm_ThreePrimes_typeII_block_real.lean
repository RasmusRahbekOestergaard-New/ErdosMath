import Mathlib
import Definitions.Def_TP_ThreePrimes_Vinogradov

open Finset Complex ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ThreePrimes

theorem ThreePrimes.typeII_block_real {N U V q : ℕ} (hq : 2 ≤ q) (hU : 1 ≤ U) (hV : 1 ≤ V) {M k : ℝ}
    (hM0 : 0 < M) (hk0 : 0 ≤ k) (hMk : M * k ≤ N) (hMU : (U : ℝ) ≤ M) (hMV : M * V ≤ N) :
    M * k * ((4 * k / q + 1) * (2 * M + 4 * q * (1 + Real.log (2 * q)))) ≤ N * WII q N U V := by sorry
