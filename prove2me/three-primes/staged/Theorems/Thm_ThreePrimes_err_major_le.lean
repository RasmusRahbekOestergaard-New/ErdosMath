import Mathlib
import Definitions.Def_TP_ThreePrimes_Assembly
import Definitions.Def_TP_ThreePrimes_PsiBounds
import Definitions.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.err_major_le {lam ℓ n m P C δ Q2 : ℝ} (hlam1 : 1 ≤ lam) (hlam2ℓ : lam ≤ 2 * ℓ)
    (hP0 : 0 < P) (hPle : P ≤ lam ^ 12) (hC : 0 ≤ C) (hK6 : 24 * 384 * C * 2 ^ 80 ≤ lam ^ 6)
    (hpoly : 1152 * lam ^ 60 ≤ n) (hn : 0 < n) (hm : 0 < m) (hQ2 : Q2 ≤ n * lam ^ 2)
    (hδ0 : 0 ≤ δ) (hδle : δ ≤ 8 * (C * n / ℓ ^ 80) * P ^ 4 + P * lam) :
    P ^ 2 * (3 / 2 * δ * (m * Q2 + m * n)) ≤ m * n ^ 2 / 192 := by sorry
