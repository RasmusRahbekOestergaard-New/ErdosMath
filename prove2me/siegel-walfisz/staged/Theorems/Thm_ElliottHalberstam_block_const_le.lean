import Mathlib
import Definitions.Def_EH_TypeIIEstimate

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam

theorem ElliottHalberstam.block_const_le {m n x q u v : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m * n ≤ x)
    (hmv : m * v ≤ x) (hnu : n * u ≤ x) (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q) :
    √(8 * m + 5 * q ^ 2 + 8) * √(4 * n + 5 * q ^ 2 + 8) * (√m * √n) ≤
      14 * x + 9 * q * x / √v + 8 * q * x / √u + 5 * q ^ 2 * √x := by sorry
