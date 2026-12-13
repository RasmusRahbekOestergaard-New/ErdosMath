import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_primSq_le (x : ℝ) (r : ℕ) :
    ∑ d ∈ Icc 1 r, (d : ℝ) / d.totient * primSq x d ≤
      (4 * ⌊x⌋₊ + 5 * (r : ℝ) ^ 2 + 4) * ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 := by sorry
