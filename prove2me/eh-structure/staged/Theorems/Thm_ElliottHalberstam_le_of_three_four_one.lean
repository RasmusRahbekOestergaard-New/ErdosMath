import Mathlib
import Definitions.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.le_of_three_four_one {P L R a b T x κ c : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (h : 1 ≤ P ^ 3 * L ^ 4 * R) (hx : 0 < x) (hT : 1 ≤ T) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hPa : P ≤ a * T / x) (hRb : R ≤ b * T / κ)
    (hc : c = 1 / (a * b)) :
    c * x ^ (3 / 4 : ℝ) * κ / T ≤ L := by sorry
