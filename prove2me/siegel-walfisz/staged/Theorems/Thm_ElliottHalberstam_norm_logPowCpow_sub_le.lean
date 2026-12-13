import Mathlib
import Definitions.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.norm_logPowCpow_sub_le (j : ℕ) {s : ℂ} (hs : 1 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : x ∈ Set.Icc (n : ℝ) (n + 1)) (hy : y ∈ Set.Icc (n : ℝ) (n + 1)) :
    ‖logPowCpow j s y - logPowCpow j s x‖
      ≤ (j + ‖s‖) * (2 + Real.log n) ^ j / (n : ℝ) ^ 2 * ‖y - x‖ := by sorry
