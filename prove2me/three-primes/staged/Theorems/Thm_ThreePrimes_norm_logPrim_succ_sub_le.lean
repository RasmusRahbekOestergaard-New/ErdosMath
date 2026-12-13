import Mathlib
import Definitions.Def_TP_ThreePrimes_ZetaLogSeries

open Finset Filter Topology
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.norm_logPrim_succ_sub_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) (j : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖logPrim s j ((n : ℝ) + 1) - logPrim s j n - logPowCpow j s n‖ ≤
      (j + ‖s‖) * (2 + Real.log n) ^ j / (n : ℝ) ^ 2 := by sorry
