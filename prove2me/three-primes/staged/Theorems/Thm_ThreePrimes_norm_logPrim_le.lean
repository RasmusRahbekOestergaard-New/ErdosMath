import Mathlib
import Definitions.Def_TP_ThreePrimes_ZetaLogSeries

open Finset Filter Topology
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.norm_logPrim_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : 1 ≤ ‖s - 1‖) (j : ℕ) {u : ℝ}
    (hu : 1 ≤ u) :
    ‖logPrim s j u‖ ≤ (j + 1).factorial * (1 + Real.log u) ^ j * u ^ (1 - s.re) := by sorry
