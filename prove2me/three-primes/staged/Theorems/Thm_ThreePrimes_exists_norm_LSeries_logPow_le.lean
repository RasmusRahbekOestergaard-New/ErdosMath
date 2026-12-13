import Mathlib
import Definitions.Def_TP_ThreePrimes_ZetaLogSeries

open Finset Filter Topology
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_LSeries_logPow_le (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, 1 < s.re → 1 ≤ |s.im| →
      ‖LSeries (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ C * (1 + Real.log ‖s‖) ^ (j + 1) := by sorry
