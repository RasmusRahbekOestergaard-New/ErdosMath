import Mathlib
import Definitions.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction Filter Asymptotics
open ThreePrimes

theorem ThreePrimes.eventually_log_pow_le_sqrt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 6 * Real.log N ^ 4 ≤ ε * Real.sqrt N := by sorry
