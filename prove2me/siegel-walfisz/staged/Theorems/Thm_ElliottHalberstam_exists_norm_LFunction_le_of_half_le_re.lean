import Mathlib
import Definitions.Def_EH_LFunctionStrip

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.exists_norm_LFunction_le_of_half_le_re :
    ∃ K > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (Φ : ZMod q → ℂ), ∑ i, Φ i = 0 → (∀ i, ‖Φ i‖ ≤ 1) →
      ∀ s : ℂ, 1 / 2 ≤ s.re → ‖ZMod.LFunction Φ s‖ ≤ K * q * ‖s‖ := by sorry
