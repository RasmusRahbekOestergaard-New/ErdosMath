import Mathlib
import Definitions.Def_EH_LargeSieve
import Definitions.Def_EH_LargeSieveCharacters

open Finset

theorem ElliottHalberstam.farey_spaced {Q : ℕ} : ∀ p ∈ fareyIndex Q, ∀ p' ∈ fareyIndex Q, p ≠ p' →
    1 / (Q : ℝ) ^ 2 ≤ distInt (fareyPoint p - fareyPoint p') := by sorry
