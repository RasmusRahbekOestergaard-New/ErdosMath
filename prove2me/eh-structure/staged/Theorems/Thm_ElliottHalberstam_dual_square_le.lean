import Mathlib
import Definitions.Def_EH_LargeSieve

open Finset
open ElliottHalberstam
variable {ι : Type*}
variable [DecidableEq ι]

theorem ElliottHalberstam.dual_square_le (α : ι → ℝ) (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (b : ι → ℂ) (c : ℝ)
    (K : ℕ) :
    ∑ k ∈ range K, ∑ l ∈ range K, ‖∑ r ∈ s, b r * eC ((c + k + l) * α r)‖ ^ 2 ≤
      ((K : ℝ) ^ 2 + 1 / δ ^ 2) * ∑ r ∈ s, ‖b r‖ ^ 2 := by sorry
