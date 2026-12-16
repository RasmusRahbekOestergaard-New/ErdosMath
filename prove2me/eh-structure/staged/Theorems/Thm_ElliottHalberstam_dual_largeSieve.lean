import Mathlib
import Definitions.Def_EH_LargeSieve

open Finset
open ElliottHalberstam
variable {ι : Type*}
variable [DecidableEq ι]

theorem ElliottHalberstam.dual_largeSieve (α : ι → ℝ) (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (b : ι → ℂ) (c : ℝ)
    (N : ℕ) :
    ∑ n ∈ range N, ‖∑ r ∈ s, b r * eC ((c + n) * α r)‖ ^ 2 ≤
      (4 * N + 5 / δ + 4) * ∑ r ∈ s, ‖b r‖ ^ 2 := by sorry
