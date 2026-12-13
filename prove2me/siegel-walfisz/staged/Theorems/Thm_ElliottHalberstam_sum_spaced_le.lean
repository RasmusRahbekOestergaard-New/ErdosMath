import Mathlib
import Definitions.Def_EH_LargeSieve

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.sum_spaced_le {ι : Type*} [DecidableEq ι] (α : ι → ℝ) (s : Finset ι) {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (r : ι)
    (hr : r ∈ s) :
    ∑ r' ∈ s.erase r, 1 / (4 * distInt (α r' - α r) ^ 2) ≤ 1 / δ ^ 2 := by sorry
