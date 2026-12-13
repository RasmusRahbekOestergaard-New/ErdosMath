import Mathlib
import Definitions.Def_EH_LargeSieve
import Definitions.Def_TP_ThreePrimes_CircleMethod

open Finset ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.sum_min_spaced_le {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (s : Finset ι) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (x r - x r')) {Y : ℝ} (hY : 0 ≤ Y)
    (g : ι → ℝ) (hgY : ∀ r ∈ s, g r ≤ Y) (hgd : ∀ r ∈ s, g r * distInt (x r) ≤ 1) :
    ∑ r ∈ s, g r ≤ 2 * Y + 2 / δ * (1 + Real.log (1 / δ)) := by sorry
