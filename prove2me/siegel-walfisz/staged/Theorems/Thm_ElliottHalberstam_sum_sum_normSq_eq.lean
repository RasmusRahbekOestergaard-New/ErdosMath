import Mathlib
import Definitions.Def_EH_LargeSieve

open Finset
open ElliottHalberstam
variable {ι : Type*}

theorem ElliottHalberstam.sum_sum_normSq_eq (α : ι → ℝ) (s : Finset ι) (b : ι → ℂ) (c : ℝ) (K : ℕ) :
    ((∑ k ∈ range K, ∑ l ∈ range K, ‖∑ r ∈ s, b r * eC ((c + k + l) * α r)‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ s, ∑ r' ∈ s, b r * (starRingEnd ℂ) (b r') *
        (eC (c * (α r - α r')) * (∑ k ∈ range K, eC (k * (α r - α r'))) ^ 2) := by sorry
