import Mathlib

open Finset

theorem ElliottHalberstam.duality {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : ι → κ → ℂ) {D : ℝ}
    (hD : 0 ≤ D)
    (h : ∀ b : ι → ℂ, ∑ n ∈ t, ‖∑ r ∈ s, b r * c r n‖ ^ 2 ≤ D * ∑ r ∈ s, ‖b r‖ ^ 2)
    (a : κ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ t, a n * c r n‖ ^ 2 ≤ D * ∑ n ∈ t, ‖a n‖ ^ 2 := by sorry
