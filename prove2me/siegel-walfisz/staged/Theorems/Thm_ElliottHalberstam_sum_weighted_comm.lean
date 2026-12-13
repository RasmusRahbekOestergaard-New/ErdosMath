import Mathlib

open Finset

theorem ElliottHalberstam.sum_weighted_comm {T : Type*} (S : Finset ℕ) (T' : Finset T) (w : ℕ → ℝ) (c : T → ℝ)
    {β : ℕ → Type*} (s : ∀ q, Finset (β q)) (g : T → ∀ q, β q → ℝ) :
    ∑ q ∈ S, w q * ∑ χ ∈ s q, ∑ t ∈ T', c t * g t q χ =
      ∑ t ∈ T', c t * ∑ q ∈ S, w q * ∑ χ ∈ s q, g t q χ := by sorry
