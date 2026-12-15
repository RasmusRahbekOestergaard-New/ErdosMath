import Mathlib
import Definitions.Def_EH_ExceptionalModuli
import Theorems.Thm_ElliottHalberstam_ordinaryModuli_saving

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {σ θ : ℝ} (hθ : θ ≤ 1)
    (h : ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ exceptionalModuli σ θ A x, E x q ≤ C * x / Real.log x ^ A) :
    PrimeWindowBound σ θ := by
  intro A hA
  obtain ⟨C, hC, hc⟩ := h A hA
  refine ⟨8 + C, by positivity, fun x hx ↦ ?_⟩
  have hs : exceptionalModuli σ θ A x ⊆ primeWindow σ θ x := filter_subset _ _
  rw [← sum_sdiff hs, add_mul, add_div]
  exact add_le_add (ordinaryModuli_saving hθ hx) (hc x hx)
