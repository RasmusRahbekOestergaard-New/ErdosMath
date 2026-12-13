import Mathlib
import Definitions.Def_EH_Decoupling

open Finset
open ElliottHalberstam
theorem solution {T : Type*} (S : Finset ℕ) (T' : Finset T) (w : ℕ → ℝ) (c : T → ℝ)
    {β : ℕ → Type*} (s : ∀ q, Finset (β q)) (g : T → ∀ q, β q → ℝ) :
    ∑ q ∈ S, w q * ∑ χ ∈ s q, ∑ t ∈ T', c t * g t q χ =
      ∑ t ∈ T', c t * ∑ q ∈ S, w q * ∑ χ ∈ s q, g t q χ := by
  calc ∑ q ∈ S, w q * ∑ χ ∈ s q, ∑ t ∈ T', c t * g t q χ
      = ∑ q ∈ S, ∑ t ∈ T', c t * (w q * ∑ χ ∈ s q, g t q χ) := by
        refine sum_congr rfl fun q _ ↦ ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun t _ ↦ ?_
        rw [← mul_sum]; ring
    _ = ∑ t ∈ T', ∑ q ∈ S, c t * (w q * ∑ χ ∈ s q, g t q χ) := sum_comm
    _ = _ := sum_congr rfl fun t _ ↦ by rw [mul_sum]
