import Mathlib
import Definitions.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution (j' j : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ j') * χ j =
      if IsUnit j' ∧ j' = j then (q.totient : ℂ) else 0 := by
  by_cases hu : IsUnit j'
  · have hc : ∀ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ j') = χ j'⁻¹ := fun χ ↦ by
      have h1 : χ j'⁻¹ * χ j' = 1 := by
        rw [← map_mul, ZMod.inv_mul_of_unit j' hu, map_one]
      have hn : ‖χ j'‖ = 1 := by
        obtain ⟨u, rfl⟩ := hu; exact χ.unit_norm_eq_one u
      rw [← Complex.inv_eq_conj hn]
      exact (eq_inv_of_mul_eq_one_left h1).symm
    simp_rw [hc]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu j]
    simp [hu]
  · simp [hu, MulChar.map_nonunit _ hu]
