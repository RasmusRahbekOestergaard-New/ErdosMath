/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# Primitivity of a product of characters with separated local conductors (Theorem 1.5, stage C)

`isPrimitive_mul_of_factorization`: let `χ, ψ` be characters mod `L` with conductors `a, b`. If
at every prime `p ∣ L` one of `v_p(a), v_p(b)` equals `v_p(L)` and the other is strictly
smaller, then `χψ` is primitive. This is the local fact behind (4.17): the `q⁺`-components of
`χ₁ \bar χ₂` stay primitive, since `v_p(q₂⁻) < v_p(q₁⁺)`.
-/

open DirichletCharacter

namespace Young.Hybrid

variable {L : ℕ} [NeZero L]

theorem factorization_conductor_le_of_mul {χ ψ : DirichletCharacter ℂ L} (p : ℕ)
    (h : ψ.conductor.factorization p < χ.conductor.factorization p) :
    χ.conductor.factorization p ≤ (χ * ψ).conductor.factorization p := by
  have e : χ = (χ * ψ) * ψ⁻¹ := by rw [mul_inv_cancel_right]
  have hd := conductor_mul_dvd_lcm_conductor (χ * ψ) ψ⁻¹
  rw [← e, conductor_inv] at hd
  have hc0 := (χ * ψ).conductor_ne_zero
  have hb0 := ψ.conductor_ne_zero
  have hl := (Nat.factorization_le_iff_dvd χ.conductor_ne_zero
    (Nat.lcm_ne_zero hc0 hb0)).2 hd p
  rw [Nat.factorization_lcm hc0 hb0, Finsupp.sup_apply] at hl
  rcases le_total ((χ * ψ).conductor.factorization p) (ψ.conductor.factorization p) with h' | h'
  · rw [sup_eq_right.2 h'] at hl; omega
  · rwa [sup_eq_left.2 h'] at hl

/-- **A product of characters with separated local conductors is primitive.** -/
theorem isPrimitive_mul_of_factorization {χ ψ : DirichletCharacter ℂ L}
    (h : ∀ p, p.Prime → p ∣ L →
      (χ.conductor.factorization p = L.factorization p ∧
          ψ.conductor.factorization p < L.factorization p) ∨
        (ψ.conductor.factorization p = L.factorization p ∧
          χ.conductor.factorization p < L.factorization p)) :
    (χ * ψ).IsPrimitive := by
  rw [isPrimitive_def]
  have hL : L ≠ 0 := NeZero.ne L
  refine Nat.dvd_antisymm (conductor_dvd_level _) ?_
  rw [← Nat.factorization_le_iff_dvd hL (χ * ψ).conductor_ne_zero]
  intro p
  by_cases hp : p.Prime
  · by_cases hpL : p ∣ L
    · rcases h p hp hpL with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1]; exact factorization_conductor_le_of_mul p (by omega)
      · rw [← h1, mul_comm]; exact factorization_conductor_le_of_mul p (by omega)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpL]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

end Young.Hybrid
