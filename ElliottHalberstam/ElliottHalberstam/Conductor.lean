/-
Grouping the characters mod `q` by their conductor.
-/
import ElliottHalberstam.DivisorBounds
import ElliottHalberstam.CharacterExpansion

/-!
# Grouping characters by conductor

A character `χ` mod `q` is determined by its conductor `d ∣ q` and the primitive character `χ*`
mod `d` inducing it (`sigma_primitive_injective`).  Hence, for any non-negative function `G` of
pairs (modulus, character),

`∑_{χ mod q, χ ≠ 1} G(χ*) ≤ ∑_{d ∣ q, d ≥ 2} ∑*_{χ' mod d} G(χ')` (`sum_ne_one_le_sum_divisors`).
-/

open Finset

namespace ElliottHalberstam

/-- A character together with its level, as a dependent pair. -/
abbrev CharPair := Σ d : ℕ, DirichletCharacter ℂ d

/-- The conductor of `χ` and the primitive character inducing `χ`. -/
noncomputable def primitivePair {q : ℕ} (χ : DirichletCharacter ℂ q) : CharPair :=
  ⟨χ.conductor, χ.primitiveCharacter⟩

theorem changeLevel_congr {d₁ d₂ q : ℕ} (h : d₁ = d₂) (ψ₁ : DirichletCharacter ℂ d₁)
    (ψ₂ : DirichletCharacter ℂ d₂) (hψ : HEq ψ₁ ψ₂) (h₁ : d₁ ∣ q) (h₂ : d₂ ∣ q) :
    DirichletCharacter.changeLevel h₁ ψ₁ = DirichletCharacter.changeLevel h₂ ψ₂ := by
  subst h
  rw [eq_of_heq hψ]

/-- A character mod `q` is determined by its conductor and its primitive character. -/
theorem primitivePair_injective (q : ℕ) :
    Function.Injective (primitivePair : DirichletCharacter ℂ q → CharPair) := by
  intro χ₁ χ₂ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  rw [← χ₁.changeLevel_primitiveCharacter, ← χ₂.changeLevel_primitiveCharacter]
  exact changeLevel_congr h1 _ _ h2 _ _

open scoped Classical in
/-- Grouping the non-principal characters mod `q` by conductor. -/
theorem sum_ne_one_le_sum_divisors {q : ℕ} [NeZero q] (G : CharPair → ℝ) (hG : ∀ s, 0 ≤ G s) :
    ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), G (primitivePair χ) ≤
      ∑ d ∈ q.divisors with 2 ≤ d,
        ∑ χ' : DirichletCharacter ℂ d with χ'.IsPrimitive, G ⟨d, χ'⟩ := by
  rw [← sum_sigma (q.divisors.filter (2 ≤ ·))
    (fun d ↦ (univ : Finset (DirichletCharacter ℂ d)).filter (·.IsPrimitive)) G,
    ← sum_image (f := G) (g := primitivePair) fun χ₁ _ χ₂ _ h ↦ primitivePair_injective q h]
  refine sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun s _ _ ↦ hG s
  obtain ⟨χ, hχ, rfl⟩ := mem_image.1 hs
  have hne : χ ≠ 1 := (mem_erase.1 hχ).1
  have hdvd : χ.conductor ∣ q := χ.conductor_dvd_level
  have h1 : χ.conductor ≠ 1 := fun h ↦ hne (χ.eq_one_iff_conductor_eq_one.2 h)
  have h0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  rw [mem_sigma, mem_filter, mem_filter, Nat.mem_divisors]
  exact ⟨⟨⟨hdvd, NeZero.ne q⟩, by change 2 ≤ χ.conductor; omega⟩, mem_univ _,
    χ.primitiveCharacter_isPrimitive⟩

/-- `∑_{q ≤ Q, d ∣ q} 1/φ(q) ≤ (1/φ(d)) ∑_{k ≤ Q} 1/φ(k)`. -/
theorem sum_inv_totient_multiples_le {d : ℕ} (hd : 0 < d) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q with d ∣ q, ((q.totient : ℝ))⁻¹ ≤
      ((d.totient : ℝ))⁻¹ * ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ := by
  set S := (Icc 1 Q).filter (d ∣ ·) with hS
  have hφd : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 hd
  have hmem : ∀ k ∈ S.image (· / d), k ∈ Icc 1 Q := by
    intro k hk
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hk
    obtain ⟨hq1, hdq⟩ := mem_filter.1 hq
    rw [mem_Icc] at hq1 ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd, (Nat.div_le_self q d).trans hq1.2⟩
  calc ∑ q ∈ S, ((q.totient : ℝ))⁻¹
      = ∑ q ∈ S, (((d * (q / d)).totient : ℝ))⁻¹ :=
        sum_congr rfl fun q hq ↦ by rw [Nat.mul_div_cancel' (mem_filter.1 hq).2]
    _ = ∑ k ∈ S.image (· / d), (((d * k).totient : ℝ))⁻¹ := by
        refine (sum_image (s := S) (g := fun q : ℕ ↦ q / d)
          (f := fun k : ℕ ↦ (((d * k).totient : ℝ))⁻¹) fun q₁ h₁ q₂ h₂ h ↦ ?_).symm
        have e₁ := Nat.mul_div_cancel' (mem_filter.1 (mem_coe.1 h₁)).2
        have e₂ := Nat.mul_div_cancel' (mem_filter.1 (mem_coe.1 h₂)).2
        simp only at h
        rw [← e₁, ← e₂, h]
    _ ≤ ∑ k ∈ S.image (· / d), ((d.totient : ℝ))⁻¹ * ((k.totient : ℝ))⁻¹ := by
        refine sum_le_sum fun k hk ↦ ?_
        have hk1 := (mem_Icc.1 (hmem k hk)).1
        have hφk : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.2 hk1
        rw [← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        exact_mod_cast Nat.totient_super_multiplicative d k
    _ ≤ ∑ k ∈ Icc 1 Q, ((d.totient : ℝ))⁻¹ * ((k.totient : ℝ))⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hmem fun _ _ _ ↦ by positivity
    _ = _ := by rw [mul_sum]

/-- Interchanging the sum over moduli `q ≤ Q` and over their divisors `d ≥ 2`:
`∑_{q ≤ Q} (1/φ(q)) ∑_{d ∣ q, d ≥ 2} P(d) ≤ (∑_{k ≤ Q} 1/φ(k)) ∑_{2 ≤ d ≤ Q} P(d)/φ(d)`. -/
theorem sum_divisors_weight_le (Q : ℕ) (P : ℕ → ℝ) (hP : ∀ d, 0 ≤ P d) :
    ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, P d ≤
      (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) * ∑ d ∈ Icc 2 Q, ((d.totient : ℝ))⁻¹ * P d := by
  have h1 : ∀ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, P d =
      ∑ d ∈ Icc 2 Q, if d ∣ q then ((q.totient : ℝ))⁻¹ * P d else 0 := by
    intro q hq
    have hq' := mem_Icc.1 hq
    rw [mul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hdq, _⟩, h2⟩
      exact ⟨⟨h2, (Nat.le_of_dvd (by omega) hdq).trans hq'.2⟩, hdq⟩
    · rintro ⟨⟨h2, _⟩, hdq⟩
      exact ⟨⟨hdq, by omega⟩, h2⟩
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  have hd2 := (mem_Icc.1 hd).1
  rw [← sum_filter, ← sum_mul]
  calc (∑ q ∈ Icc 1 Q with d ∣ q, ((q.totient : ℝ))⁻¹) * P d
      ≤ (((d.totient : ℝ))⁻¹ * ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) * P d :=
        mul_le_mul_of_nonneg_right (sum_inv_totient_multiples_le (by omega) Q) (hP d)
    _ = _ := by ring

end ElliottHalberstam
