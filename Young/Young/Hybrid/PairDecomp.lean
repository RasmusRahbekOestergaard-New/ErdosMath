/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.CharPairs
import Young.Hybrid.QSplit
import Young.Hybrid.CharDecomp

/-!
# Lemma 4.11: re-indexing pairs of characters of varying moduli (Theorem 1.5, stage C)

For moduli `q₁, q₂` with outer tuple `o = (q₁⁺, q₁⁻, q₂⁺, q₂⁻, R)` (Definition 4.10, `QSplit`)
we have `qᵢ = aᵢ Xᵢ` with `X₁ = (q₁⁺q₁⁻) R`. A character mod `q₁` splits (CRT) as
`χ₁' ζ₁ ν₁` with `χ₁'` mod `a₁`, `ζ₁` mod `q₁⁺q₁⁻` and `ν₁` mod `R`. The pair `(ν₁, ν₂)` of
characters mod `R` is then decomposed by the conductor `r'` of `ν₁⁻¹ν₂` (`pairAvgD`), and so is the
pair `(θ₁, θ₂)` of characters mod `k`.

`sum_pairs_lemma411` is the resulting identity for an arbitrary kernel `F`.
-/

open Finset DirichletCharacter

namespace Young.Hybrid

/-- `pairAvg` with the divisibility (and non-vanishing) packaged as `r' ∈ R.divisors`. -/
noncomputable def pairAvgD (R : ℕ) (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ)
    (r' : ℕ) (hr : r' ∈ R.divisors) : ℂ :=
  haveI : NeZero R := ⟨(Nat.mem_divisors.1 hr).2⟩
  pairAvg H r' (Nat.dvd_of_mem_divisors hr)

theorem sum_pairs_decompD {R : ℕ} (hR : R ≠ 0)
    (H : DirichletCharacter ℂ R → DirichletCharacter ℂ R → ℂ) :
    ∑ χ₁, ∑ χ₂, H χ₁ χ₂ = ∑ r' ∈ R.divisors.attach, pairAvgD R H r' r'.2 := by
  haveI : NeZero R := ⟨hR⟩
  exact sum_pairs_decomp H

theorem coprime_outer_R (q₁ q₂ : ℕ) : Nat.Coprime (qP q₁ q₂ * qM q₁ q₂) (qR q₁ q₂) := by
  rw [coprime_iff_factorization (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _)]
  intro p
  rw [Nat.factorization_mul (qP_ne_zero _ _) (qM_ne_zero _ _), Finsupp.add_apply, fac_qP, fac_qM,
    fac_qR]
  split_ifs <;> omega

theorem coprime_outer_R' (q₁ q₂ : ℕ) : Nat.Coprime (qP q₂ q₁ * qM q₂ q₁) (qR q₁ q₂) := by
  rw [coprime_iff_factorization (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _)]
  intro p
  rw [Nat.factorization_mul (qP_ne_zero _ _) (qM_ne_zero _ _), Finsupp.add_apply, fac_qP, fac_qM,
    fac_qR]
  split_ifs <;> omega

/-- CRT splitting of the characters mod `a X`, `X = (P M) R`. -/
theorem sum_char_split3 {a P R : ℕ} (ha : a ≠ 0) (hP : P ≠ 0) (hR : R ≠ 0)
    (h1 : Nat.Coprime a (P * R)) (h2 : Nat.Coprime P R) {β : Type*} [AddCommMonoid β]
    (G : DirichletCharacter ℂ (a * (P * R)) → β) :
    ∑ χ, G χ = ∑ χ' : DirichletCharacter ℂ a, ∑ ζ : DirichletCharacter ℂ P,
      ∑ ν : DirichletCharacter ℂ R, G (prodChar χ' (prodChar ζ ν)) := by
  haveI : NeZero a := ⟨ha⟩
  haveI : NeZero P := ⟨hP⟩
  haveI : NeZero R := ⟨hR⟩
  haveI : NeZero (P * R) := ⟨mul_ne_zero hP hR⟩
  rw [sum_prodChar h1]
  refine sum_congr rfl fun χ' _ ↦ ?_
  rw [sum_prodChar h2]

/-- One outer tuple of Lemma 4.11, with the levels written out. -/
theorem pair_step (k : ℕ) (hk : k ≠ 0) {P₁ P₂ R a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0) (hR : R ≠ 0)
    (h₁ : Nat.Coprime a (P₁ * R)) (h₂ : Nat.Coprime b (P₂ * R)) (h₁' : Nat.Coprime P₁ R)
    (h₂' : Nat.Coprime P₂ R)
    (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
      (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ) :
    ∑ χ₁ : DirichletCharacter ℂ (a * (P₁ * R)), ∑ χ₂ : DirichletCharacter ℂ (b * (P₂ * R)),
        ∑ θ₁ : DirichletCharacter ℂ k, ∑ θ₂ : DirichletCharacter ℂ k,
          F (a * (P₁ * R)) χ₁ θ₁ (b * (P₂ * R)) χ₂ θ₂ =
      ∑ χ₁' : DirichletCharacter ℂ a, ∑ ζ₁ : DirichletCharacter ℂ P₁,
        ∑ χ₂' : DirichletCharacter ℂ b, ∑ ζ₂ : DirichletCharacter ℂ P₂,
          ∑ r' ∈ R.divisors.attach, pairAvgD R (fun ν₁ ν₂ ↦
            ∑ k' ∈ k.divisors.attach, pairAvgD k (fun θ₁ θ₂ ↦
              F (a * (P₁ * R)) (prodChar χ₁' (prodChar ζ₁ ν₁)) θ₁
                (b * (P₂ * R)) (prodChar χ₂' (prodChar ζ₂ ν₂)) θ₂) k' k'.2) r' r'.2 := by
  rw [sum_char_split3 ha hP₁ hR h₁ h₁']
  refine sum_congr rfl fun χ₁' _ ↦ sum_congr rfl fun ζ₁ _ ↦ ?_
  simp_rw [sum_char_split3 hb hP₂ hR h₂ h₂']
  -- `Σ_{ν₁} Σ_{χ₂'} Σ_{ζ₂} Σ_{ν₂} ↦ Σ_{χ₂'} Σ_{ζ₂} Σ_{ν₁} Σ_{ν₂}`
  rw [sum_comm]
  refine sum_congr rfl fun χ₂' _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun ζ₂ _ ↦ ?_
  rw [sum_pairs_decompD hR]
  refine sum_congr rfl fun r' _ ↦ ?_
  congr 1
  funext ν₁ ν₂
  rw [sum_pairs_decompD hk]

open scoped Classical in
/-- **Lemma 4.11** (re-indexing form), for an arbitrary kernel `F`. -/
theorem sum_pairs_lemma411 (k : ℕ) (hk : k ≠ 0) (𝒬 : Finset ℕ) (h0 : 0 ∉ 𝒬)
    (F : (q₁ : ℕ) → DirichletCharacter ℂ q₁ → DirichletCharacter ℂ k →
      (q₂ : ℕ) → DirichletCharacter ℂ q₂ → DirichletCharacter ℂ k → ℂ) :
    ∑ q₁ ∈ 𝒬, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ θ₁ : DirichletCharacter ℂ k,
      ∑ q₂ ∈ 𝒬, ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k,
        F q₁ χ₁ θ₁ q₂ χ₂ θ₂ =
    ∑ o ∈ (𝒬 ×ˢ 𝒬).image (fun x ↦ outer x.1 x.2),
      ∑ x ∈ (Icc 1 (𝒬.sup id) ×ˢ Icc 1 (𝒬.sup id)).filter (validInner 𝒬 𝒬 o),
        ∑ χ₁' : DirichletCharacter ℂ x.1, ∑ ζ₁ : DirichletCharacter ℂ (o.1 * o.2.1),
          ∑ χ₂' : DirichletCharacter ℂ x.2, ∑ ζ₂ : DirichletCharacter ℂ (o.2.2.1 * o.2.2.2.1),
            ∑ r' ∈ o.2.2.2.2.divisors.attach, pairAvgD o.2.2.2.2 (fun ν₁ ν₂ ↦
              ∑ k' ∈ k.divisors.attach, pairAvgD k (fun θ₁ θ₂ ↦
                F (x.1 * oX₁ o) (prodChar χ₁' (prodChar ζ₁ ν₁)) θ₁
                  (x.2 * oX₂ o) (prodChar χ₂' (prodChar ζ₂ ν₂)) θ₂) k' k'.2) r' r'.2 := by
  -- bring the moduli outside
  have e1 : ∀ q₁ ∈ 𝒬, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ θ₁ : DirichletCharacter ℂ k,
      ∑ q₂ ∈ 𝒬, ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k,
        F q₁ χ₁ θ₁ q₂ χ₂ θ₂ =
      ∑ q₂ ∈ 𝒬, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ χ₂ : DirichletCharacter ℂ q₂,
        ∑ θ₁ : DirichletCharacter ℂ k, ∑ θ₂ : DirichletCharacter ℂ k, F q₁ χ₁ θ₁ q₂ χ₂ θ₂ := by
    intro q₁ _
    calc _ = ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ q₂ ∈ 𝒬, ∑ θ₁ : DirichletCharacter ℂ k,
          ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k, F q₁ χ₁ θ₁ q₂ χ₂ θ₂ :=
          sum_congr rfl fun χ₁ _ ↦ sum_comm
      _ = ∑ q₂ ∈ 𝒬, ∑ χ₁ : DirichletCharacter ℂ q₁, ∑ θ₁ : DirichletCharacter ℂ k,
          ∑ χ₂ : DirichletCharacter ℂ q₂, ∑ θ₂ : DirichletCharacter ℂ k, F q₁ χ₁ θ₁ q₂ χ₂ θ₂ :=
          sum_comm
      _ = _ := sum_congr rfl fun q₂ _ ↦ sum_congr rfl fun χ₁ _ ↦ sum_comm
  rw [sum_congr rfl e1, sum_pairs_split 𝒬 𝒬 h0 h0]
  refine sum_congr rfl fun o ho ↦ ?_
  obtain ⟨⟨q₁, q₂⟩, -, rfl⟩ := mem_image.1 ho
  refine sum_congr rfl fun x hx ↦ ?_
  rw [mem_filter, mem_product, mem_Icc, mem_Icc] at hx
  obtain ⟨⟨⟨hx₁, -⟩, ⟨hx₂, -⟩⟩, -, -, hc₁, hc₂, -⟩ := hx
  have hX₁ : Nat.Coprime x.1 (qP q₁ q₂ * qM q₁ q₂ * qR q₁ q₂) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hc₁
  have hX₂ : Nat.Coprime x.2 (qP q₂ q₁ * qM q₂ q₁ * qR q₁ q₂) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hc₂
  exact pair_step k hk (by omega) (by omega) (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _))
    (mul_ne_zero (qP_ne_zero _ _) (qM_ne_zero _ _)) (qR_ne_zero _ _) hX₁
    hX₂ (coprime_outer_R q₁ q₂) (coprime_outer_R' q₁ q₂) F

end Young.Hybrid
