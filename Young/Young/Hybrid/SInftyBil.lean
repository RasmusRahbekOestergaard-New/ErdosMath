/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftySep
import Young.Hybrid.Prop53Bound

/-!
# The Fourier-separated bilinear bound (blueprint, Prop. 5.5 Step 9)

`norm_family_le` bounds the `χ`-family of bilinear forms `∑_{u,v} [orth] A_u χ(u) \bar{A'_v χ(v)} ŵ`
by Young's quadratic forms at heights `T/2, T, 2T`. Here the summand carries one more factor
`f(u, v)` that is an integral `∫ c(y) φ_y(u) \bar{φ'_y(v)} F(y) dy` with `|c| ≤ 1` and unimodular
`φ_y, φ'_y`. For each `y` the phases go into the coefficients, which keeps their norms, so the
bound only picks up the factor `∫ |F|` (`norm_family_sep_le`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {E : Type*} [MeasurableSpace E]

theorem sum_norm_sq_mul_unimod (N : ℝ) (A : ℕ × ℕ → ℂ) (φ : ℕ × ℕ → ℂ) (hφ : ∀ u, ‖φ u‖ = 1) :
    ∑ u ∈ pairs N, ‖A u * φ u‖ ^ 2 = ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
  refine sum_congr rfl fun u _ ↦ ?_
  rw [norm_mul, hφ, mul_one]

open scoped Classical in
/-- **The Fourier-separated bilinear bound.** If `f(u, v) = ∫ c(y) φ_y(u) \bar{φ'_y(v)} F(y) dμ(y)`
with `|c| ≤ 1`, `|φ_y| = |φ'_y| = 1` and `F ∈ L¹`, and `Δ(R, ℓ, U, N) ≤ D_U` for
`U = T/2, T, 2T`, then the `χ`-family of bilinear forms with the extra factor `f(u, v)` is at most
`(∫|F|) K B (D_{T/2} + D_T + D_{2T}) (‖A‖² + ‖A'‖²) / 2`. -/
theorem norm_family_sep_le (μ : Measure E) (w : YWeight) {T B : ℝ} (hT : 0 < T)
    (hB : ∀ x, w.w x ≤ B) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (R N : ℝ) (κ : ℕ → ℂ) {K : ℝ}
    (hκ : ∀ c, ‖κ c‖ ≤ K) (A A' : ℕ × ℕ → ℂ) (F : E → ℂ) (hF : Integrable F μ)
    (c : E → ℂ) (φ φ' : E → ℕ × ℕ → ℂ) (hc : ∀ y, ‖c y‖ ≤ 1) (hφ : ∀ y u, ‖φ y u‖ = 1)
    (hφ' : ∀ y v, ‖φ' y v‖ = 1)
    (hint : ∀ u v, Integrable (fun y ↦ c y * (φ y u * conj (φ' y v)) * F y) μ)
    (f : ℕ × ℕ → ℕ × ℕ → ℂ)
    (hf : ∀ u v, f u v = ∫ y, c y * (φ y u * conj (φ' y v)) * F y ∂μ)
    {D₁ D₂ D₃ : ℝ} (h₁ : YoungBound allΘ R ℓ (T / 2) N D₁) (h₂ : YoungBound allΘ R ℓ T N D₂)
    (h₃ : YoungBound allΘ R ℓ (2 * T) N D₃) :
    (ℓ.totient : ℝ) * ‖∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHat w T (logRatio u v) *
          f u v else 0‖ ≤
      (∫ y, ‖F y‖ ∂μ) * (K * B * ((D₁ + D₂ + D₃) *
        (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2) / 2)) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hκ 0)
  have hB0 : 0 ≤ B := (w.nonneg 0).trans (hB 0)
  have hφℓ : (0 : ℝ) < ℓ.totient := Nat.cast_pos.2 (Nat.totient_pos.2 (by omega))
  -- the family with the phases put into the coefficients, at the point `y`
  set S : E → ℂ := fun y ↦ ∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
    if orthCond ℓ u v then twist (fun p ↦ A p * φ y p) x u *
      conj (twist (fun p ↦ A' p * φ' y p) x v) * wHat w T (logRatio u v) else 0 with hS
  set G : E → (Σ j : ℕ, DirichletCharacter ℂ j) → ℕ × ℕ → ℕ × ℕ → ℂ := fun y x u v ↦
    if orthCond ℓ u v then κ x.1 * (twist A x u * conj (twist A' x v) *
      wHat w T (logRatio u v)) * (c y * (φ y u * conj (φ' y v)) * F y) else 0 with hG
  have hGint : ∀ x u v, Integrable (fun y ↦ G y x u v) μ := fun x u v ↦ by
    simp only [hG]
    split_ifs
    · exact (hint u v).const_mul _
    · exact integrable_zero _ _ _
  have hpt : ∀ y, c y * F y * S y =
      ∑ x ∈ primFam R ℓ, ∑ u ∈ pairs N, ∑ v ∈ pairs N, G y x u v := fun y ↦ by
    simp only [hS, hG, mul_sum]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · simp only [twist, map_mul]; ring
    · simp
  have key : ∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
      (if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHat w T (logRatio u v) *
        f u v else 0) = ∫ y, c y * F y * S y ∂μ := by
    simp_rw [hpt]
    rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun u _ ↦
      integrable_finsetSum _ fun v _ ↦ hGint x u v]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦ hGint x u v, mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [integral_finsetSum _ fun v _ ↦ hGint x u v, mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [hG]
    split_ifs
    · rw [integral_const_mul, hf]; ring
    · simp
  -- the bound on `S y`
  set Bd : ℝ := K * B * ((D₁ + D₂ + D₃) *
    (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2) / 2) with hBd
  have hSle : ∀ y, (ℓ.totient : ℝ) * ‖S y‖ ≤ Bd := fun y ↦ by
    refine (norm_family_le w hT hB hℓ R N κ hκ _ _).trans ?_
    have e₁ := sum_norm_sq_mul_unimod N A (φ y) (hφ y)
    have e₂ := sum_norm_sq_mul_unimod N A' (φ' y) (hφ' y)
    have b₁ := h₁ (fun p ↦ A p * φ y p); have b₁' := h₁ (fun p ↦ A' p * φ' y p)
    have b₂ := h₂ (fun p ↦ A p * φ y p); have b₂' := h₂ (fun p ↦ A' p * φ' y p)
    have b₃ := h₃ (fun p ↦ A p * φ y p); have b₃' := h₃ (fun p ↦ A' p * φ' y p)
    rw [e₁] at b₁ b₂ b₃; rw [e₂] at b₁' b₂' b₃'
    rw [hBd]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK hB0)
    nlinarith
  rw [key]
  have hle : ∀ y, ‖c y * F y * S y‖ ≤ ‖F y‖ * (Bd / ℓ.totient) := fun y ↦ by
    rw [norm_mul, norm_mul]
    have h1 := hc y
    have h2 : ‖S y‖ ≤ Bd / ℓ.totient := by
      rw [le_div_iff₀ hφℓ]; linarith [hSle y]
    calc ‖c y‖ * ‖F y‖ * ‖S y‖ ≤ 1 * ‖F y‖ * (Bd / ℓ.totient) := by
          gcongr
      _ = _ := by ring
  have hnorm := norm_integral_le_of_norm_le (hF.norm.mul_const (Bd / ℓ.totient))
    (Filter.Eventually.of_forall hle)
  rw [integral_mul_const] at hnorm
  calc (ℓ.totient : ℝ) * ‖∫ y, c y * F y * S y ∂μ‖
      ≤ ℓ.totient * ((∫ y, ‖F y‖ ∂μ) * (Bd / ℓ.totient)) :=
        mul_le_mul_of_nonneg_left hnorm hφℓ.le
    _ = (∫ y, ‖F y‖ ∂μ) * Bd := by field_simp

end Young.Hybrid
