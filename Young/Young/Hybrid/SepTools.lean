/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.PairSplit

/-!
# Tools for separating the dual factor (Theorem 1.5, stage E2)

* `eulerFac_inv_eq_tsum`: `E(w)⁻¹ = Σ_{m ∈ ⟨pf M⟩} χ*(m) m^{-w}` (`Re w > 0`), the `d`-expansion of
  the reciprocal Euler factors, by Mathlib's finite Euler product over `factoredNumbers`.
* `tsum_factored_rpow`: `Σ_{m ∈ ⟨s⟩} m^{-σ} = ∏_{p ∈ s} (1 - p^{-σ})⁻¹`.
-/

open Complex Finset

namespace Young.Hybrid

/-- `n ↦ χ(n) n^{-w}` as a monoid hom on `(ℕ, ·)`. -/
noncomputable def charPowHom {q : ℕ} (χ : DirichletCharacter ℂ q) (w : ℂ) : ℕ →* ℂ where
  toFun n := χ n * (n : ℂ) ^ (-w)
  map_one' := by simp
  map_mul' m n := by
    simp only [Nat.cast_mul, map_mul]
    rw [natCast_mul_natCast_cpow]
    ring

theorem charPowHom_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (w : ℂ) (n : ℕ) :
    charPowHom χ w n = χ n * (n : ℂ) ^ (-w) := rfl

theorem norm_charPowHom_prime_lt {q : ℕ} (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : 0 < w.re)
    {p : ℕ} (hp : p.Prime) : ‖charPowHom χ w p‖ < 1 := by
  rw [charPowHom_apply, norm_mul, norm_natCast_cpow_of_pos hp.pos, neg_re]
  have h1 : (p : ℝ) ^ (-w.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  calc ‖χ p‖ * (p : ℝ) ^ (-w.re) ≤ 1 * (p : ℝ) ^ (-w.re) :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)
    _ < 1 := by linarith

/-- **The `d`-expansion of the reciprocal Euler factor.** -/
theorem eulerFac_inv_hasSum {q : ℕ} (M : ℕ) (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : 0 < w.re) :
    Summable (fun m : Nat.factoredNumbers M.primeFactors ↦ ‖χ m * ((m : ℕ) : ℂ) ^ (-w)‖) ∧
      HasSum (fun m : Nat.factoredNumbers M.primeFactors ↦ χ m * ((m : ℕ) : ℂ) ^ (-w))
        (eulerFac M χ w)⁻¹ := by
  have h := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := charPowHom χ w) (fun hp ↦ norm_charPowHom_prime_lt χ hw hp) M.primeFactors
  have hfilt : M.primeFactors.filter Nat.Prime = M.primeFactors :=
    filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  rw [hfilt] at h
  refine ⟨h.1, ?_⟩
  have e : (eulerFac M χ w)⁻¹ = ∏ p ∈ M.primeFactors, (1 - charPowHom χ w p)⁻¹ := by
    unfold eulerFac; rw [prod_inv_distrib]; rfl
  rw [e]
  exact h.2

/-- **`Σ_{m ∈ ⟨s⟩} m^{-σ} = ∏_{p ∈ s} (1 - p^{-σ})⁻¹`.** -/
theorem tsum_factored_rpow (M : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun m : Nat.factoredNumbers M.primeFactors ↦ ((m : ℕ) : ℝ) ^ (-σ)) ∧
      ∑' m : Nat.factoredNumbers M.primeFactors, ((m : ℕ) : ℝ) ^ (-σ) =
        ∏ p ∈ M.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have h := eulerFac_inv_hasSum M (1 : DirichletCharacter ℂ 1) (w := (σ : ℂ)) (by simpa using hσ)
  have hval : ∀ m : Nat.factoredNumbers M.primeFactors,
      (1 : DirichletCharacter ℂ 1) (m : ℕ) * (((m : ℕ) : ℂ)) ^ (-(σ : ℂ)) =
        ((((m : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro m
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, ofReal_cpow (Nat.cast_nonneg _),
      ofReal_natCast]
    push_cast; ring_nf
  have hs : Summable (fun m : Nat.factoredNumbers M.primeFactors ↦ ((m : ℕ) : ℝ) ^ (-σ)) := by
    refine h.1.congr fun m ↦ ?_
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine ⟨hs, ?_⟩
  have h2 := h.2
  simp only [hval] at h2
  have h3 : HasSum (fun m : Nat.factoredNumbers M.primeFactors ↦ ((m : ℕ) : ℝ) ^ (-σ))
      ((eulerFac M (1 : DirichletCharacter ℂ 1) σ)⁻¹).re := by
    have := (Complex.hasSum_re h2)
    simpa using this
  rw [h3.tsum_eq]
  unfold eulerFac
  rw [← prod_inv_distrib]
  have hf : ∀ p ∈ M.primeFactors, (1 - (1 : DirichletCharacter ℂ 1) p * (p : ℂ) ^ (-(σ : ℂ)))⁻¹ =
      (((1 - (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
    intro p _
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, ofReal_inv, ofReal_sub, ofReal_one,
      ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast]
    push_cast; ring_nf
  rw [prod_congr rfl hf, ← ofReal_prod, ofReal_re]

end Young.Hybrid
