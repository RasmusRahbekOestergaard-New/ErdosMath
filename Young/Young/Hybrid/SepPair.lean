/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.PairSplit
import Young.Hybrid.PairChars
import Young.Hybrid.SepTools

/-!
# Separating the pair coefficients (Theorem 1.5, stage E2)

When the pair character factors as `ξ(n) = \bar Φ₁(n) Φ₂(n)`, every coefficient of the pair kernel
separates: `ξ(m) \bar ξ(n) (m/n)^{i(t₂ - t₁)} = \bar λ_{Φ₁}(t₁)(m, n) · λ_{Φ₂}(t₂)(m, n)`
(`pcoef_eq_lamF`). This applies to the coefficients `pairCoef`, the Möbius coefficients `mobCoef`
(`mobCoef_eq_lamF`) and the expansion of the reciprocal Euler factors `H₀` (`hasSum_H0`).
-/

open Complex Finset
open scoped ComplexConjugate

namespace Young.Hybrid

/-- `λ_Φ(t)(m, n) = Φ(m) \bar Φ(n) (m/n)^{it}`. -/
noncomputable def lamF (Φ : ℕ → ℂ) (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  Φ p.1 * conj (Φ p.2) * Complex.exp ((t * (Real.log p.1 - Real.log p.2) : ℝ) * Complex.I)

theorem lam_eq_lamF {q k : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (t : ℝ)
    (p : ℕ × ℕ) : lam χ θ t p = lamF (fun n ↦ χ n * θ n) t p := by
  unfold lam lamF; rfl

theorem norm_lamF_le {Φ : ℕ → ℂ} (hΦ : ∀ n, ‖Φ n‖ ≤ 1) (t : ℝ) (p : ℕ × ℕ) :
    ‖lamF Φ t p‖ ≤ 1 := by
  unfold lamF
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_one₀ (hΦ _) (norm_nonneg _) (hΦ _)

theorem continuous_lamF (Φ : ℕ → ℂ) (p : ℕ × ℕ) : Continuous fun t ↦ lamF Φ t p := by
  unfold lamF; fun_prop

theorem lamF_mul {Φ : ℕ → ℂ} (hΦ : ∀ m n, Φ (m * n) = Φ m * Φ n) (t : ℝ) {m n m' n' : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hm' : m' ≠ 0) (hn' : n' ≠ 0) :
    lamF Φ t (m * m', n * n') = lamF Φ t (m, n) * lamF Φ t (m', n') := by
  unfold lamF
  simp only [hΦ, map_mul, Nat.cast_mul]
  rw [Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hm'),
    Real.log_mul (by exact_mod_cast hn) (by exact_mod_cast hn')]
  have e : ∀ a b : ℝ, Complex.exp ((a + b : ℝ) * I) = Complex.exp (a * I) * Complex.exp (b * I) :=
    fun a b ↦ by rw [← Complex.exp_add]; push_cast; ring_nf
  rw [show t * (Real.log m + Real.log m' - (Real.log n + Real.log n')) =
    t * (Real.log m - Real.log n) + t * (Real.log m' - Real.log n') by ring, e]
  ring

/-- The pair coefficient `ξ(m) (m)^{iu} \bar ξ(n) n^{-iu}` on raw pairs. -/
noncomputable def pcoef {M : ℕ} (χ : DirichletCharacter ℂ M) (u : ℝ) (p : ℕ × ℕ) : ℂ :=
  χ p.1 * (p.1 : ℂ) ^ ((u : ℂ) * I) * (χ⁻¹ p.2 * (p.2 : ℂ) ^ (-((u : ℂ) * I)))

theorem pairCoef_eq_pcoef {M : ℕ} (χ : DirichletCharacter ℂ M) (u : ℝ) (i : ℕ × ℕ) :
    pairCoef χ u i = pcoef χ u (i.1 + 1, i.2 + 1) := rfl

theorem natCast_cpow_uI {m : ℕ} (hm : m ≠ 0) (x : ℝ) :
    (m : ℂ) ^ ((x : ℂ) * I) = Complex.exp ((x * Real.log m : ℝ) * I) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hm), ← natCast_log]; push_cast; ring_nf

/-- **The pair coefficient separates.** -/
theorem pcoef_eq_lamF {M : ℕ} {ξ : DirichletCharacter ℂ M} {Φ₁ Φ₂ : ℕ → ℂ}
    (hξ : ∀ n : ℕ, ξ n = conj (Φ₁ n) * Φ₂ n) (t₁ t₂ : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    pcoef ξ (t₂ - t₁) (m, n) = conj (lamF Φ₁ t₁ (m, n)) * lamF Φ₂ t₂ (m, n) := by
  unfold pcoef lamF
  simp only
  rw [inv_apply_eq_conj, hξ, hξ, natCast_cpow_uI hm, ← neg_mul, ← ofReal_neg, natCast_cpow_uI hn]
  simp only [map_mul, Complex.conj_conj]
  rw [← Complex.exp_conj]
  have e1 : conj (((t₁ * (Real.log m - Real.log n) : ℝ) : ℂ) * I) =
      ((-(t₁ * (Real.log m - Real.log n)) : ℝ) : ℂ) * I := by
    rw [map_mul, conj_ofReal, conj_I]; push_cast; ring
  rw [e1]
  have e2 : Complex.exp (((t₂ - t₁) * Real.log m : ℝ) * I) *
      Complex.exp (((-(t₂ - t₁)) * Real.log n : ℝ) * I) =
      Complex.exp (((-(t₁ * (Real.log m - Real.log n))) : ℝ) * I) *
        Complex.exp (((t₂ * (Real.log m - Real.log n)) : ℝ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (conj (Φ₁ m) * Φ₂ m * (Φ₁ n * conj (Φ₂ n))) * e2

theorem norm_pcoef_le {M : ℕ} (χ : DirichletCharacter ℂ M) (u : ℝ) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) : ‖pcoef χ u (m, n)‖ ≤ 1 := by
  unfold pcoef
  simp only
  rw [norm_mul, norm_mul, norm_mul, natCast_cpow_uI hm, ← neg_mul, ← ofReal_neg,
    natCast_cpow_uI hn, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
    mul_one]
  exact mul_le_one₀ (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
    (DirichletCharacter.norm_le_one _ _)

/-! ### The Möbius coefficients -/

theorem prod_char_eq {M : ℕ} (ξ : DirichletCharacter ℂ M) (t : Finset ℕ) :
    ∏ p ∈ t, ξ p = ξ (primeProd t) := by
  unfold primeProd; rw [Nat.cast_prod, map_prod]

theorem prod_neg_char {M : ℕ} (ξ : DirichletCharacter ℂ M) (t : Finset ℕ) :
    ∏ p ∈ t, -ξ p = (-1) ^ t.card * ξ (primeProd t) := by
  rw [← prod_char_eq, ← prod_const, ← prod_mul_distrib]; simp

theorem primeProd_ne_zero {M : ℕ} {t : Finset ℕ} (ht : t ⊆ M.primeFactors) : primeProd t ≠ 0 :=
  (primeProd_pos ht).ne'

/-- **The Möbius coefficient separates**: `mobCoef = (-1)^{|t₁| + |t₂|} \bar λ₁(g₁, g₂) λ₂(g₁, g₂)`. -/
theorem mobCoef_eq_lamF {M : ℕ} {ξ : DirichletCharacter ℂ M} {Φ₁ Φ₂ : ℕ → ℂ}
    (hξ : ∀ n : ℕ, ξ n = conj (Φ₁ n) * Φ₂ n) (t₁ t₂ : ℝ) {L : ℕ} {s₁ s₂ : Finset ℕ}
    (h₁ : s₁ ⊆ L.primeFactors) (h₂ : s₂ ⊆ L.primeFactors) :
    mobCoef ξ (t₂ - t₁) s₁ s₂ = (-1) ^ (s₁.card + s₂.card) *
      (conj (lamF Φ₁ t₁ (primeProd s₁, primeProd s₂)) * lamF Φ₂ t₂ (primeProd s₁, primeProd s₂)) := by
  rw [← pcoef_eq_lamF hξ t₁ t₂ (primeProd_ne_zero h₁) (primeProd_ne_zero h₂)]
  unfold mobCoef pcoef
  rw [prod_neg_char, prod_neg_char, pow_add]
  simp only
  ring

/-! ### The expansion of `H₀` -/

/-- The `d`-term of `H₀(s)`: `ξ(d₁) \bar ξ(d₂) (d₁/d₂)^{iu} (d₁ d₂)^{-(1-s)}`. -/
noncomputable def h0Term {M L : ℕ} (ξ : DirichletCharacter ℂ M) (u : ℝ) (s : ℂ)
    (d : Nat.factoredNumbers L.primeFactors × Nat.factoredNumbers L.primeFactors) : ℂ :=
  pcoef ξ u ((d.1 : ℕ), (d.2 : ℕ)) * ((((d.1 : ℕ) : ℂ)) ^ (-(1 - s)) * (((d.2 : ℕ) : ℂ)) ^ (-(1 - s)))

theorem factored_ne_zero {L : ℕ} (d : Nat.factoredNumbers L.primeFactors) : (d : ℕ) ≠ 0 :=
  (Nat.mem_factoredNumbers.1 d.2).1

theorem norm_h0Term_le {M L : ℕ} (ξ : DirichletCharacter ℂ M) (u : ℝ) (s : ℂ)
    (d : Nat.factoredNumbers L.primeFactors × Nat.factoredNumbers L.primeFactors) :
    ‖h0Term ξ u s d‖ ≤ ((d.1 : ℕ) : ℝ) ^ (-(1 - s.re)) * ((d.2 : ℕ) : ℝ) ^ (-(1 - s.re)) := by
  unfold h0Term
  rw [norm_mul, norm_mul,
    norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (factored_ne_zero d.1)),
    norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (factored_ne_zero d.2))]
  simp only [neg_re, sub_re, one_re]
  have := norm_pcoef_le ξ u (factored_ne_zero d.1) (factored_ne_zero d.2)
  calc ‖pcoef ξ u ((d.1 : ℕ), (d.2 : ℕ))‖ * _ ≤ 1 * _ := by gcongr
    _ = _ := one_mul _

/-- **The expansion of `H₀`** on `Re s < 1`. -/
theorem hasSum_H0 {M : ℕ} (ξ : DirichletCharacter ℂ M) (L : ℕ) (u : ℝ) {s : ℂ}
    (hs : s.re < 1) : HasSum (h0Term (L := L) ξ u s) (H0 L ξ u s) := by
  have hw₁ : 0 < (1 - s - (u : ℂ) * I).re := by simp; linarith
  have hw₂ : 0 < (1 - s + (u : ℂ) * I).re := by simp; linarith
  obtain ⟨n₁, h₁⟩ := eulerFac_inv_hasSum L ξ hw₁
  obtain ⟨n₂, h₂⟩ := eulerFac_inv_hasSum L ξ⁻¹ hw₂
  have hs : Summable fun x : Nat.factoredNumbers L.primeFactors × Nat.factoredNumbers L.primeFactors ↦
      (ξ ((x.1 : ℕ)) * (((x.1 : ℕ) : ℂ)) ^ (-(1 - s - (u : ℂ) * I))) *
        (ξ⁻¹ ((x.2 : ℕ)) * (((x.2 : ℕ) : ℂ)) ^ (-(1 - s + (u : ℂ) * I))) :=
    summable_mul_of_summable_norm (R := ℂ)
      (f := fun m : Nat.factoredNumbers L.primeFactors ↦
        ξ ((m : ℕ)) * (((m : ℕ) : ℂ)) ^ (-(1 - s - (u : ℂ) * I)))
      (g := fun m : Nat.factoredNumbers L.primeFactors ↦
        ξ⁻¹ ((m : ℕ)) * (((m : ℕ) : ℂ)) ^ (-(1 - s + (u : ℂ) * I)))
      n₁ n₂
  have hm := HasSum.mul h₁ h₂ hs
  have e : h0Term (L := L) ξ u s = fun d ↦
      (ξ ((d.1 : ℕ)) * (((d.1 : ℕ) : ℂ)) ^ (-(1 - s - (u : ℂ) * I))) *
        (ξ⁻¹ ((d.2 : ℕ)) * (((d.2 : ℕ) : ℂ)) ^ (-(1 - s + (u : ℂ) * I))) := by
    funext d
    unfold h0Term pcoef
    simp only
    have c1 : ((d.1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast factored_ne_zero d.1
    have c2 : ((d.2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast factored_ne_zero d.2
    rw [show -(1 - s - (u : ℂ) * I) = (u : ℂ) * I + -(1 - s) by ring,
      show -(1 - s + (u : ℂ) * I) = -((u : ℂ) * I) + -(1 - s) by ring,
      cpow_add _ _ c1, cpow_add _ _ c2]
    ring
  rw [e]
  unfold H0
  rw [mul_inv]
  exact hm

theorem summable_norm_h0Term {M : ℕ} (ξ : DirichletCharacter ℂ M) (L : ℕ) (u : ℝ) {s : ℂ}
    (hs : s.re < 1) : Summable fun d ↦ ‖h0Term (L := L) ξ u s d‖ := by
  obtain ⟨S, -⟩ := tsum_factored_rpow L (σ := 1 - s.re) (by linarith)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_h0Term_le ξ u s)
    (S.mul_of_nonneg S (fun _ ↦ by positivity) (fun _ ↦ by positivity))

end Young.Hybrid
