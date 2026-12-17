/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyFam

/-!
# The family bound with the separated kernel (blueprint, Prop. 5.5 Step 8)

`norm_family_fsep_le` applied to the separated kernel `fSep ω₀ ω₀ (V/M) s` at `ptSep(M, V, m₁, m₂)`,
`m₁ = u₁v₂`, `m₂ = v₁u₂`: by Fourier inversion (`separation`) and the phase split
(`fourierChar_inner_ptSep`), the kernel has the required form with `τ = (2π/L) Im z`,
`L = min(V/M, 1)`. The result (`exists_family_kernel_bound`) is
`φ(ℓ)|Σ_χ κ_c Σ_{u,v} [orth] A_uχ \bar{A'_vχ} ŵ_T(L(u,v)) f_s(u,v)| ≤
K C (1+|s|)^4 B T L · Δ(R, ℓ, 2s', N) (‖A‖² + ‖A'‖²)` for `s' ≥ max(4T, 2π/L)`, with `C` absolute.
-/

open Finset MeasureTheory Filter Complex
open scoped ComplexConjugate FourierTransform

namespace Young.Hybrid

theorem tsupport_omega0_sub : tsupport omega0 ⊆ Set.Icc (1 / 2) 8 :=
  tsupport_omega0.trans (Set.Icc_subset_Icc le_rfl (by norm_num))

/-- The phase split in the `eitPair` form: `e(⟨z, ptSep⟩) = c(z) · ((u₁/u₂)^{iτ} e(σ log u₂)) ·
\bar{((v₁/v₂)^{iτ} e(−σ log v₁))}` with `τ = (2π/L) Im z`, `σ = Re z`. -/
theorem fourierChar_inner_eit {M V : ℝ} (hM : 0 < M) (z : ℂ) {u v : ℕ × ℕ}
    (hu1 : 0 < u.1) (hu2 : 0 < u.2) (hv1 : 0 < v.1) (hv2 : 0 < v.2) :
    ((𝐞 (inner ℝ z (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))) : Circle) : ℂ) =
      phase (-(z.re * Real.log M) - z.im / min (V / M) 1 * Real.log (1 + V / M / 16)) *
        ((eitPair (2 * Real.pi / min (V / M) 1 * z.im) u * phase (z.re * Real.log u.2)) *
          conj (eitPair (2 * Real.pi / min (V / M) 1 * z.im) v *
            phase (-(z.re * Real.log v.1)))) := by
  rw [fourierChar_inner_ptSep hM z hu1 hu2 hv1 hv2]
  congr 2
  · unfold eitPair phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  · congr 1
    unfold eitPair phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring

theorem norm_fourier_le_sep {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {s : ℂ} {Fh : ℂ → ℂ}
    (h : ∀ z, (1 + ‖z‖) ^ 4 * ‖Fh z‖ ≤ C₀ * (1 + ‖s‖) ^ 4) (z : ℂ) :
    ‖Fh z‖ ≤ C₀ * (1 + ‖s‖) ^ 4 * ((1 + |z.re|) ^ 2)⁻¹ * ((1 + |z.im|) ^ 2)⁻¹ := by
  have h1 : (1 + |z.re|) ^ 2 * (1 + |z.im|) ^ 2 ≤ (1 + ‖z‖) ^ 4 := by
    have a := Complex.abs_re_le_norm z
    have b := Complex.abs_im_le_norm z
    have e : (1 + ‖z‖) ^ 4 = (1 + ‖z‖) ^ 2 * (1 + ‖z‖) ^ 2 := by ring
    rw [e]
    gcongr
  have hp : 0 < (1 + |z.re|) ^ 2 * (1 + |z.im|) ^ 2 := by positivity
  have h2 : (1 + |z.re|) ^ 2 * (1 + |z.im|) ^ 2 * ‖Fh z‖ ≤ C₀ * (1 + ‖s‖) ^ 4 :=
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (h z)
  rw [mul_assoc, ← mul_inv, le_mul_inv_iff₀ hp]
  linarith

open scoped Classical in
/-- **The family bound with the separated kernel.** There is an absolute `C` such that, for
`0 ≤ Re s ≤ 2`, `M, V > 0`, `L = min(V/M, 1)` and `Δ(R, ℓ, 2s', N) ≤ D` with
`s' ≥ max(4T, 2π/L)`, the `χ`-family of bilinear forms with the weight
`ŵ_T(L(u,v)) fSep(ptSep(M, V, u₁v₂, v₁u₂))` is at most
`K C (1+|s|)^4 B T L D (‖A‖² + ‖A'‖²)`. -/
theorem exists_family_kernel_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T B : ℝ), 0 < T →
    (∀ x, w.w x ≤ B) → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ (R N : ℝ) (κ : ℕ → ℂ) (K : ℝ), (∀ c, ‖κ c‖ ≤ K) →
    ∀ (A A' : ℕ × ℕ → ℂ) (s : ℂ), 0 ≤ s.re → s.re ≤ 2 → ∀ M V : ℝ, 0 < M → 0 < V →
    ∀ sb D : ℝ, 4 * T ≤ sb → 2 * Real.pi / min (V / M) 1 ≤ sb →
    YoungBound allΘ R ℓ (2 * sb) N D →
    (ℓ.totient : ℝ) * ‖∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHat w T (logRatio u v) *
          fSep omega0 omega0 (V / M) s (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ)) else 0‖ ≤
      K * (C * (1 + ‖s‖) ^ 4 * B * (T * min (V / M) 1) *
        (D * (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2))) := by
  obtain ⟨C₀, hC₀, hsep⟩ := separation contDiff_omega0 tsupport_omega0_sub contDiff_omega0
    tsupport_omega0
  set Iσ : ℝ := ∫ σ : ℝ, ((1 + |σ|) ^ 2)⁻¹ with hIσ
  have hI0 : 0 ≤ Iσ := integral_nonneg fun σ ↦ by positivity
  refine ⟨16 * C₀ * Iσ / Real.pi, by positivity, ?_⟩
  intro w T B hT hB ℓ hℓ R N κ K hκ A A' s hs0 hs2 M V hM hV sb D hs4 hsc hY
  have hL : 0 < min (V / M) 1 := lt_min (div_pos hV hM) one_pos
  set L := min (V / M) 1 with hLdef
  set c : ℝ := 2 * Real.pi / L with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨hFi, hinv, hFb⟩ := hsep (V / M) (div_pos hV hM) s hs0 hs2
  set Fh := 𝓕 (fSep omega0 omega0 (V / M) s) with hFh
  have hfi : Integrable (fSep omega0 omega0 (V / M) s) :=
    (contDiff_fSep contDiff_omega0 contDiff_omega0 tsupport_omega0 (V / M) s).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_boxSep fun z hz ↦
        fSep_eq_zero tsupport_omega0_sub tsupport_omega0 (div_pos hV hM) s hz)
  have hFc : Continuous Fh := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner hfi
  set cw : ℂ → ℂ := fun z ↦
    phase (-(z.re * Real.log M) - z.im / L * Real.log (1 + V / M / 16)) with hcw
  set ψ : ℝ → ℕ × ℕ → ℂ := fun σ u ↦ phase (σ * Real.log u.2) with hψ
  set ψ' : ℝ → ℕ × ℕ → ℂ := fun σ v ↦ phase (-(σ * Real.log v.1)) with hψ'
  have hcont : ∀ u v : ℕ × ℕ, Continuous fun z : ℂ ↦ cw z * ((eitPair (c * z.im) u * ψ z.re u) *
      conj (eitPair (c * z.im) v * ψ' z.re v)) := fun u v ↦ by
    simp only [hcw, hψ, hψ', phase, eitPair]
    fun_prop
  have hnorm1 : ∀ u v (z : ℂ), ‖cw z * ((eitPair (c * z.im) u * ψ z.re u) *
      conj (eitPair (c * z.im) v * ψ' z.re v))‖ = 1 := fun u v z ↦ by
    simp only [hcw, hψ, hψ', norm_mul, Complex.norm_conj, norm_phase, norm_eitPair, mul_one]
  have hint : ∀ u v, Integrable fun z : ℂ ↦ cw z * ((eitPair (c * z.im) u * ψ z.re u) *
      conj (eitPair (c * z.im) v * ψ' z.re v)) * Fh z := fun u v ↦
    hFi.bdd_mul (c := 1) (hcont u v).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ (hnorm1 u v z).le)
  have hf : ∀ u ∈ pairs N, ∀ v ∈ pairs N,
      fSep omega0 omega0 (V / M) s (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ)) =
        ∫ z : ℂ, cw z * ((eitPair (c * z.im) u * ψ z.re u) *
          conj (eitPair (c * z.im) v * ψ' z.re v)) * Fh z := by
    intro u hu v hv
    obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
    obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
    rw [hinv]
    congr 1; ext z
    rw [Circle.smul_def, smul_eq_mul, fourierChar_inner_eit hM z (by omega) (by omega) (by omega)
      (by omega)]
  have h := norm_family_fsep_le w hT hB hℓ R N κ hκ A A' Fh hFc.measurable
    (norm_fourier_le_sep hC₀ hFb) cw (fun z ↦ by simp only [hcw, norm_phase]; exact le_rfl)
    ψ ψ' (fun σ u ↦ norm_phase _) (fun σ v ↦ norm_phase _) hc0 hint _ hf hs4 hsc hY
  rw [← hIσ] at h
  refine h.trans (le_of_eq ?_)
  rw [hc]
  field_simp
  ring

end Young.Hybrid
