/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.ElemSide

/-!
# The pair kernel and its Mellin form (Theorem 1.5, stage E)

For a Dirichlet character `χ` mod `M`, `u ∈ ℝ` and `N > 0`, the *pair kernel* is
`K_χ(u) = Σ_{m,n ≥ 1} w(mn/N) χ(m) \bar χ(n) (m/n)^{iu}`.
After opening the square in `S_∞`, each pair of family members contributes `K_ξ(t₂ - t₁)` with
`ξ = \bar ψ₁ ψ₂`. Mellin inversion gives (`pairKernel_mellin`)
`K_χ(u) = (1/2π) ∫ w̃(2 + it) N^{2+it} L(2 + it - iu, χ) L(2 + it + iu, χ⁻¹) dt`.
-/

open Complex MeasureTheory

namespace Young.Hybrid

/-- `Σ_{n ≥ 0} χ(n+1) (n+1)^{-w} = L(w, χ)` for `Re w > 1`. -/
theorem tsum_char_shift {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) {w : ℂ} (hw : 1 < w.re) :
    ∑' n : ℕ, χ ((n + 1 : ℕ) : ZMod M) * ((n + 1 : ℕ) : ℂ) ^ (-w) = χ.LFunction w := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ hw, LSeries]
  have hs : LSeriesSummable (fun n ↦ χ n) w := χ.LSeriesSummable_of_one_lt_re hw
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).2 hs), LSeries.term_zero, zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), cpow_neg, div_eq_mul_inv]

theorem summable_norm_char_shift {M : ℕ} (χ : DirichletCharacter ℂ M) {w : ℂ} (hw : 1 < w.re) :
    Summable fun n : ℕ ↦ ‖χ ((n + 1 : ℕ) : ZMod M) * ((n + 1 : ℕ) : ℂ) ^ (-w)‖ := by
  have hb : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (-w.re) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  refine hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos n), neg_re]
  exact mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one χ _)

/-- The coefficient `χ(m) \bar χ(n) (m/n)^{iu}` at `(m, n) = (i.1 + 1, i.2 + 1)`. -/
noncomputable def pairCoef {M : ℕ} (χ : DirichletCharacter ℂ M) (u : ℝ) (i : ℕ × ℕ) : ℂ :=
  χ ((i.1 + 1 : ℕ) : ZMod M) * ((i.1 + 1 : ℕ) : ℂ) ^ ((u : ℂ) * I) *
    (χ⁻¹ ((i.2 + 1 : ℕ) : ZMod M) * ((i.2 + 1 : ℕ) : ℂ) ^ (-((u : ℂ) * I)))

theorem norm_pairCoef_le {M : ℕ} (χ : DirichletCharacter ℂ M) (u : ℝ) (i : ℕ × ℕ) :
    ‖pairCoef χ u i‖ ≤ 1 := by
  unfold pairCoef
  rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos _),
    norm_natCast_cpow_of_pos (Nat.succ_pos _)]
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, neg_re,
    neg_zero, Real.rpow_zero, mul_one]
  exact mul_le_one₀ (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)
    (DirichletCharacter.norm_le_one _ _)

/-- The pair kernel `K_χ(u)`. -/
noncomputable def pairKernel {M : ℕ} (χ : DirichletCharacter ℂ M) (u N : ℝ) : ℂ :=
  ∑' i : ℕ × ℕ, pairCoef χ u i * (lgw ((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ)) / N) : ℂ)

/-- The double Dirichlet series of `pairCoef` is `L(s - iu, χ) L(s + iu, χ⁻¹)`. -/
theorem tsum_pairCoef {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (u : ℝ) {s : ℂ}
    (hs : 1 < s.re) :
    ∑' i : ℕ × ℕ, pairCoef χ u i *
        (((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) : ℝ)) : ℂ) ^ (-s) =
      χ.LFunction (s - (u : ℂ) * I) * χ⁻¹.LFunction (s + (u : ℂ) * I) := by
  have h1 : 1 < (s - (u : ℂ) * I).re := by simpa using hs
  have h2 : 1 < (s + (u : ℂ) * I).re := by simpa using hs
  rw [← tsum_char_shift χ h1, ← tsum_char_shift χ⁻¹ h2,
    tsum_mul_tsum_of_summable_norm (summable_norm_char_shift χ h1)
      (summable_norm_char_shift χ⁻¹ h2)]
  refine tsum_congr fun i ↦ ?_
  have hm : ((i.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have hn : ((i.2 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have e : (((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) : ℝ)) : ℂ) =
      ((i.1 + 1 : ℕ) : ℂ) * ((i.2 + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [e, natCast_mul_natCast_cpow]
  unfold pairCoef
  have c1 : ((i.1 + 1 : ℕ) : ℂ) ^ (-(s - (u : ℂ) * I)) =
      ((i.1 + 1 : ℕ) : ℂ) ^ ((u : ℂ) * I) * ((i.1 + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [← cpow_add _ _ hm]; ring_nf
  have c2 : ((i.2 + 1 : ℕ) : ℂ) ^ (-(s + (u : ℂ) * I)) =
      ((i.2 + 1 : ℕ) : ℂ) ^ (-((u : ℂ) * I)) * ((i.2 + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [← cpow_add _ _ hn]; ring_nf
  rw [c1, c2]
  ring

/-- **Mellin form of the pair kernel.** -/
theorem pairKernel_mellin {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (u : ℝ) {N : ℝ}
    (hN : 0 < N) :
    pairKernel χ u N = 1 / (2 * Real.pi) * ∫ t : ℝ, gwM ((2 : ℝ) + t * I) *
      (N : ℂ) ^ ((2 : ℝ) + t * I) *
        (χ.LFunction ((2 : ℝ) + t * I - (u : ℂ) * I) *
          χ⁻¹.LFunction ((2 : ℝ) + t * I + (u : ℂ) * I)) := by
  have hsum : Summable fun i : ℕ × ℕ ↦ ‖pairCoef χ u i‖ *
      (((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ)) ^ (-(2 : ℝ)) := by
    have hb : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (-(2 : ℝ)) :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))
    have hp := hb.mul_of_nonneg hb (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine hp.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (norm_pairCoef_le χ u i)
  have hinv := lgw_sum_inversion (pairCoef χ u)
    (fun i : ℕ × ℕ ↦ ((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ)) (fun i ↦ by positivity) hN hsum
  rw [pairKernel, hinv]
  congr 2
  ext t
  rw [tsum_pairCoef χ u (by simp)]

/-! ### Shifting to `Re s = -ε` off the diagonal -/

theorem norm_LFunction_shift_le {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℂ) (v : ℝ), -1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖χ.LFunction (s + (v : ℂ) * I)‖ ≤ C * (3 + |v|) ^ 2 * (1 + |s.im|) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := LFunction_growth hχ
  refine ⟨C, hC, fun s v h1 h2 ↦ ?_⟩
  have hre : -1 / 2 ≤ (s + (v : ℂ) * I).re := by simpa using h1
  refine (hb _ hre).trans ?_
  have hn : 1 + ‖s + (v : ℂ) * I‖ ≤ (3 + |v|) * (1 + |s.im|) := by
    have := Complex.norm_le_abs_re_add_abs_im (s + (v : ℂ) * I)
    simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at this
    have hr : |s.re| ≤ 2 := abs_le.2 ⟨by linarith, h2⟩
    have := abs_add_le s.im v
    nlinarith [abs_nonneg s.im, abs_nonneg v]
  calc C * (1 + ‖s + (v : ℂ) * I‖) ^ 2 ≤ C * ((3 + |v|) * (1 + |s.im|)) ^ 2 := by
        gcongr
    _ = C * (3 + |v|) ^ 2 * (1 + |s.im|) ^ 2 := by ring

/-- **Off the diagonal the pair kernel lives on `Re s = -ε`.** -/
theorem pairKernel_shift {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ ≠ 1) (u : ℝ)
    {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    pairKernel χ u N = 1 / (2 * Real.pi) * ∫ t : ℝ, gwM ((-ε : ℝ) + t * I) *
      (N : ℂ) ^ ((-ε : ℝ) + t * I) *
        (χ.LFunction ((-ε : ℝ) + t * I - (u : ℂ) * I) *
          χ⁻¹.LFunction ((-ε : ℝ) + t * I + (u : ℂ) * I)) := by
  rw [pairKernel_mellin χ u hN]
  have hχ' : χ⁻¹ ≠ 1 := fun h ↦ hχ (inv_eq_one.1 h)
  obtain ⟨C₁, hC₁, h₁⟩ := norm_LFunction_shift_le hχ
  obtain ⟨C₂, hC₂, h₂⟩ := norm_LFunction_shift_le hχ'
  set Z : ℂ → ℂ := fun s ↦ χ.LFunction (s - (u : ℂ) * I) * χ⁻¹.LFunction (s + (u : ℂ) * I)
  have hZd : Differentiable ℂ Z := fun s ↦
    ((DirichletCharacter.differentiable_LFunction hχ).comp (differentiable_id.sub_const _) s).mul
      ((DirichletCharacter.differentiable_LFunction hχ').comp (differentiable_id.add_const _) s)
  have hshift := gauss_shift (X := N) (σ₀ := -ε) (σ₁ := 2) (s₀ := 1) hN (by linarith)
    (by norm_num) isOpen_univ (Set.subset_univ _) (Z := Z) (E := 0) (F := Z)
    (fun s _ _ ↦ by simp) (differentiableOn_const 0) hZd.differentiableOn
    (K := C₁ * (3 + |u|) ^ 2 * (C₂ * (3 + |u|) ^ 2)) (A := 4) (fun s h1 h2 _ ↦ by
      have e1 : s - (u : ℂ) * I = s + ((-u : ℝ) : ℂ) * I := by push_cast; ring
      have a1 := h₁ s (-u) (by linarith) h2
      have a2 := h₂ s u (by linarith) h2
      rw [abs_neg] at a1
      simp only [Z, e1, norm_mul]
      calc ‖χ.LFunction (s + ((-u : ℝ) : ℂ) * I)‖ * ‖χ⁻¹.LFunction (s + (u : ℂ) * I)‖
          ≤ (C₁ * (3 + |u|) ^ 2 * (1 + |s.im|) ^ 2) * (C₂ * (3 + |u|) ^ 2 * (1 + |s.im|) ^ 2) :=
            mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
        _ = _ := by ring)
  simp only [Pi.zero_apply, mul_zero, zero_add] at hshift
  simp only [Z] at hshift
  rw [hshift]

/-! ### The functional equation on `Re s = -ε` -/

/-- The Euler factor `E(w) = ∏_{p | M} (1 - χ*(p) p^{-w})` relating `L(w, χ)` and `L(w, χ*)`. -/
noncomputable def eulerFac {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (w : ℂ) : ℂ :=
  ∏ p ∈ M.primeFactors, (1 - χs p * (p : ℂ) ^ (-w))

theorem eulerFac_ne_zero {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) {w : ℂ} (hw : 0 < w.re) :
    eulerFac M χs w ≠ 0 := by
  unfold eulerFac
  refine Finset.prod_ne_zero_iff.2 fun p hp ↦ sub_ne_zero.2 fun h ↦ ?_
  have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hn : ‖χs p * (p : ℂ) ^ (-w)‖ < 1 := by
    rw [norm_mul, norm_natCast_cpow_of_pos (by omega), neg_re]
    have : (p : ℝ) ^ (-w.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp1) (by linarith)
    calc ‖χs p‖ * (p : ℝ) ^ (-w.re) ≤ 1 * (p : ℝ) ^ (-w.re) :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)
      _ < 1 := by linarith
  rw [← h, norm_one] at hn
  exact lt_irrefl _ hn

/-- **The functional equation for the pair kernel's Dirichlet series.** For `χ` induced by a
primitive even `χ*` mod `q`, on `Re s < 0`:
`L(s - iu, χ) L(s + iu, χ⁻¹) = R(s, u) q^{1-2s} γ_{1-s}(u) L(1-s-iu, χ) L(1-s+iu, χ⁻¹)`,
with `R(s, u) = E(s - iu) E'(s + iu) / (E(1 - s - iu) E'(1 - s + iu))`. -/
theorem pair_fe {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M) {χs : DirichletCharacter ℂ q}
    (hp : χs.IsPrimitive) (he : χs.Even) {s : ℂ} (hs : s.re < 0) (u : ℝ) :
    (DirichletCharacter.changeLevel hqM χs).LFunction (s - (u : ℂ) * I) *
        (DirichletCharacter.changeLevel hqM χs)⁻¹.LFunction (s + (u : ℂ) * I) =
      (eulerFac M χs (s - (u : ℂ) * I) * eulerFac M χs⁻¹ (s + (u : ℂ) * I) /
          (eulerFac M χs (1 - s - (u : ℂ) * I) * eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I))) *
        ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u) *
        ((DirichletCharacter.changeLevel hqM χs).LFunction (1 - s - (u : ℂ) * I) *
          (DirichletCharacter.changeLevel hqM χs)⁻¹.LFunction (1 - s + (u : ℂ) * I)) := by
  have hinv : (DirichletCharacter.changeLevel hqM χs)⁻¹ =
      DirichletCharacter.changeLevel hqM χs⁻¹ := (map_inv _ _).symm
  rw [hinv]
  have hre1 : 1 < (1 - s).re := by simp; linarith
  have L1 : ∀ (ψ : DirichletCharacter ℂ q) (w : ℂ), (w.re < 0 ∨ 1 < w.re) →
      (DirichletCharacter.changeLevel hqM ψ).LFunction w = ψ.LFunction w * eulerFac M ψ w := by
    intro ψ w hw
    refine DirichletCharacter.LFunction_changeLevel hqM ψ (Or.inr fun h ↦ ?_)
    rw [h] at hw; norm_num at hw
  have r1 : (s - (u : ℂ) * I).re < 0 := by simpa using hs
  have r2 : (s + (u : ℂ) * I).re < 0 := by simpa using hs
  have r3 : 1 < (1 - s - (u : ℂ) * I).re := by simpa using hre1
  have r4 : 1 < (1 - s + (u : ℂ) * I).re := by simpa using hre1
  rw [L1 χs _ (Or.inl r1), L1 χs⁻¹ _ (Or.inl r2), L1 χs _ (Or.inr r3), L1 χs⁻¹ _ (Or.inr r4)]
  have hfe := lfun_fe hp he (s := 1 - s) (by linarith) (Or.inr (ne_of_gt hre1)) u
  have e1 : 1 - (1 - s) - (u : ℂ) * I = s - (u : ℂ) * I := by ring
  have e2 : 1 - (1 - s) + (u : ℂ) * I = s + (u : ℂ) * I := by ring
  have e3 : 2 * (1 - s) - 1 = 1 - 2 * s := by ring
  rw [e1, e2, e3] at hfe
  have n3 := eulerFac_ne_zero M χs (w := 1 - s - (u : ℂ) * I) (by linarith)
  have n4 := eulerFac_ne_zero M χs⁻¹ (w := 1 - s + (u : ℂ) * I) (by linarith)
  calc χs.LFunction (s - (u : ℂ) * I) * eulerFac M χs (s - (u : ℂ) * I) *
        (χs⁻¹.LFunction (s + (u : ℂ) * I) * eulerFac M χs⁻¹ (s + (u : ℂ) * I))
      = (χs.LFunction (s - (u : ℂ) * I) * χs⁻¹.LFunction (s + (u : ℂ) * I)) *
          (eulerFac M χs (s - (u : ℂ) * I) * eulerFac M χs⁻¹ (s + (u : ℂ) * I)) := by ring
    _ = _ := by
      rw [hfe]
      field_simp

end Young.Hybrid
