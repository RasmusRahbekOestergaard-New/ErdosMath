/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Prop53Bound
import Young.Hybrid.ShiftT

/-!
# The bilinear family bound for a general weight (blueprint, Prop. 5.5 Step 8)

`norm_family_le` handles the weight `w(|t|/T)`. In the shifted part of `S_∞` the separation
variable `τ` moves the weight to `w(|t − τ|/T)`, so here the weight is any continuous, compactly
supported `W ≥ 0`, with `Ŵ(L) = ∫ W(t) e^{itL} dt`. The bound is
`φ(ℓ) |Σ_χ κ_c Σ_{u,v} 1[orth] A_uχ \bar{A'_vχ} Ŵ(L(u, v))| ≤ K ∫ W(t) G(t) dt` with
`G = ½ (famG A + famG A')` (`norm_family_W_le`). The `τ`-average of the right side is then
estimated block by block (`ShiftT`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

/-- `Ŵ(L) = ∫ W(t) e^{itL} dt`. -/
noncomputable def wHatW (W : ℝ → ℝ) (L : ℝ) : ℂ :=
  ∫ t : ℝ, (W t : ℂ) * Complex.exp ((t * L : ℝ) * Complex.I)

theorem continuous_W_exp {W : ℝ → ℝ} (hW : Continuous W) (L : ℝ) :
    Continuous fun t : ℝ ↦ (W t : ℂ) * Complex.exp ((t * L : ℝ) * Complex.I) :=
  (Complex.continuous_ofReal.comp hW).mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const))

theorem integrable_W_exp {W : ℝ → ℝ} (hW : Continuous W) (hWs : HasCompactSupport W) (L : ℝ) :
    Integrable fun t : ℝ ↦ (W t : ℂ) * Complex.exp ((t * L : ℝ) * Complex.I) := by
  refine (continuous_W_exp hW L).integrable_of_hasCompactSupport ?_
  exact (hWs.comp_left Complex.ofReal_zero).mul_right

theorem integrable_W_mul {W G : ℝ → ℝ} (hW : Continuous W) (hWs : HasCompactSupport W)
    (hG : Continuous G) : Integrable fun t ↦ W t * G t :=
  (hW.mul hG).integrable_of_hasCompactSupport hWs.mul_right

open scoped Classical in
/-- **The `t`-integrated bilinear bound for a general weight.** -/
theorem norm_orth_W_le {W : ℝ → ℝ} (hW : Continuous W) (hWs : HasCompactSupport W)
    (hW0 : ∀ t, 0 ≤ W t) {m : ℕ} [NeZero m] (N : ℝ) (A A' : ℕ × ℕ → ℂ) :
    (m.totient : ℝ) * ‖∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if orthCond m x y then A x * conj (A' y) * wHatW W (logRatio x y) else 0‖ ≤
      ∫ t, W t * ((orthG m N A t + orthG m N A' t) / 2) := by
  set E : ℝ → ℂ := fun t ↦ ∑ x ∈ pairs N, ∑ y ∈ pairs N,
    if orthCond m x y then
      A x * conj (A' y) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I)
    else 0 with hE
  have hint : ∀ x y : ℕ × ℕ, Integrable fun t : ℝ ↦ (W t : ℂ) *
      (if orthCond m x y then
        A x * conj (A' y) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I) else 0) := by
    intro x y
    split_ifs
    · refine ((integrable_W_exp hW hWs (logRatio x y)).const_mul (A x * conj (A' y))).congr
        (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only; ring
    · simp
  have hS : (∑ x ∈ pairs N, ∑ y ∈ pairs N,
        if orthCond m x y then A x * conj (A' y) * wHatW W (logRatio x y) else 0) =
      ∫ t, (W t : ℂ) * E t := by
    simp_rw [hE, mul_sum]
    rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint x y]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [integral_finsetSum _ fun y _ ↦ hint x y]
    refine sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · unfold wHatW
      rw [← integral_const_mul]
      congr 1; ext t; ring
    · simp
  have hG : Continuous fun t ↦ (orthG m N A t + orthG m N A' t) / 2 :=
    ((continuous_orthG m N A).add (continuous_orthG m N A')).div_const 2
  have hφ : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos m)
  have hpt : ∀ t, (m.totient : ℝ) * ‖(W t : ℂ) * E t‖ ≤
      W t * ((orthG m N A t + orthG m N A' t) / 2) := by
    intro t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 t)]
    have := norm_orth_bilin_le (m := m) N t A A'
    calc (m.totient : ℝ) * (W t * ‖E t‖) = W t * ((m.totient : ℝ) * ‖E t‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (hW0 t)
  rw [hS]
  calc (m.totient : ℝ) * ‖∫ t, (W t : ℂ) * E t‖
      ≤ (m.totient : ℝ) * ∫ t, ‖(W t : ℂ) * E t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hφ.le
    _ = ∫ t, (m.totient : ℝ) * ‖(W t : ℂ) * E t‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ t, W t * ((orthG m N A t + orthG m N A' t) / 2) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun t ↦ by positivity)
          (integrable_W_mul hW hWs hG) (Filter.Eventually.of_forall hpt)

open scoped Classical in
/-- **The bilinear family bound for a general weight**: for `|κ_c| ≤ K`,
`φ(ℓ) |Σ_{x ∈ primFam R ℓ} κ_c Σ_{u,v} 1[orth] A_uχ \bar{A'_vχ} Ŵ(L)| ≤
K ∫ W(t) ½ (famG A (t) + famG A' (t)) dt`. -/
theorem norm_family_W_le {W : ℝ → ℝ} (hW : Continuous W) (hWs : HasCompactSupport W)
    (hW0 : ∀ t, 0 ≤ W t) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (R N : ℝ) (κ : ℕ → ℂ) {K : ℝ}
    (hκ : ∀ c, ‖κ c‖ ≤ K) (A A' : ℕ × ℕ → ℂ) :
    (ℓ.totient : ℝ) * ‖∑ x ∈ primFam R ℓ, κ x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHatW W (logRatio u v)
        else 0‖ ≤
      K * ∫ t, W t * ((famG allΘ R ℓ N A t + famG allΘ R ℓ N A' t) / 2) := by
  have : NeZero ℓ := ⟨by omega⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans (hκ 0)
  have hφ : (0 : ℝ) ≤ ℓ.totient := Nat.cast_nonneg _
  have hc : ∀ x : Σ j : ℕ, DirichletCharacter ℂ j, Continuous fun t ↦
      W t * ((orthG ℓ N (twist A x) t + orthG ℓ N (twist A' x) t) / 2) := fun x ↦
    hW.mul (((continuous_orthG _ _ _).add (continuous_orthG _ _ _)).div_const 2)
  have hsum : ∫ t, W t * ((famG allΘ R ℓ N A t + famG allΘ R ℓ N A' t) / 2) =
      ∑ x ∈ primFam R ℓ,
        ∫ t, W t * ((orthG ℓ N (twist A x) t + orthG ℓ N (twist A' x) t) / 2) := by
    rw [← integral_finsetSum _ fun x _ ↦ (hc x).integrable_of_hasCompactSupport hWs.mul_right]
    congr 1; ext t
    rw [← mul_sum, ← sum_div, sum_add_distrib, sum_orthG_twist, sum_orthG_twist]
  rw [hsum, mul_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hφ).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [norm_mul]
  calc (ℓ.totient : ℝ) * (‖κ x.1‖ * ‖∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHatW W (logRatio u v)
        else 0‖)
      = ‖κ x.1‖ * ((ℓ.totient : ℝ) * ‖∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if orthCond ℓ u v then twist A x u * conj (twist A' x v) * wHatW W (logRatio u v)
        else 0‖) := by ring
    _ ≤ K * ∫ t, W t * ((orthG ℓ N (twist A x) t + orthG ℓ N (twist A' x) t) / 2) :=
        mul_le_mul (hκ _) (norm_orth_W_le hW hWs hW0 N _ _) (by positivity) hK

end Young.Hybrid
