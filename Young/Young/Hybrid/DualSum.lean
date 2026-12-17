/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.FEPair

/-!
# Factoring out the gcd in the dual sum (Theorem 1.5, stage E)

Writing `(m, n) = (g a, g b)` with `gcd(a, b) = 1`,
`L(w - iu, χ) L(w + iu, χ⁻¹) = L(2w, χ₀) Σ_{(a,b)=1} χ(a) \bar χ(b) (a/b)^{iu} (ab)^{-w}`,
since `χ(g) \bar χ(g) = 1_{(g, M) = 1}`. The pole of `L(2w, χ₀)` at `w = 1/2` produces the
dual polar term that matches the elementary main term.
-/

open Complex

namespace Young.Hybrid

/-- Coprime pairs `(a, b) = (i.1 + 1, i.2 + 1)`. -/
abbrev CopPair : Type := {i : ℕ × ℕ // Nat.Coprime (i.1 + 1) (i.2 + 1)}

theorem gcd_pos_succ (m n : ℕ) : 0 < Nat.gcd (m + 1) (n + 1) :=
  Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)

theorem div_gcd_pos_left (m n : ℕ) : 0 < (m + 1) / Nat.gcd (m + 1) (n + 1) :=
  Nat.div_pos (Nat.gcd_le_left _ (Nat.succ_pos _)) (gcd_pos_succ m n)

theorem div_gcd_pos_right (m n : ℕ) : 0 < (n + 1) / Nat.gcd (m + 1) (n + 1) :=
  Nat.div_pos (Nat.gcd_le_right _ (Nat.succ_pos _)) (gcd_pos_succ m n)

/-- `(g, (a, b)) ↦ (g a, g b)`, a bijection onto all pairs. -/
def gcdEquiv : ℕ × CopPair ≃ ℕ × ℕ where
  toFun p := ((p.1 + 1) * (p.2.1.1 + 1) - 1, (p.1 + 1) * (p.2.1.2 + 1) - 1)
  invFun i := (Nat.gcd (i.1 + 1) (i.2 + 1) - 1,
    ⟨((i.1 + 1) / Nat.gcd (i.1 + 1) (i.2 + 1) - 1, (i.2 + 1) / Nat.gcd (i.1 + 1) (i.2 + 1) - 1), by
      simp only
      rw [Nat.sub_add_cancel (div_gcd_pos_left _ _), Nat.sub_add_cancel (div_gcd_pos_right _ _)]
      exact Nat.coprime_div_gcd_div_gcd (gcd_pos_succ _ _)⟩)
  left_inv p := by
    obtain ⟨g, ⟨⟨a, b⟩, hc⟩⟩ := p
    have ha : 1 ≤ (g + 1) * (a + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hb : 1 ≤ (g + 1) * (b + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hg : Nat.gcd ((g + 1) * (a + 1)) ((g + 1) * (b + 1)) = g + 1 := by
      rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hc, mul_one]
    simp only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, hg,
      Nat.mul_div_cancel_left _ (Nat.succ_pos g), Nat.add_sub_cancel]
  right_inv i := by
    obtain ⟨m, n⟩ := i
    simp only [Nat.sub_add_cancel (gcd_pos_succ m n), Nat.sub_add_cancel (div_gcd_pos_left m n),
      Nat.sub_add_cancel (div_gcd_pos_right m n), Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), Nat.add_sub_cancel]

theorem gcdEquiv_fst (g : ℕ) (c : CopPair) : (gcdEquiv (g, c)).1 + 1 = (g + 1) * (c.1.1 + 1) :=
  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))

theorem gcdEquiv_snd (g : ℕ) (c : CopPair) : (gcdEquiv (g, c)).2 + 1 = (g + 1) * (c.1.2 + 1) :=
  Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (by positivity))

theorem char_mul_inv_eq_copInd {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (g : ℕ) :
    χ ((g + 1 : ℕ) : ZMod M) * χ⁻¹ ((g + 1 : ℕ) : ZMod M) = copInd M g := by
  have h : χ ((g + 1 : ℕ) : ZMod M) * χ⁻¹ ((g + 1 : ℕ) : ZMod M) =
      (χ * χ⁻¹) ((g + 1 : ℕ) : ZMod M) := by rw [MulChar.coeToFun_mul]; rfl
  rw [h, mul_inv_cancel, copInd]
  by_cases hu : IsUnit ((g + 1 : ℕ) : ZMod M)
  · rw [MulChar.one_apply hu, if_pos ((ZMod.isUnit_iff_coprime _ _).1 hu)]
  · rw [MulChar.map_nonunit _ hu, if_neg fun h ↦ hu ((ZMod.isUnit_iff_coprime _ _).2 h)]

theorem natMul_cpow (a b : ℕ) (s : ℂ) : (((a * b : ℕ) : ℂ)) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ s := by
  rw [Nat.cast_mul, natCast_mul_natCast_cpow]

/-- The term of the double series at `(g a, g b)` factors. -/
theorem pairCoef_gcdEquiv {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (u : ℝ) (w : ℂ)
    (g : ℕ) (c : CopPair) :
    pairCoef χ u (gcdEquiv (g, c)) *
        ((((gcdEquiv (g, c)).1 + 1) * ((gcdEquiv (g, c)).2 + 1) : ℕ) : ℂ) ^ (-w) =
      (copInd M g * (((g + 1) * (g + 1) : ℕ) : ℂ) ^ (-w)) *
        (pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-w)) := by
  unfold pairCoef
  rw [gcdEquiv_fst, gcdEquiv_snd, ← char_mul_inv_eq_copInd χ g]
  have hg : ((g + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have e1 : ((g + 1) * (c.1.1 + 1) * ((g + 1) * (c.1.2 + 1)) : ℕ) =
      (g + 1) * (g + 1) * ((c.1.1 + 1) * (c.1.2 + 1)) := by ring
  rw [e1]
  simp only [natMul_cpow]
  simp only [Nat.cast_mul, map_mul]
  have hc : ((g + 1 : ℕ) : ℂ) ^ ((u : ℂ) * I) * ((g + 1 : ℕ) : ℂ) ^ (-((u : ℂ) * I)) = 1 := by
    rw [← cpow_add _ _ hg, add_neg_cancel, cpow_zero]
  push_cast at hc ⊢
  linear_combination (χ ((g : ZMod M) + 1) * χ ((c.1.1 : ZMod M) + 1) * χ⁻¹ ((g : ZMod M) + 1) *
    χ⁻¹ ((c.1.2 : ZMod M) + 1) * ((c.1.1 : ℂ) + 1) ^ ((u : ℂ) * I) *
    ((c.1.2 : ℂ) + 1) ^ (-((u : ℂ) * I)) * ((g : ℂ) + 1) ^ (-w) * ((g : ℂ) + 1) ^ (-w) *
    ((c.1.1 : ℂ) + 1) ^ (-w) * ((c.1.2 : ℂ) + 1) ^ (-w)) * hc

theorem summable_norm_copInd_sq (M : ℕ) {w : ℂ} (hw : 1 < w.re) :
    Summable fun g : ℕ ↦ ‖copInd M g * (((g + 1) * (g + 1) : ℕ) : ℂ) ^ (-w)‖ := by
  have hb : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (-w.re) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  refine hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun g ↦ ?_
  rw [norm_mul, natMul_cpow, norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos g), neg_re]
  have h1 : (((g + 1 : ℕ) : ℝ)) ^ (-w.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos g) (by linarith)
  calc ‖copInd M g‖ * ((((g + 1 : ℕ) : ℝ)) ^ (-w.re) * (((g + 1 : ℕ) : ℝ)) ^ (-w.re))
      ≤ 1 * (1 * (((g + 1 : ℕ) : ℝ)) ^ (-w.re)) := by
        gcongr
        · exact norm_copInd_le M g
    _ = _ := by ring

theorem summable_norm_pairCoef_cop {M : ℕ} (χ : DirichletCharacter ℂ M) (u : ℝ) {w : ℂ}
    (hw : 1 < w.re) :
    Summable fun c : CopPair ↦ ‖pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-w)‖ := by
  have hb : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (-w.re) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  have h2 : Summable fun i : ℕ × ℕ ↦ (((i.1 + 1 : ℕ) : ℝ)) ^ (-w.re) * (((i.2 + 1 : ℕ) : ℝ)) ^ (-w.re) :=
    hb.mul_of_nonneg hb (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have h3 := h2.comp_injective (Subtype.val_injective (p := fun i : ℕ × ℕ ↦
    Nat.Coprime (i.1 + 1) (i.2 + 1)))
  refine h3.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun c ↦ ?_
  rw [norm_mul, natMul_cpow, norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos _),
    norm_natCast_cpow_of_pos (Nat.succ_pos _), neg_re]
  exact mul_le_of_le_one_left (by positivity) (norm_pairCoef_le χ u c.1)

/-- **Factoring out the gcd.** -/
theorem tsum_pairCoef_gcd {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (u : ℝ) {w : ℂ}
    (hw : 1 < w.re) :
    ∑' i : ℕ × ℕ, pairCoef χ u i * (((i.1 + 1) * (i.2 + 1) : ℕ) : ℂ) ^ (-w) =
      (∑' g : ℕ, copInd M g * (((g + 1) * (g + 1) : ℕ) : ℂ) ^ (-w)) *
        ∑' c : CopPair, pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-w) := by
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_copInd_sq M hw)
    (summable_norm_pairCoef_cop χ u hw)]
  rw [← gcdEquiv.tsum_eq (fun i : ℕ × ℕ ↦ pairCoef χ u i * (((i.1 + 1) * (i.2 + 1) : ℕ) : ℂ) ^ (-w))]
  exact tsum_congr fun p ↦ pairCoef_gcdEquiv χ u w p.1 p.2

/-- **The L-function form**: `L(w - iu, χ) L(w + iu, χ⁻¹) = L(2w, χ₀) Σ_{(a,b)=1} ...`. -/
theorem lfun_pair_gcd {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (u : ℝ) {w : ℂ}
    (hw : 1 < w.re) :
    χ.LFunction (w - (u : ℂ) * I) * χ⁻¹.LFunction (w + (u : ℂ) * I) =
      DirichletCharacter.LFunctionTrivChar M (2 * w) *
        ∑' c : CopPair, pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-w) := by
  rw [← tsum_pairCoef χ u hw, ← tsum_copInd M (w := w) (by linarith)]
  have e1 : ∀ i : ℕ × ℕ, (((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) : ℝ)) : ℂ) =
      (((i.1 + 1) * (i.2 + 1) : ℕ) : ℂ) := fun i ↦ by push_cast; ring
  have e2 : ∀ g : ℕ, ((((g + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) = (((g + 1) * (g + 1) : ℕ) : ℂ) :=
    fun g ↦ by push_cast; ring
  simp only [e1, e2]
  exact tsum_pairCoef_gcd χ u hw

end Young.Hybrid
