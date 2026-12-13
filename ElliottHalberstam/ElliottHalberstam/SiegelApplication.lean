import ElliottHalberstam.SiegelCoefficients
import ElliottHalberstam.LFunctionStrip

/-!
# Estermann's inequality for products `ζ(s) P(s)`

Let `P` be entire, and let `ζ(s) P(s) = ∑ a(n) n^{-s}` for `Re s > 1` with `a(n) ≥ 0`, `a(1) = 1`.
Put `λ = P(1) ≥ 0`, and let `|P| ≤ B₀` on the circle `|s − 2| = 3/2`, with `B₀ ≥ max(1, λ)`.
If `7/8 ≤ β < 1` and `Re (ζ(β) P(β)) ≤ 0`, then

`1 − β ≤ C B₀^{8 (1 − β)} λ`

with an absolute constant `C` (`exists_residue_lower_bound`).
-/

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter

namespace ElliottHalberstam

/-- The entire function `(s − 1) ζ(s)`. -/
noncomputable def zetaEntire : ℂ → ℂ := LFunctionTrivChar₁ 1

theorem differentiable_zetaEntire : Differentiable ℂ zetaEntire :=
  differentiable_LFunctionTrivChar₁ 1

theorem zetaEntire_one : zetaEntire 1 = 1 := by
  simp [zetaEntire]

theorem zetaEntire_of_ne {s : ℂ} (hs : s ≠ 1) : zetaEntire s = (s - 1) * riemannZeta s := by
  rw [zetaEntire, LFunctionTrivChar₁, Function.update_of_ne hs, LFunctionTrivChar,
    LFunction_modOne_eq]

/-- A choice of `M` with `4 B (3/4)^M ≤ 1/2` and `M ≤ 4 log (8 B) + 2`. -/
theorem exists_nat_pow_le {B : ℝ} (hB : 1 ≤ B) :
    ∃ M : ℕ, 1 ≤ M ∧ 4 * B * (3 / 4 : ℝ) ^ M ≤ 1 / 2 ∧ (M : ℝ) ≤ 4 * Real.log (8 * B) + 2 := by
  have hL : 0 ≤ Real.log (8 * B) := Real.log_nonneg (by linarith)
  refine ⟨⌈4 * Real.log (8 * B)⌉₊ + 1, by omega, ?_, ?_⟩
  · set M := ⌈4 * Real.log (8 * B)⌉₊ + 1 with hM
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
    have h2 : (3 / 4 : ℝ) ^ M ≤ Real.exp (-Real.log (8 * B)) := by
      calc (3 / 4 : ℝ) ^ M ≤ Real.exp (-(1 / 4)) ^ M := pow_le_pow_left₀ (by norm_num) h1 M
        _ = Real.exp (M * -(1 / 4)) := (Real.exp_nat_mul _ M).symm
        _ ≤ Real.exp (-Real.log (8 * B)) := by
            refine Real.exp_le_exp.mpr ?_
            have : 4 * Real.log (8 * B) ≤ M := by
              rw [hM]; push_cast; linarith [Nat.le_ceil (4 * Real.log (8 * B))]
            linarith
    rw [Real.exp_neg, Real.exp_log (by linarith)] at h2
    calc 4 * B * (3 / 4 : ℝ) ^ M ≤ 4 * B * (8 * B)⁻¹ :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = 1 / 2 := by field_simp; norm_num
  · push_cast
    have := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hL)
    linarith

/-- The real-variable step. -/
theorem le_of_half_le {d lam B : ℝ} (hd : 0 < d) (hd8 : d ≤ 1 / 8) (hlam : 0 ≤ lam)
    (hB : 1 ≤ B) {M : ℕ} (hM : (M : ℝ) ≤ 4 * Real.log (8 * B) + 2)
    (h : 1 / 2 ≤ lam * (1 / d + M * (1 + d) ^ M)) :
    d ≤ 12 * (8 * B) ^ (8 * d) * lam := by
  have hL : 0 ≤ Real.log (8 * B) := Real.log_nonneg (by linarith)
  set x : ℝ := d * M with hx
  have hx0 : 0 ≤ x := by positivity
  have hexp1 : (1 + d) ^ M ≤ Real.exp x := by
    calc (1 + d) ^ M ≤ Real.exp d ^ M :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp d]) M
      _ = Real.exp x := by rw [← Real.exp_nat_mul, hx, mul_comm]
  have hexp0 : 0 < Real.exp x := Real.exp_pos x
  have hxe : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hMle : (M : ℝ) ≤ Real.exp x / d := by
    rw [le_div_iff₀ hd, mul_comm]; exact hxe
  have hone : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx0
  have h1 : 1 / d + M * (1 + d) ^ M ≤ 2 * Real.exp (2 * x) / d := by
    have ha : (M : ℝ) * (1 + d) ^ M ≤ Real.exp x / d * Real.exp x :=
      mul_le_mul hMle hexp1 (by positivity) (by positivity)
    have hb : 1 / d ≤ Real.exp x * Real.exp x / d := by
      gcongr; nlinarith
    have hc : Real.exp (2 * x) = Real.exp x * Real.exp x := by
      rw [← Real.exp_add]; ring_nf
    rw [hc]
    have hd : Real.exp x / d * Real.exp x = Real.exp x * Real.exp x / d := by ring
    have he : 2 * (Real.exp x * Real.exp x) / d
        = Real.exp x * Real.exp x / d + Real.exp x * Real.exp x / d := by ring
    linarith
  have h2 : 1 / 2 ≤ lam * (2 * Real.exp (2 * x) / d) :=
    h.trans (mul_le_mul_of_nonneg_left h1 hlam)
  have h3 : d ≤ 4 * lam * Real.exp (2 * x) := by
    have : lam * (2 * Real.exp (2 * x) / d) = 2 * lam * Real.exp (2 * x) / d := by ring
    rw [this, le_div_iff₀ hd] at h2
    linarith
  have h4 : Real.exp (2 * x) ≤ 3 * (8 * B) ^ (8 * d) := by
    have hle : 2 * x ≤ Real.log (8 * B) * (8 * d) + 1 := by
      rw [hx]
      have := mul_le_mul_of_nonneg_left hM hd.le
      nlinarith
    calc Real.exp (2 * x) ≤ Real.exp (Real.log (8 * B) * (8 * d) + 1) := Real.exp_le_exp.mpr hle
      _ = (8 * B) ^ (8 * d) * Real.exp 1 := by
          rw [Real.exp_add, Real.rpow_def_of_pos (by linarith)]
      _ ≤ (8 * B) ^ (8 * d) * 3 :=
          mul_le_mul_of_nonneg_left (by have := Real.exp_one_lt_d9; linarith)
            (Real.rpow_nonneg (by linarith) _)
      _ = 3 * (8 * B) ^ (8 * d) := mul_comm _ _
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4 * lam)
  linarith

/-- **Estermann's inequality for `ζ(s) P(s)`.** -/
theorem exists_residue_lower_bound :
    ∃ C > (0 : ℝ), ∀ (a : ArithmeticFunction ℂ), (∀ n, 0 ≤ a n) → a 1 = 1 →
      (∀ s : ℂ, 1 < s.re → LSeriesSummable ↗a s) →
      ∀ (P : ℂ → ℂ), Differentiable ℂ P →
      (∀ s : ℂ, 1 < s.re → LSeries ↗a s = riemannZeta s * P s) →
      ∀ (lam B0 : ℝ), 0 ≤ lam → P 1 = lam → 1 ≤ B0 → lam ≤ B0 →
      (∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖P s‖ ≤ B0) →
      ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → (riemannZeta β * P β).re ≤ 0 →
      1 - β ≤ C * B0 ^ (8 * (1 - β)) * lam := by
  obtain ⟨Cz, hCz⟩ := (isCompact_sphere (2 : ℂ) (3 / 2)).exists_bound_of_continuousOn
    differentiable_zetaEntire.continuous.continuousOn
  have hCz0 : 0 ≤ Cz := (norm_nonneg _).trans (hCz (2 + (3 / 2 : ℝ)) (by
    rw [mem_sphere_iff_norm]; simp))
  set K : ℝ := 2 * (Cz + 1) with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  refine ⟨96 * K, by positivity, fun a ha ha1 hsum P hP hL lam B0 hlam hP1 hB01 hlamB hPB β hβ hβ1
    hneg ↦ ?_⟩
  -- the entire function `H`
  set g : ℂ → ℂ := fun s ↦ zetaEntire s * P s with hg
  have hgd : Differentiable ℂ g := differentiable_zetaEntire.mul hP
  have hg1 : g 1 = lam := by rw [hg]; simp only; rw [zetaEntire_one, one_mul, hP1]
  set H : ℂ → ℂ := dslope g 1 with hH
  have hHd : Differentiable ℂ H := by
    rw [← differentiableOn_univ, hH, Complex.differentiableOn_dslope Filter.univ_mem,
      differentiableOn_univ]
    exact hgd
  have hHne : ∀ s : ℂ, s ≠ 1 → H s = riemannZeta s * P s - lam / (s - 1) := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [hH, dslope_of_ne _ hs, slope_def_field, hg1, hg]
    simp only
    rw [zetaEntire_of_ne hs]
    field_simp
  -- the real coefficients
  set a' : ℕ → ℝ := fun n ↦ (a n).re with ha'
  have hcoe : (fun n ↦ ((a' n : ℝ) : ℂ)) = ↗a := by
    funext n
    refine Complex.ext (by simp [ha']) ?_
    have := (Complex.nonneg_iff.mp (ha n)).2
    simp [ha', ← this]
  have ha'0 : ∀ n, 0 ≤ a' n := fun n ↦ (Complex.nonneg_iff.mp (ha n)).1
  have ha'1 : 1 ≤ a' 1 := by rw [ha']; simp [ha1]
  have habs : LSeries.abscissaOfAbsConv (fun n ↦ ((a' n : ℝ) : ℂ)) ≤ 1 := by
    rw [hcoe]
    exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y hy ↦
      hsum y (by simpa using (by exact_mod_cast hy : (1 : ℝ) < y))
  have hFH : ∀ s : ℂ, 1 < s.re →
      LSeries (fun n ↦ ((a' n : ℝ) : ℂ)) s = H s + lam / (s - 1) := by
    intro s hs
    have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs; simp at hs
    rw [hcoe, hL s hs, hHne s hs1]; ring
  have hB0 : (0 : ℝ) ≤ B0 := by linarith
  have hHB : ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖H s‖ ≤ K * B0 := by
    intro s hs
    have hn : ‖s - 2‖ = 3 / 2 := by rwa [mem_sphere_iff_norm] at hs
    have hs1' : (1 : ℝ) / 2 ≤ ‖s - 1‖ := by
      have h := norm_sub_norm_le (s - 2) (-1 : ℂ)
      have e : s - 2 - -1 = s - 1 := by ring
      rw [e, hn, norm_neg, norm_one] at h
      linarith
    have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs1'; simp at hs1'; linarith
    rw [hH, dslope_of_ne _ hs1, slope_def_field, hg1, norm_div]
    have hnum : ‖g s - (lam : ℂ)‖ ≤ Cz * B0 + B0 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [hg]; simp only; rw [norm_mul]
        exact mul_le_mul (hCz s hs) (hPB s hs) (norm_nonneg _) hCz0
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam]; exact hlamB
    rw [div_le_iff₀ (by linarith)]
    have : (Cz * B0 + B0) ≤ K * B0 * (1 / 2) := by rw [hK]; ring_nf; linarith
    calc ‖g s - (lam : ℂ)‖ ≤ K * B0 * (1 / 2) := hnum.trans this
      _ ≤ K * B0 * ‖s - 1‖ := mul_le_mul_of_nonneg_left hs1' (by positivity)
  have hβne : (β : ℂ) ≠ 1 := by
    intro h; have : β = 1 := by exact_mod_cast h
    linarith
  have hnegH : (H β).re ≤ lam / (1 - β) := by
    rw [hHne _ hβne, Complex.sub_re]
    have e : ((lam : ℂ) / ((β : ℂ) - 1)).re = -(lam / (1 - β)) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [← neg_sub 1 β, div_neg]
    rw [e]; linarith
  have hKB : 1 ≤ K * B0 := one_le_mul_of_one_le_of_one_le hK1 hB01
  obtain ⟨M, hM1, hM2, hM3⟩ := exists_nat_pow_le hKB
  have hmain := half_le_residue_mul ha'0 ha'1 habs hHd hlam hFH hHB hβ hβ1 hnegH hM1 hM2
  have hd : 0 < 1 - β := by linarith
  have hd8 : 1 - β ≤ 1 / 8 := by linarith
  rw [show (2 : ℝ) - β = 1 + (1 - β) by ring] at hmain
  have hfin := le_of_half_le hd hd8 hlam hKB hM3 hmain
  refine hfin.trans ?_
  have hpow : (8 * (K * B0)) ^ (8 * (1 - β)) ≤ 8 * K * B0 ^ (8 * (1 - β)) := by
    rw [show 8 * (K * B0) = 8 * K * B0 by ring,
      Real.mul_rpow (by positivity) hB0]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hB0 _)
    calc (8 * K) ^ (8 * (1 - β)) ≤ (8 * K) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 8 * K := Real.rpow_one _
  calc 12 * (8 * (K * B0)) ^ (8 * (1 - β)) * lam
      ≤ 12 * (8 * K * B0 ^ (8 * (1 - β))) * lam := by gcongr
    _ = 96 * K * B0 ^ (8 * (1 - β)) * lam := by ring

end ElliottHalberstam
