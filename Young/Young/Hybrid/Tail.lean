/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.E1Fam

/-!
# The tail of the pair-kernel split (Theorem 1.5, stage E2)

The tail `Σ_{t₁,t₂} c(t₁, t₂) Σ'_{x_c > Y_t} pairCoef W_{-ε}(x_c)` of `pairKernel_split` is
continuous in `u` (it is the pair kernel minus continuous pieces, `continuous_tailPair`), and each
`(t₁, t₂)`-piece is `≪ 4^{ω(M)} N^{-A} q^{1+2A} (1+|u|)^{1+2A} Y_t^{-(A-1/2)}` (`norm_tailPiece_le`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

/-! ### Continuity of the pair kernel -/

theorem exp_neg_log_sq_le {y : ℝ} (hy : 0 < y) :
    Real.exp (-(Real.log y ^ 2)) ≤ Real.exp 1 * y ^ (-(2 : ℝ)) := by
  rw [Real.rpow_neg hy.le, Real.rpow_two, ← Real.exp_log (pow_pos hy 2), ← Real.exp_neg,
    ← Real.exp_add, Real.exp_le_exp, Real.log_pow]
  push_cast
  nlinarith [sq_nonneg (Real.log y - 1)]

theorem summable_lgw_pairs {N : ℝ} (hN : 0 < N) :
    Summable fun i : ℕ × ℕ ↦ lgw ((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ)) / N) := by
  have hb : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (-(2 : ℝ)) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))
  have hp := (hb.mul_of_nonneg hb (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left
    (gwC * Real.exp 1 * N ^ 2)
  refine hp.of_nonneg_of_le (fun _ ↦ (lgw_pos _).le) fun i ↦ ?_
  have h1 : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ) := by positivity
  unfold lgw
  have := exp_neg_log_sq_le (div_pos h1 hN)
  rw [Real.div_rpow h1.le hN.le, Real.mul_rpow (by positivity) (by positivity)] at this
  have e : N ^ (-(2 : ℝ)) = (N ^ 2)⁻¹ := by rw [Real.rpow_neg hN.le, Real.rpow_two]
  rw [e, div_inv_eq_mul] at this
  calc gwC * Real.exp (-(Real.log ((((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ)) / N) ^ 2))
      ≤ gwC * (Real.exp 1 * ((((i.1 + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) *
          (((i.2 + 1 : ℕ) : ℝ)) ^ (-(2 : ℝ))) * N ^ 2)) :=
        mul_le_mul_of_nonneg_left this gwC_pos.le
    _ = _ := by ring

theorem continuous_pairKernel {M : ℕ} (χ : DirichletCharacter ℂ M) {N : ℝ} (hN : 0 < N) :
    Continuous fun u ↦ pairKernel χ u N := by
  unfold pairKernel
  refine continuous_tsum (fun i ↦ (continuous_pairCoef χ i).mul continuous_const)
    (summable_lgw_pairs hN) fun i u ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lgw_pos _).le]
  exact mul_le_of_le_one_left (lgw_pos _).le (norm_pairCoef_le χ u i)

/-! ### The tail as a continuous function -/

/-- The elementary main term of a pair. -/
noncomputable def mainPair {M : ℕ} (χ : DirichletCharacter ℂ M) (u N Y : ℝ) : ℂ :=
  ∑ c ∈ copLe Y, pairCoef χ u c.1 *
    (gwM ((1 / 2 : ℝ) : ℂ) * (((N / xc c : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
      (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2)

/-- A `(t₁, t₂)`-piece of the tail. -/
noncomputable def tailPiece (q M : ℕ) [NeZero M] (hqM : q ∣ M) (ξ : DirichletCharacter ℂ q)
    (u N' ε Ys : ℝ) : ℂ :=
  ∑' c : CopPair, (if c ∈ copLe Ys then 0 else
    pairCoef (DirichletCharacter.changeLevel hqM ξ) u c.1 * dualW q M ξ u N' (-ε) (xc c))

/-- The tail of a pair kernel. -/
noncomputable def tailPair (q M : ℕ) [NeZero M] (hqM : q ∣ M) (ξ : DirichletCharacter ℂ q)
    (u N ε : ℝ) (Ys : Finset ℕ → Finset ℕ → ℝ) : ℂ :=
  ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
    mobCoef ξ u t₁ t₂ * tailPiece q M hqM ξ u (gN N t₁ t₂) ε (Ys t₁ t₂)

/-- The split, with the pieces named. -/
theorem pairKernel_split' {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M)
    {ξ : DirichletCharacter ℂ q} (hp : ξ.IsPrimitive) (he : ξ.Even) (h1 : ξ ≠ 1) (u : ℝ)
    {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {Y : ℝ}
    (Ys : Finset ℕ → Finset ℕ → ℝ) (hY : ∀ t₁ t₂, Ys t₁ t₂ ≤ Y) :
    pairKernel (DirichletCharacter.changeLevel hqM ξ) u N =
      mainPair (DirichletCharacter.changeLevel hqM ξ) u N Y +
      ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
        (-e1Line q M hqM ξ u (gN N t₁ t₂) t₁ t₂ (copLe Y \ copLe (Ys t₁ t₂)) +
          e2Line q M hqM ξ u (gN N t₁ t₂) ε t₁ t₂ (copLe (Ys t₁ t₂))) +
      tailPair q M hqM ξ u N ε Ys := by
  rw [pairKernel_split hqM hp he h1 u hN hε hε2 Ys hY]
  unfold mainPair tailPair tailPiece e1Line e2Line
  rw [add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t₁ _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t₂ _ ↦ ?_
  ring

theorem continuous_tailPair {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M)
    {ξ : DirichletCharacter ℂ q} (hp : ξ.IsPrimitive) (he : ξ.Even) (h1 : ξ ≠ 1)
    {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {Y : ℝ}
    (Ys : Finset ℕ → Finset ℕ → ℝ) (hY : ∀ t₁ t₂, Ys t₁ t₂ ≤ Y) :
    Continuous fun u ↦ tailPair q M hqM ξ u N ε Ys := by
  have e : ∀ u, tailPair q M hqM ξ u N ε Ys =
      pairKernel (DirichletCharacter.changeLevel hqM ξ) u N -
        mainPair (DirichletCharacter.changeLevel hqM ξ) u N Y -
        ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
          (-e1Line q M hqM ξ u (gN N t₁ t₂) t₁ t₂ (copLe Y \ copLe (Ys t₁ t₂)) +
            e2Line q M hqM ξ u (gN N t₁ t₂) ε t₁ t₂ (copLe (Ys t₁ t₂))) := fun u ↦ by
    rw [pairKernel_split' hqM hp he h1 u hN hε hε2 Ys hY]; ring
  simp only [e]
  refine ((continuous_pairKernel _ hN).sub ?_).sub ?_
  · unfold mainPair
    exact continuous_finsetSum _ fun c _ ↦ (continuous_pairCoef _ c.1).mul continuous_const
  · refine continuous_finsetSum _ fun t₁ h₁ ↦ continuous_finsetSum _ fun t₂ h₂ ↦ ?_
    have h₁' := mem_powerset.1 h₁
    have h₂' := mem_powerset.1 h₂
    exact (continuous_e1Line hqM ξ _ h₁' h₂' _).neg.add
      (continuous_e2Line hqM ξ (gN_pos hN h₁' h₂') hε hε2 h₁' h₂' _)

/-! ### The size of a tail piece -/

/-- `Z = Σ_c x_c^{-3/2}`. -/
theorem summable_xc_rpow : Summable fun c : CopPair ↦ ((xc c : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hb : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))
  have h2 : Summable fun i : ℕ × ℕ ↦
      (((i.1 + 1 : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) * (((i.2 + 1 : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) :=
    hb.mul_of_nonneg hb (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have h3 := h2.comp_injective (Subtype.val_injective (p := fun i : ℕ × ℕ ↦
    Nat.Coprime (i.1 + 1) (i.2 + 1)))
  refine h3.congr fun c ↦ ?_
  simp only [Function.comp, xc]
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity)]

/-- `Z = Σ_c x_c^{-3/2}`. -/
noncomputable def zXc : ℝ := ∑' c : CopPair, ((xc c : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))

theorem zXc_nonneg : 0 ≤ zXc := tsum_nonneg fun _ ↦ by positivity

/-- **The size of a tail piece.** -/
theorem norm_tailPiece_le (A : ℕ) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M) (ξ : DirichletCharacter ℂ q)
      (u N' ε Ys : ℝ), 0 < N' → 0 < ε → ε < 1 / 2 → 0 < Ys →
      ‖tailPiece q M hqM ξ u N' ε Ys‖ ≤ K * 4 ^ M.primeFactors.card * N' ^ (-(A : ℝ)) *
        (q : ℝ) ^ (1 + 2 * A) * (1 + |u|) ^ (1 + 2 * A) * Ys ^ (-((A : ℝ) - 1 / 2)) := by
  obtain ⟨K, hK, hb⟩ := dual_tail0 A hA
  refine ⟨1 / (2 * Real.pi) * K * zXc, by have := zXc_nonneg; positivity, ?_⟩
  intro q M _ _ hqM ξ u N' ε Ys hN hε hε2 hY
  set B := K * 4 ^ M.primeFactors.card * N' ^ (-(A : ℝ)) * (q : ℝ) ^ (1 + 2 * A) *
    (1 + |u|) ^ (1 + 2 * A) with hB
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ c : CopPair, ‖(if c ∈ copLe Ys then 0 else
      pairCoef (DirichletCharacter.changeLevel hqM ξ) u c.1 * dualW q M ξ u N' (-ε) (xc c))‖ ≤
      1 / (2 * Real.pi) * B * Ys ^ (-((A : ℝ) - 1 / 2)) * ((xc c : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro c
    split_ifs with hc
    · rw [norm_zero]; positivity
    · have hx : Ys < (xc c : ℝ) := lt_of_not_ge fun h ↦ hc (mem_copLe.2 h)
      have hx0 : (0 : ℝ) < xc c := hY.trans hx
      rw [norm_mul]
      have hW : ‖dualW q M ξ u N' (-ε) (xc c)‖ ≤ 1 / (2 * Real.pi) * (B * ((xc c : ℕ) : ℝ) ^ (-(1 + A : ℝ))) := by
        unfold dualW
        rw [norm_mul]
        have hπ : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
          rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos]
        rw [hπ]
        exact mul_le_mul_of_nonneg_left (hb ξ u N' ε (xc c) hN hε hε2 (xc_pos c)) (by positivity)
      have hsplit : ((xc c : ℕ) : ℝ) ^ (-(1 + A : ℝ)) ≤
          Ys ^ (-((A : ℝ) - 1 / 2)) * ((xc c : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have e : ((xc c : ℕ) : ℝ) ^ (-(1 + A : ℝ)) =
            ((xc c : ℕ) : ℝ) ^ (-((A : ℝ) - 1 / 2)) * ((xc c : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
        rw [e]
        have hz : -((A : ℝ) - 1 / 2) ≤ 0 := by
          have : (1 : ℝ) ≤ A := by exact_mod_cast hA
          linarith
        have := Real.rpow_le_rpow_of_nonpos hY hx.le hz
        gcongr
      calc ‖pairCoef (DirichletCharacter.changeLevel hqM ξ) u c.1‖ *
            ‖dualW q M ξ u N' (-ε) (xc c)‖
          ≤ 1 * (1 / (2 * Real.pi) * (B * (Ys ^ (-((A : ℝ) - 1 / 2)) *
              ((xc c : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))))) := by
            gcongr
            · exact norm_pairCoef_le _ _ _
            · exact hW.trans (by gcongr)
        _ = _ := by ring
  have hs : Summable fun c : CopPair ↦
      1 / (2 * Real.pi) * B * Ys ^ (-((A : ℝ) - 1 / 2)) * ((xc c : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    summable_xc_rpow.mul_left _
  unfold tailPiece
  refine (norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans ?_
  refine (Summable.tsum_le_tsum hterm (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) hs).trans
    (le_of_eq ?_)
  rw [tsum_mul_left]
  unfold zXc
  simp only [hB]
  ring

end Young.Hybrid
