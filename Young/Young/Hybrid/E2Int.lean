/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SepE2

/-!
# The shifted-line term as an integral over `y` (Theorem 1.5, stage E2)

`e2Line` is the `(t₁, t₂)`-piece of the pair-kernel split on the line `Re s = 1 - ε`; it is the
integral over `y` of `w̃(s) D₀(s) c(t₁, t₂) Σ_c pairCoef x_c^{-(1-s)} / 2π` (`e2Line_eq_integral`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

/-- The `(s₁, s₂)`-piece of the shifted-line term of a pair kernel, over `c ∈ C`. -/
noncomputable def e2Line (q M : ℕ) [NeZero M] (hqM : q ∣ M) (ξ : DirichletCharacter ℂ q) (u N' ε : ℝ)
    (s₁ s₂ : Finset ℕ) (C : Finset CopPair) : ℂ :=
  mobCoef ξ u s₁ s₂ * ∑ c ∈ C, pairCoef (DirichletCharacter.changeLevel hqM ξ) u c.1 *
    dualW q M ξ u N' (1 - ε) (xc c)

/-- The integrand of `e2Line`. -/
noncomputable def e2Int (q M : ℕ) [NeZero M] (hqM : q ∣ M) (ξ : DirichletCharacter ℂ q) (u N' ε : ℝ)
    (s₁ s₂ : Finset ℕ) (C : Finset CopPair) (y : ℝ) : ℂ :=
  1 / (2 * Real.pi) * gwM (lineS ε y) * (dualFac0 q M ξ u N' (lineS ε y) * mobCoef ξ u s₁ s₂ *
    ∑ c ∈ C, pairCoef (DirichletCharacter.changeLevel hqM ξ) u c.1 *
      ((xc c : ℕ) : ℂ) ^ (-(1 - lineS ε y)))

theorem norm_natCast_cpow_line_le {x : ℕ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ‖((x : ℕ) : ℂ) ^ (-(1 - lineS ε y))‖ ≤ 1 := by
  rw [norm_natCast_cpow_of_pos hx]
  refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hx) ?_
  simp [lineS]; linarith

theorem integrable_dualW_line {q M : ℕ} [NeZero q] [NeZero M] (ξ : DirichletCharacter ℂ q)
    (u : ℝ) {N' : ℝ} (hN : 0 < N') {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {x : ℕ} (hx : 0 < x) :
    Integrable fun y : ℝ ↦ gwM (lineS ε y) *
      (dualFac0 q M ξ u N' (lineS ε y) * (x : ℂ) ^ (-(1 - lineS ε y))) := by
  obtain ⟨C, hC, hb⟩ := norm_dualFac0_one_sub_le (M := M) ξ hε hε2
  have hx0 : (x : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hx.ne'
  set g : ℝ → ℂ := fun y ↦ dualFac0 q M ξ u N' (lineS ε y) * (x : ℂ) ^ (-(1 - lineS ε y)) with hg
  have hcont : Continuous fun y : ℝ ↦ dualFac0 q M ξ u N' (lineS ε y) :=
    (Continuous.comp (g := fun p : ℝ × ℝ ↦ dualFac0 q M ξ p.2 N' (lineS ε p.1))
      (continuous_dualFac0_joint (M := M) ξ hN hε hε2)
      (Continuous.prodMk continuous_id continuous_const : Continuous fun y : ℝ ↦ (y, u)) :)
  have hgc : Continuous g :=
    hcont.mul (Continuous.const_cpow (by unfold lineS; fun_prop) (Or.inl hx0))
  have hgb : ∀ y, ‖g y‖ ≤ C * N' ^ (1 - ε) * (q : ℝ) ^ (2 * ε - 1) * (1 + |y|) ^ 3 := by
    intro y
    simp only [hg]
    rw [norm_mul]
    calc ‖dualFac0 q M ξ u N' (lineS ε y)‖ * ‖(x : ℂ) ^ (-(1 - lineS ε y))‖
        ≤ (C * N' ^ (1 - ε) * (q : ℝ) ^ (2 * ε - 1) * (1 + |y|) ^ 3) * 1 :=
          mul_le_mul (hb u N' y hN) (norm_natCast_cpow_line_le hx hε y) (norm_nonneg _)
            (by positivity)
      _ = _ := mul_one _
  exact integrable_gwM_mul (σ := 1 - ε) hgc hgb

/-- **`e2Line` as an integral over `y`.** -/
theorem e2Line_eq_integral {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M)
    (ξ : DirichletCharacter ℂ q) (u : ℝ) {N' : ℝ} (hN : 0 < N') {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (s₁ s₂ : Finset ℕ) (C : Finset CopPair) :
    e2Line q M hqM ξ u N' ε s₁ s₂ C = ∫ y, e2Int q M hqM ξ u N' ε s₁ s₂ C y := by
  unfold e2Line e2Int dualW
  have hl : ∀ y : ℝ, (((1 - ε : ℝ) : ℂ) + y * I) = lineS ε y := fun _ ↦ rfl
  simp only [hl]
  have hi : ∀ c ∈ C, Integrable fun y : ℝ ↦
      pairCoef (DirichletCharacter.changeLevel hqM ξ) u c.1 * (1 / (2 * Real.pi) *
        (gwM (lineS ε y) * (dualFac0 q M ξ u N' (lineS ε y) *
          ((xc c : ℕ) : ℂ) ^ (-(1 - lineS ε y))))) := fun c _ ↦
    ((integrable_dualW_line ξ u hN hε hε2 (xc_pos c)).const_mul _).const_mul _
  rw [sum_congr rfl fun c _ ↦ by rw [← integral_const_mul, ← integral_const_mul],
    ← integral_finsetSum _ hi, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  ring

end Young.Hybrid
