/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.DualTail

/-!
# The split of an off-diagonal pair kernel (Theorem 1.5, stage E)

Combining the dual expansion, the Möbius expansion of the Euler factors and the shift past
`s = 1/2`, an off-diagonal pair kernel is the elementary polar term plus three error pieces
(`pairKernel_split`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

theorem continuous_dualFac0_line {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
    (u : ℝ) {N : ℝ} (hN : 0 < N) {σ : ℝ} (hσ : σ < 1 / 2) :
    Continuous fun t : ℝ ↦ dualFac0 q M χs u N ((σ : ℂ) + t * I) := by
  unfold dualFac0
  have hN0 : (N : ℂ) ≠ 0 := ofReal_ne_zero.2 hN.ne'
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have c1 : Continuous fun t : ℝ ↦ (N : ℂ) ^ ((σ : ℂ) + t * I) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hN0)
  have c2 : Continuous fun t : ℝ ↦ (q : ℂ) ^ (1 - 2 * ((σ : ℂ) + t * I)) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hq0)
  have c3 := continuous_gammaFac_dual (σ := σ) (by linarith) u
  have c4 : Continuous fun t : ℝ ↦
      DirichletCharacter.LFunctionTrivChar M (2 * (1 - ((σ : ℂ) + t * I))) := by
    rw [continuous_iff_continuousAt]
    intro t
    refine ((DirichletCharacter.differentiableAt_LFunction _ _ (Or.inl fun h ↦ ?_)).continuousAt).comp
      (f := fun t : ℝ ↦ 2 * (1 - ((σ : ℂ) + t * I))) (by fun_prop)
    have := congrArg Complex.re h
    simp at this
    linarith
  refine Continuous.div ((c1.mul (c2.mul c3)).mul c4)
    ((continuous_eulerFac_comp M χs (by fun_prop)).mul
      (continuous_eulerFac_comp M χs⁻¹ (by fun_prop))) fun t ↦ mul_ne_zero ?_ ?_
  · exact eulerFac_ne_zero M χs (by simp; linarith)
  · exact eulerFac_ne_zero M χs⁻¹ (by simp; linarith)

theorem norm_dualFac0_line_le {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u N ε t : ℝ), 0 < N → 0 < ε → ε ≤ 1 / 2 →
      ‖dualFac0 q M χs u N (((-ε : ℝ) : ℂ) + t * I)‖ ≤
        C * N ^ (-ε) * (q : ℝ) ^ (1 + 2 * ε) * (1 + |u|) ^ 2 * (1 + |t|) ^ 2 := by
  obtain ⟨Cg, hCg, hg⟩ := norm_gammaFac_dual_le
  refine ⟨4 ^ #M.primeFactors * Cg * zeta2, by have := zeta2_nonneg; positivity,
    fun u N ε t hN hε hε2 ↦ ?_⟩
  set s : ℂ := ((-ε : ℝ) : ℂ) + t * I
  have hsre : s.re = -ε := by simp [s]
  rw [dualFac0_eq]
  unfold dualFacH
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have a1 : ‖(N : ℂ) ^ s‖ = N ^ (-ε) := by
    rw [norm_cpow_eq_rpow_re_of_pos hN, hsre]
  have a2 : ‖H0 M χs u s‖ ≤ 4 ^ #M.primeFactors := norm_H0_le_one M χs u (by rw [hsre]; linarith)
  have a3 : ‖(q : ℂ) ^ (1 - 2 * s)‖ = (q : ℝ) ^ (1 + 2 * ε) := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne q))]
    congr 1
    simp [s]
  have a4 := hg (-ε) t u (by linarith) (by linarith)
  have hP : 1 ≤ (1 + |t|) * (1 + |u|) := by
    nlinarith [abs_nonneg t, abs_nonneg u]
  have a4' : ‖gammaFac (1 - s) u‖ ≤ Cg * ((1 + |t|) * (1 + |u|)) ^ 2 := by
    refine a4.trans (mul_le_mul_of_nonneg_left ?_ hCg)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hP (by push_cast; linarith)
  have a5 : ‖DirichletCharacter.LFunctionTrivChar M (2 * (1 - s))‖ ≤ zeta2 :=
    norm_LFunctionTrivChar_two_le M (by simp [s]; linarith)
  rw [a1, a3]
  calc N ^ (-ε) * ‖H0 M χs u s‖ * ((q : ℝ) ^ (1 + 2 * ε) * ‖gammaFac (1 - s) u‖) *
        ‖DirichletCharacter.LFunctionTrivChar M (2 * (1 - s))‖
      ≤ N ^ (-ε) * 4 ^ #M.primeFactors * ((q : ℝ) ^ (1 + 2 * ε) *
          (Cg * ((1 + |t|) * (1 + |u|)) ^ 2)) * zeta2 := by
        gcongr
    _ = _ := by ring

theorem integrable_dual0_term {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
    (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {x : ℕ} (hx : 0 < x) :
    Integrable fun t : ℝ ↦ gwM (((-ε : ℝ) : ℂ) + t * I) *
      (dualFac0 q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
        (x : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I)))) := by
  obtain ⟨C, hC, hb⟩ := norm_dualFac0_line_le (M := M) χs
  have hx0 : (x : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hx.ne'
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  refine integrable_gwM_mul ((continuous_dualFac0_line χs u hN (by linarith)).mul
    (Continuous.const_cpow (by fun_prop) (Or.inl hx0)))
    (K := C * N ^ (-ε) * (q : ℝ) ^ (1 + 2 * ε) * (1 + |u|) ^ 2) (A := 2) fun t ↦ ?_
  rw [norm_mul, norm_natCast_cpow_of_pos hx]
  have h1 : (x : ℝ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by simp; linarith)
  calc ‖dualFac0 q M χs u N (((-ε : ℝ) : ℂ) + t * I)‖ *
        (x : ℝ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))).re
      ≤ (C * N ^ (-ε) * (q : ℝ) ^ (1 + 2 * ε) * (1 + |u|) ^ 2 * (1 + |t|) ^ 2) * 1 :=
        mul_le_mul (hb u N ε t hN hε hε2) h1 (by positivity) (by positivity)
    _ = _ := by ring

/-! ### The dual weights -/

/-- `x_c = ab` for `c = (a - 1, b - 1)`. -/
def xc (c : CopPair) : ℕ := (c.1.1 + 1) * (c.1.2 + 1)

theorem xc_pos (c : CopPair) : 0 < xc c := by unfold xc; positivity

/-- The dual weight on `Re s = σ`: `W_σ(x) = (1/2π) ∫ w̃(s) D₀(s) x^{s-1} dt`. -/
noncomputable def dualW (q M : ℕ) [NeZero M] (χs : DirichletCharacter ℂ q) (u N σ : ℝ) (x : ℕ) : ℂ :=
  1 / (2 * Real.pi) * ∫ t : ℝ, gwM ((σ : ℂ) + t * I) *
    (dualFac0 q M χs u N ((σ : ℂ) + t * I) * (x : ℂ) ^ (-(1 - ((σ : ℂ) + t * I))))

/-- The polar term `w̃(1/2) (N/x)^{1/2} H₀(1/2) ∏_{p | M} (1 - 1/p) / 2`. -/
noncomputable def polar0 {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (u N : ℝ) (x : ℕ) : ℂ :=
  gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
    H0 M χs u (1 / 2) * (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2

theorem dualW_shift {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q) (u : ℝ) {N : ℝ}
    (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {x : ℕ} (hx : 0 < x) :
    dualW q M χs u N (-ε) x = polar0 M χs u N x + dualW q M χs u N (1 - ε) x := by
  unfold dualW polar0
  rw [dual_shift0 χs u hN hε hε2 hx, mul_add]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem norm_dualW_le {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q) (u : ℝ)
    {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ x : ℕ, 0 < x →
      ‖dualW q M χs u N (-ε) x‖ ≤ J * (x : ℝ) ^ (-(1 + ε)) := by
  have hi := (integrable_dual0_term χs u hN hε hε2 (M := M) (x := 1) one_pos).norm
  set J₀ := ∫ t : ℝ, ‖gwM (((-ε : ℝ) : ℂ) + t * I) *
      (dualFac0 q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
        ((1 : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))‖
  refine ⟨1 / (2 * Real.pi) * J₀, by
    have : 0 ≤ J₀ := integral_nonneg fun _ ↦ norm_nonneg _
    positivity, fun x hx ↦ ?_⟩
  unfold dualW
  rw [norm_mul, mul_assoc]
  have hπ : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hπ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const _) (Filter.Eventually.of_forall fun t ↦ ?_)
  apply le_of_eq
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Nat.cast_one, one_cpow, norm_one, mul_one,
    norm_natCast_cpow_of_pos hx]
  have hre : (-(1 - (((-ε : ℝ) : ℂ) + t * I))).re = -(1 + ε) := by simp; ring
  rw [hre]
  ring

/-! ### Splitting a `tsum` along a finite set -/

theorem tsum_split_finset {ι : Type*} [DecidableEq ι] {f : ι → ℂ} (hf : Summable f) (S : Finset ι) :
    ∑' c, f c = ∑ c ∈ S, f c + ∑' c, (if c ∈ S then 0 else f c) := by
  have h1 : Summable fun c ↦ if c ∈ S then f c else 0 :=
    summable_of_ne_finset_zero (s := S) fun c hc ↦ if_neg hc
  have h2 : Summable fun c ↦ if c ∈ S then 0 else f c :=
    (hf.sub h1).congr fun c ↦ by split_ifs <;> simp
  calc ∑' c, f c = ∑' c, ((if c ∈ S then f c else 0) + (if c ∈ S then 0 else f c)) :=
        tsum_congr fun c ↦ by split_ifs <;> simp
    _ = ∑' c, (if c ∈ S then f c else 0) + ∑' c, (if c ∈ S then 0 else f c) := h1.tsum_add h2
    _ = _ := by rw [tsum_eq_sum (s := S) (fun c hc ↦ if_neg hc), sum_ite_mem, inter_self]

/-- `N_g = N / (g₁ g₂)`. -/
noncomputable def gN (N : ℝ) (t₁ t₂ : Finset ℕ) : ℝ := N / (primeProd t₁ * primeProd t₂ : ℕ)

theorem gN_pos {N : ℝ} (hN : 0 < N) {M : ℕ} {t₁ t₂ : Finset ℕ} (h₁ : t₁ ⊆ M.primeFactors)
    (h₂ : t₂ ⊆ M.primeFactors) : 0 < gN N t₁ t₂ := by
  unfold gN
  have := primeProd_pos h₁; have := primeProd_pos h₂
  positivity

theorem summable_pairCoef_dualW {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
    {χ : DirichletCharacter ℂ M} (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (a : ℂ) :
    Summable fun c : CopPair ↦ pairCoef χ u c.1 * (a * dualW q M χs u N (-ε) (xc c)) := by
  obtain ⟨J, hJ, hb⟩ := norm_dualW_le χs u hN hε hε2 (M := M)
  have hs := summable_norm_pairCoef_cop χ u (w := ((1 + ε : ℝ) : ℂ)) (by simp; linarith)
  refine Summable.of_norm_bounded (g := fun c : CopPair ↦ ‖a‖ * J *
    ‖pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-((1 + ε : ℝ) : ℂ))‖)
    (hs.mul_left _) fun c ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow_of_pos (by positivity)]
  have h := hb (xc c) (xc_pos c)
  have e : (-((1 + ε : ℝ) : ℂ)).re = -(1 + ε) := by simp
  rw [e]
  unfold xc at h
  calc ‖pairCoef χ u c.1‖ * (‖a‖ * ‖dualW q M χs u N (-ε) (xc c)‖)
      ≤ ‖pairCoef χ u c.1‖ * (‖a‖ * (J * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℝ) ^ (-(1 + ε)))) := by
        gcongr; exact h
    _ = _ := by ring

/-- **The off-diagonal pair kernel as a sum over the Möbius pieces.** -/
theorem pairKernel_mob {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M) {χs : DirichletCharacter ℂ q}
    (hp : χs.IsPrimitive) (he : χs.Even) (h1 : χs ≠ 1) (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    pairKernel (DirichletCharacter.changeLevel hqM χs) u N =
      ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset, mobCoef χs u t₁ t₂ *
        ∑' c : CopPair, pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
          dualW q M χs u (gN N t₁ t₂) (-ε) (xc c) := by
  set χ := DirichletCharacter.changeLevel hqM χs
  rw [dual_expand hqM hp he h1 u hN hε hε2]
  have hV : ∀ c : CopPair, (1 / (2 * Real.pi) * ∫ t : ℝ, gwM (((-ε : ℝ) : ℂ) + t * I) *
      (dualFac q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
        (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) =
      ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
        mobCoef χs u t₁ t₂ * dualW q M χs u (gN N t₁ t₂) (-ε) (xc c) := by
    intro c
    have hpt : ∀ t : ℝ, gwM (((-ε : ℝ) : ℂ) + t * I) *
        (dualFac q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
          (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I)))) =
        ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
          mobCoef χs u t₁ t₂ * (gwM (((-ε : ℝ) : ℂ) + t * I) *
            (dualFac0 q M χs u (gN N t₁ t₂) (((-ε : ℝ) : ℂ) + t * I) *
              ((xc c : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) := by
      intro t
      rw [dualFac_expand χs u hN (by simp; linarith), sum_mul, mul_sum]
      refine sum_congr rfl fun t₁ _ ↦ ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun t₂ _ ↦ ?_
      unfold gN xc
      ring
    simp only [hpt]
    have hint : ∀ t₁ ∈ M.primeFactors.powerset, ∀ t₂ ∈ M.primeFactors.powerset,
        Integrable fun t : ℝ ↦ mobCoef χs u t₁ t₂ * (gwM (((-ε : ℝ) : ℂ) + t * I) *
          (dualFac0 q M χs u (gN N t₁ t₂) (((-ε : ℝ) : ℂ) + t * I) *
            ((xc c : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) := fun t₁ h₁ t₂ h₂ ↦
      (integrable_dual0_term χs u (gN_pos hN (mem_powerset.1 h₁) (mem_powerset.1 h₂)) hε hε2
        (xc_pos c)).const_mul _
    rw [integral_finsetSum _ fun t₁ h₁ ↦ integrable_finsetSum _ fun t₂ h₂ ↦ hint t₁ h₁ t₂ h₂,
      mul_sum]
    refine sum_congr rfl fun t₁ h₁ ↦ ?_
    rw [integral_finsetSum _ fun t₂ h₂ ↦ hint t₁ h₁ t₂ h₂, mul_sum]
    refine sum_congr rfl fun t₂ _ ↦ ?_
    rw [integral_const_mul]
    unfold dualW
    push_cast
    ring
  simp only [hV, mul_sum]
  rw [Summable.tsum_finsetSum fun t₁ _ ↦ summable_sum fun t₂ _ ↦
    summable_pairCoef_dualW χs u (gN_pos hN (mem_powerset.1 ‹_›) (mem_powerset.1 ‹_›)) hε hε2 _]
  refine sum_congr rfl fun t₁ h₁ ↦ ?_
  rw [Summable.tsum_finsetSum fun t₂ h₂ ↦
    summable_pairCoef_dualW χs u (gN_pos hN (mem_powerset.1 h₁) (mem_powerset.1 h₂)) hε hε2 _]
  refine sum_congr rfl fun t₂ _ ↦ ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun c ↦ by ring

/-! ### Truncation -/

/-- The coprime pairs with `ab ≤ Y`. -/
noncomputable def copLe (Y : ℝ) : Finset CopPair :=
  ((range (⌊Y⌋₊ + 1) ×ˢ range (⌊Y⌋₊ + 1)).subtype
    (fun i : ℕ × ℕ ↦ Nat.Coprime (i.1 + 1) (i.2 + 1))).filter fun c ↦ (xc c : ℝ) ≤ Y

theorem mem_copLe {Y : ℝ} {c : CopPair} : c ∈ copLe Y ↔ (xc c : ℝ) ≤ Y := by
  unfold copLe
  rw [mem_filter, mem_subtype, mem_product, mem_range, mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro h
    have hY : 0 ≤ Y := le_trans (Nat.cast_nonneg _) h
    have h1 : c.1.1 + 1 ≤ xc c := by unfold xc; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h2 : c.1.2 + 1 ≤ xc c := by unfold xc; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hx : xc c ≤ ⌊Y⌋₊ := Nat.le_floor h
    exact ⟨⟨by omega, by omega⟩, h⟩

theorem copLe_mono {Y Y' : ℝ} (h : Y' ≤ Y) : copLe Y' ⊆ copLe Y := fun c hc ↦
  mem_copLe.2 ((mem_copLe.1 hc).trans h)

/-- **The truncated split of one Möbius piece.** -/
theorem piece_split {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
    (χ : DirichletCharacter ℂ M) (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) {Y Ys : ℝ} (hY : Ys ≤ Y) :
    ∑' c : CopPair, pairCoef χ u c.1 * dualW q M χs u N (-ε) (xc c) =
      ∑ c ∈ copLe Y, pairCoef χ u c.1 * polar0 M χs u N (xc c) -
        ∑ c ∈ copLe Y \ copLe Ys, pairCoef χ u c.1 * polar0 M χs u N (xc c) +
        ∑ c ∈ copLe Ys, pairCoef χ u c.1 * dualW q M χs u N (1 - ε) (xc c) +
        ∑' c : CopPair, (if c ∈ copLe Ys then 0 else
          pairCoef χ u c.1 * dualW q M χs u N (-ε) (xc c)) := by
  have hs := (summable_pairCoef_dualW χs (χ := χ) u hN hε hε2.le 1).congr fun c ↦ by
    rw [one_mul]
  rw [tsum_split_finset hs (copLe Ys)]
  congr 1
  have h1 : ∑ c ∈ copLe Ys, pairCoef χ u c.1 * dualW q M χs u N (-ε) (xc c) =
      ∑ c ∈ copLe Ys, pairCoef χ u c.1 * polar0 M χs u N (xc c) +
        ∑ c ∈ copLe Ys, pairCoef χ u c.1 * dualW q M χs u N (1 - ε) (xc c) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [dualW_shift χs u hN hε hε2 (xc_pos c)]
    ring
  have h2 := sum_sdiff (f := fun c ↦ pairCoef χ u c.1 * polar0 M χs u N (xc c)) (copLe_mono hY)
  rw [h1, ← h2]
  ring

/-- **The polar terms recombine**: `Σ_{t₁,t₂} c(t₁,t₂) P(N/(g₁g₂), x) = w̃(1/2) (N/x)^{1/2} ∏ (1 - 1/p)/2`. -/
theorem sum_mob_polar0 {q M : ℕ} (χs : DirichletCharacter ℂ q) (u : ℝ) {N : ℝ} (hN : 0 < N)
    {x : ℕ} (hx : 0 < x) :
    ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
        mobCoef χs u t₁ t₂ * polar0 M χs u (gN N t₁ t₂) x =
      gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
        (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2 := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have key : ∀ t₁ ∈ M.primeFactors.powerset, ∀ t₂ ∈ M.primeFactors.powerset,
      mobCoef χs u t₁ t₂ * polar0 M χs u (gN N t₁ t₂) x =
        ((∏ p ∈ t₁, -χs p) * ((primeProd t₁ : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) - (u : ℂ) * I))) *
          ((∏ p ∈ t₂, -χs⁻¹ p) * ((primeProd t₂ : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + (u : ℂ) * I))) *
          (gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
            H0 M χs u (1 / 2) * (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) := by
    intro t₁ h₁ t₂ h₂
    have g1 := primeProd_pos (mem_powerset.1 h₁)
    have g2 := primeProd_pos (mem_powerset.1 h₂)
    have hg1 : ((primeProd t₁ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 g1.ne'
    have hg2 : ((primeProd t₂ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 g2.ne'
    have hsplit : (((gN N t₁ t₂ / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) =
        (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
          (((primeProd t₁ : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)) * ((primeProd t₂ : ℕ) : ℂ) ^ (-(1 / 2 : ℂ))) := by
      have e : gN N t₁ t₂ / x = (N / x) / ((primeProd t₁ * primeProd t₂ : ℕ) : ℝ) := by
        unfold gN; ring
      rw [e, ofReal_div, div_cpow_ofReal_nonneg (by positivity) (by positivity), ofReal_natCast,
        ← natMul_cpow, div_eq_mul_inv, ← cpow_neg]
      push_cast
      ring_nf
    unfold mobCoef polar0
    rw [hsplit]
    have c1 : ((primeProd t₁ : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) - (u : ℂ) * I)) =
        ((primeProd t₁ : ℕ) : ℂ) ^ ((u : ℂ) * I) * ((primeProd t₁ : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [← cpow_add _ _ hg1]; ring_nf
    have c2 : ((primeProd t₂ : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + (u : ℂ) * I)) =
        ((primeProd t₂ : ℕ) : ℂ) ^ (-((u : ℂ) * I)) * ((primeProd t₂ : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [← cpow_add _ _ hg2]; ring_nf
    rw [c1, c2]
    ring
  rw [sum_congr rfl fun t₁ h₁ ↦ sum_congr rfl fun t₂ h₂ ↦ key t₁ h₁ t₂ h₂]
  simp only [← sum_mul]
  rw [← sum_mul_sum, ← eulerFac_expand, ← eulerFac_expand]
  have hE : eulerFac M χs (1 / 2 - (u : ℂ) * I) * eulerFac M χs⁻¹ (1 / 2 + (u : ℂ) * I) *
      H0 M χs u (1 / 2) = 1 := by
    unfold H0
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
    exact mul_inv_cancel₀ (mul_ne_zero (eulerFac_ne_zero M χs (by simp))
      (eulerFac_ne_zero M χs⁻¹ (by simp)))
  linear_combination (gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
    (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) * hE

/-- **The split of an off-diagonal pair kernel**: the elementary polar term over `ab ≤ Y`, plus,
for each Möbius piece `(t₁, t₂)` truncated at `Ys t₁ t₂ ≤ Y`, the polar terms between `Ys` and `Y`,
the shifted line `Re s = 1 - ε` and the tail. -/
theorem pairKernel_split {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M)
    {χs : DirichletCharacter ℂ q} (hp : χs.IsPrimitive) (he : χs.Even) (h1 : χs ≠ 1) (u : ℝ)
    {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {Y : ℝ}
    (Ys : Finset ℕ → Finset ℕ → ℝ) (hY : ∀ t₁ t₂, Ys t₁ t₂ ≤ Y) :
    pairKernel (DirichletCharacter.changeLevel hqM χs) u N =
      ∑ c ∈ copLe Y, pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
          (gwM ((1 / 2 : ℝ) : ℂ) * (((N / xc c : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
            (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) +
      ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset, mobCoef χs u t₁ t₂ *
        (-∑ c ∈ copLe Y \ copLe (Ys t₁ t₂), pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
            polar0 M χs u (gN N t₁ t₂) (xc c) +
          ∑ c ∈ copLe (Ys t₁ t₂), pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
            dualW q M χs u (gN N t₁ t₂) (1 - ε) (xc c) +
          ∑' c : CopPair, (if c ∈ copLe (Ys t₁ t₂) then 0 else
            pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
              dualW q M χs u (gN N t₁ t₂) (-ε) (xc c))) := by
  set χ := DirichletCharacter.changeLevel hqM χs
  rw [pairKernel_mob hqM hp he h1 u hN hε hε2.le]
  have hpc : ∀ t₁ ∈ M.primeFactors.powerset, ∀ t₂ ∈ M.primeFactors.powerset,
      mobCoef χs u t₁ t₂ * ∑' c : CopPair, pairCoef χ u c.1 *
          dualW q M χs u (gN N t₁ t₂) (-ε) (xc c) =
        ∑ c ∈ copLe Y, pairCoef χ u c.1 * (mobCoef χs u t₁ t₂ * polar0 M χs u (gN N t₁ t₂) (xc c)) +
        mobCoef χs u t₁ t₂ *
          (-∑ c ∈ copLe Y \ copLe (Ys t₁ t₂), pairCoef χ u c.1 * polar0 M χs u (gN N t₁ t₂) (xc c) +
            ∑ c ∈ copLe (Ys t₁ t₂), pairCoef χ u c.1 * dualW q M χs u (gN N t₁ t₂) (1 - ε) (xc c) +
            ∑' c : CopPair, (if c ∈ copLe (Ys t₁ t₂) then 0 else
              pairCoef χ u c.1 * dualW q M χs u (gN N t₁ t₂) (-ε) (xc c))) := by
    intro t₁ h₁ t₂ h₂
    rw [piece_split χs χ u (gN_pos hN (mem_powerset.1 h₁) (mem_powerset.1 h₂)) hε hε2 (hY t₁ t₂)]
    have : ∑ c ∈ copLe Y, pairCoef χ u c.1 * (mobCoef χs u t₁ t₂ * polar0 M χs u (gN N t₁ t₂) (xc c)) =
        mobCoef χs u t₁ t₂ * ∑ c ∈ copLe Y, pairCoef χ u c.1 * polar0 M χs u (gN N t₁ t₂) (xc c) := by
      rw [mul_sum]; exact sum_congr rfl fun c _ ↦ by ring
    rw [this]
    ring
  rw [sum_congr rfl fun t₁ h₁ ↦ sum_congr rfl fun t₂ h₂ ↦ hpc t₁ h₁ t₂ h₂]
  simp only [sum_add_distrib]
  congr 1
  have hr : ∀ c ∈ copLe Y, pairCoef χ u c.1 *
      (gwM ((1 / 2 : ℝ) : ℂ) * (((N / xc c : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
        (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) =
      ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
        pairCoef χ u c.1 * (mobCoef χs u t₁ t₂ * polar0 M χs u (gN N t₁ t₂) (xc c)) := by
    intro c _
    rw [← sum_mob_polar0 χs u hN (xc_pos c), mul_sum]
    exact sum_congr rfl fun t₁ _ ↦ by rw [mul_sum]
  rw [sum_congr rfl hr]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun t₁ _ ↦ by rw [sum_comm]

end Young.Hybrid
