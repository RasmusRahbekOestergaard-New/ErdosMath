/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.DualSum
import Young.Hybrid.GammaDeriv
import Young.Hybrid.GammaLarge

/-!
# The dual expansion of the pair kernel (Theorem 1.5, stage E)

For `χ` induced by a primitive even `χ* ≠ 1` mod `q`, shifting the pair kernel to `Re s = -ε`,
applying the functional equation and factoring the gcd gives
`K_χ(u) = Σ_{(a,b)=1} χ(a) \bar χ(b) (a/b)^{iu} (1/2π) ∫ w̃(s) D(s) (ab)^{s-1} dt`, `s = -ε + it`,
where `D(s) = N^s R(s,u) q^{1-2s} γ_{1-s}(u) L(2 - 2s, χ₀)` (`dual_expand`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

/-! ### The Euler factor ratio -/

theorem norm_eulerFac_le {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) {w : ℂ} (hw : -1 ≤ w.re) :
    ‖eulerFac M χs w‖ ≤ ∏ p ∈ M.primeFactors, (1 + (p : ℝ)) := by
  unfold eulerFac
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    fun p hp ↦ ?_)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_natCast_cpow_of_pos (by exact_mod_cast
    (Nat.prime_of_mem_primeFactors hp).pos), neg_re]
  have h1 : (p : ℝ) ^ (-w.re) ≤ (p : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  rw [Real.rpow_one] at h1
  have h2 := DirichletCharacter.norm_le_one χs p
  have h3 : 0 ≤ (p : ℝ) ^ (-w.re) := by positivity
  nlinarith [norm_nonneg (χs p)]

theorem norm_eulerFac_ge {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) {w : ℂ} (hw : 1 ≤ w.re) :
    (1 / 2 : ℝ) ^ #M.primeFactors ≤ ‖eulerFac M χs w‖ := by
  unfold eulerFac
  rw [norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hn : ‖χs p * (p : ℂ) ^ (-w)‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_natCast_cpow_of_pos (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hp).pos), neg_re]
    have h1 : (p : ℝ) ^ (-w.re) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
    calc ‖χs p‖ * (p : ℝ) ^ (-w.re) ≤ 1 * (p : ℝ) ^ (-w.re) :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)
      _ ≤ 1 / 2 := by linarith
  have := norm_sub_norm_le (1 : ℂ) (χs p * (p : ℂ) ^ (-w))
  rw [norm_one] at this
  linarith

theorem continuous_eulerFac_comp {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) {f : ℝ → ℂ}
    (hf : Continuous f) : Continuous fun t ↦ eulerFac M χs (f t) := by
  unfold eulerFac
  refine continuous_finsetProd _ fun p hp ↦ continuous_const.sub (continuous_const.mul ?_)
  exact hf.neg.const_cpow (Or.inl (Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hp).ne_zero))

/-- The ratio of Euler factors `R(s, u)`. -/
noncomputable def Rfac {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) (s : ℂ) (u : ℝ) : ℂ :=
  eulerFac M χs (s - (u : ℂ) * I) * eulerFac M χs⁻¹ (s + (u : ℂ) * I) /
    (eulerFac M χs (1 - s - (u : ℂ) * I) * eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I))

theorem norm_Rfac_le {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) {s : ℂ} (h1 : -1 ≤ s.re)
    (h2 : s.re ≤ 0) (u : ℝ) :
    ‖Rfac M χs s u‖ ≤ (∏ p ∈ M.primeFactors, (1 + (p : ℝ))) ^ 2 * 4 ^ #M.primeFactors := by
  unfold Rfac
  rw [norm_div, norm_mul, norm_mul]
  have a1 := norm_eulerFac_le M χs (w := s - (u : ℂ) * I) (by simpa using h1)
  have a2 := norm_eulerFac_le M χs⁻¹ (w := s + (u : ℂ) * I) (by simpa using h1)
  have b1 := norm_eulerFac_ge M χs (w := 1 - s - (u : ℂ) * I) (by simp; linarith)
  have b2 := norm_eulerFac_ge M χs⁻¹ (w := 1 - s + (u : ℂ) * I) (by simp; linarith)
  have hb : (1 / 4 : ℝ) ^ #M.primeFactors ≤ ‖eulerFac M χs (1 - s - (u : ℂ) * I)‖ *
      ‖eulerFac M χs⁻¹ (1 - s + (u : ℂ) * I)‖ := by
    calc (1 / 4 : ℝ) ^ #M.primeFactors = (1 / 2 : ℝ) ^ #M.primeFactors * (1 / 2) ^ #M.primeFactors := by
          rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul b1 b2 (by positivity) (norm_nonneg _)
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ #M.primeFactors := by positivity
  rw [div_le_iff₀ (hpos.trans_le hb)]
  calc ‖eulerFac M χs (s - (u : ℂ) * I)‖ * ‖eulerFac M χs⁻¹ (s + (u : ℂ) * I)‖
      ≤ (∏ p ∈ M.primeFactors, (1 + (p : ℝ))) * (∏ p ∈ M.primeFactors, (1 + (p : ℝ))) :=
        mul_le_mul a1 a2 (norm_nonneg _) (le_trans (norm_nonneg _) a1)
    _ = (∏ p ∈ M.primeFactors, (1 + (p : ℝ))) ^ 2 * 4 ^ #M.primeFactors *
          (1 / 4 : ℝ) ^ #M.primeFactors := by
        rw [mul_assoc, ← mul_pow]; norm_num; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-! ### `L(2 - 2s, χ₀)` and `γ_{1-s}` -/

/-- `Σ_{n ≥ 1} n^{-2}`. -/
noncomputable def zeta2 : ℝ := ∑' n : ℕ, ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹

theorem summable_inv_sq_succ : Summable fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv (p := 2).2 (by norm_num))
  exact h.congr fun n ↦ by push_cast; ring

theorem norm_copInd_term_le (M n : ℕ) {w : ℂ} (hw : 1 ≤ w.re) :
    ‖copInd M n * ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w)‖ ≤ ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
  have h1 : (1 : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) ^ 2 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos n)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  calc ‖copInd M n‖ * ((((n + 1 : ℕ) : ℝ)) ^ 2) ^ (-w.re)
      ≤ 1 * ((((n + 1 : ℕ) : ℝ)) ^ 2) ^ (-1 : ℝ) :=
        mul_le_mul (norm_copInd_le M n) (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
          (by positivity) (by norm_num)
    _ = _ := by rw [Real.rpow_neg_one, one_mul]

theorem norm_LFunctionTrivChar_two_le (M : ℕ) [NeZero M] {w : ℂ} (hw : 1 ≤ w.re) :
    ‖DirichletCharacter.LFunctionTrivChar M (2 * w)‖ ≤ zeta2 := by
  rw [← tsum_copInd M (by linarith)]
  have hs : Summable fun n : ℕ ↦ ‖copInd M n * ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w)‖ :=
    summable_inv_sq_succ.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ norm_copInd_term_le M n hw
  exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum (fun n ↦ norm_copInd_term_le M n hw)
    hs summable_inv_sq_succ)

theorem continuous_gammaFac_dual {σ : ℝ} (hσ : σ < 1) (u : ℝ) :
    Continuous fun t : ℝ ↦ gammaFac (1 - ((σ : ℂ) + t * I)) u := by
  unfold gammaFac
  simp only [div_eq_mul_inv, mul_inv]
  have hG : ∀ c : ℝ, Continuous fun t : ℝ ↦ Complex.Gammaℝ (1 - ((σ : ℂ) + t * I) + c * I) := by
    intro c
    rw [continuous_iff_continuousAt]
    intro t
    have hre : 0 < (1 - ((σ : ℂ) + t * I) + c * I).re := by simp; linarith
    exact (hasDerivAt_Gammaℝ hre).continuousAt.comp (f := fun t : ℝ ↦ 1 - ((σ : ℂ) + t * I) + c * I)
      (by fun_prop)
  have e : ∀ t : ℝ, 1 - ((σ : ℂ) + t * I) - (u : ℂ) * I =
      1 - ((σ : ℂ) + t * I) + ((-u : ℝ) : ℂ) * I := fun t ↦ by push_cast; ring
  simp only [e]
  have hi : ∀ f : ℝ → ℂ, Continuous f → Continuous fun t ↦ (Complex.Gammaℝ (f t))⁻¹ :=
    fun f hf ↦ Complex.differentiable_Gammaℝ_inv.continuous.comp hf
  exact ((hG u).mul (hG (-u))).mul ((hi _ (by fun_prop)).mul (hi _ (by fun_prop)))

theorem norm_gammaFac_dual_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t u : ℝ, -1 / 2 ≤ σ → σ ≤ 1 / 2 →
      ‖gammaFac (1 - ((σ : ℂ) + t * I)) u‖ ≤ C * ((1 + |t|) * (1 + |u|)) ^ (1 - 2 * σ) := by
  obtain ⟨C, hC, hb⟩ := norm_gammaFac_le_large (A := 3 / 2) (by norm_num)
  refine ⟨C, hC, fun σ t u h1 h2 ↦ ?_⟩
  have e : 1 - ((σ : ℂ) + t * I) = ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
  rw [e]
  have := hb (1 - σ) (-t) u (by linarith) (by linarith)
  rw [abs_neg] at this
  convert this using 2
  ring

theorem zeta2_nonneg : 0 ≤ zeta2 := tsum_nonneg fun _ ↦ by positivity

/-! ### The dual factor -/

/-- `D(s) = N^s R(s,u) q^{1-2s} γ_{1-s}(u) L(2 - 2s, χ₀)`. -/
noncomputable def dualFac (q M : ℕ) [NeZero M] (χs : DirichletCharacter ℂ q) (u N : ℝ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ s * Rfac M χs s u * ((q : ℂ) ^ (1 - 2 * s) * gammaFac (1 - s) u) *
    DirichletCharacter.LFunctionTrivChar M (2 * (1 - s))

theorem continuous_dualFac_line {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
    (u : ℝ) {N : ℝ} (hN : 0 < N) {σ : ℝ} (hσ : σ < 1 / 2) :
    Continuous fun t : ℝ ↦ dualFac q M χs u N ((σ : ℂ) + t * I) := by
  unfold dualFac Rfac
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
  have cR : Continuous fun t : ℝ ↦
      eulerFac M χs ((σ : ℂ) + t * I - (u : ℂ) * I) *
          eulerFac M χs⁻¹ ((σ : ℂ) + t * I + (u : ℂ) * I) /
        (eulerFac M χs (1 - ((σ : ℂ) + t * I) - (u : ℂ) * I) *
          eulerFac M χs⁻¹ (1 - ((σ : ℂ) + t * I) + (u : ℂ) * I)) := by
    refine Continuous.div ((continuous_eulerFac_comp M χs (by fun_prop)).mul
      (continuous_eulerFac_comp M χs⁻¹ (by fun_prop)))
      ((continuous_eulerFac_comp M χs (by fun_prop)).mul
      (continuous_eulerFac_comp M χs⁻¹ (by fun_prop))) fun t ↦ mul_ne_zero ?_ ?_
    · exact eulerFac_ne_zero M χs (by simp; linarith)
    · exact eulerFac_ne_zero M χs⁻¹ (by simp; linarith)
  exact ((c1.mul cR).mul (c2.mul c3)).mul c4

theorem norm_dualFac_line_le {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u N ε t : ℝ), 0 < N → 0 < ε → ε ≤ 1 / 2 →
      ‖dualFac q M χs u N (((-ε : ℝ) : ℂ) + t * I)‖ ≤
        C * N ^ (-ε) * (q : ℝ) ^ (1 + 2 * ε) * (1 + |u|) ^ 2 * (1 + |t|) ^ 2 := by
  obtain ⟨Cg, hCg, hg⟩ := norm_gammaFac_dual_le
  set BR := (∏ p ∈ M.primeFactors, (1 + (p : ℝ))) ^ 2 * 4 ^ #M.primeFactors
  have hBR : 0 ≤ BR := by positivity
  refine ⟨BR * Cg * zeta2, by have := zeta2_nonneg; positivity, fun u N ε t hN hε hε2 ↦ ?_⟩
  set s : ℂ := ((-ε : ℝ) : ℂ) + t * I
  have hsre : s.re = -ε := by simp [s]
  unfold dualFac
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have a1 : ‖(N : ℂ) ^ s‖ = N ^ (-ε) := by
    rw [norm_cpow_eq_rpow_re_of_pos hN, hsre]
  have a2 : ‖Rfac M χs s u‖ ≤ BR := norm_Rfac_le M χs (by rw [hsre]; linarith)
    (by rw [hsre]; linarith) u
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
  calc N ^ (-ε) * ‖Rfac M χs s u‖ * ((q : ℝ) ^ (1 + 2 * ε) * ‖gammaFac (1 - s) u‖) *
        ‖DirichletCharacter.LFunctionTrivChar M (2 * (1 - s))‖
      ≤ N ^ (-ε) * BR * ((q : ℝ) ^ (1 + 2 * ε) * (Cg * ((1 + |t|) * (1 + |u|)) ^ 2)) * zeta2 := by
        gcongr
    _ = _ := by ring

/-! ### The dual expansion -/

theorem norm_cop_cpow (c : CopPair) (z : ℂ) :
    ‖(((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ z‖ = (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℝ) ^ z.re :=
  norm_natCast_cpow_of_pos (by positivity) z

theorem integrable_dual_term {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
    (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (c : CopPair) :
    Integrable fun t : ℝ ↦ gwM (((-ε : ℝ) : ℂ) + t * I) *
      (dualFac q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
        (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I)))) := by
  obtain ⟨C, hC, hb⟩ := norm_dualFac_line_le (M := M) χs
  have hx0 : ((((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  have hx1 : (1 : ℝ) ≤ (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  refine integrable_gwM_mul ((continuous_dualFac_line χs u hN (by linarith)).mul
    (Continuous.const_cpow (by fun_prop) (Or.inl hx0)))
    (K := C * N ^ (-ε) * (q : ℝ) ^ (1 + 2 * ε) * (1 + |u|) ^ 2) (A := 2) fun t ↦ ?_
  rw [norm_mul, norm_cop_cpow]
  have h1 : (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℝ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by simp; linarith)
  calc ‖dualFac q M χs u N (((-ε : ℝ) : ℂ) + t * I)‖ *
        (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℝ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))).re
      ≤ (C * N ^ (-ε) * (q : ℝ) ^ (1 + 2 * ε) * (1 + |u|) ^ 2 * (1 + |t|) ^ 2) * 1 :=
        mul_le_mul (hb u N ε t hN hε hε2) h1 (by positivity) (by positivity)
    _ = _ := by ring

/-- **The dual expansion of the pair kernel** (off the diagonal). -/
theorem dual_expand {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M) {χs : DirichletCharacter ℂ q}
    (hp : χs.IsPrimitive) (he : χs.Even) (h1 : χs ≠ 1) (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    pairKernel (DirichletCharacter.changeLevel hqM χs) u N =
      ∑' c : CopPair, pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
        (1 / (2 * Real.pi) * ∫ t : ℝ, gwM (((-ε : ℝ) : ℂ) + t * I) *
          (dualFac q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
            (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) := by
  set χ := DirichletCharacter.changeLevel hqM χs with hχdef
  have hχ : χ ≠ 1 := fun h ↦ h1 ((DirichletCharacter.changeLevel_eq_one_iff hqM).1 h)
  rw [pairKernel_shift hχ u hN hε hε2]
  set G : CopPair → ℝ → ℂ := fun c t ↦ gwM (((-ε : ℝ) : ℂ) + t * I) *
    (dualFac q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
      (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I)))) with hG
  have hpt : (fun t : ℝ ↦ gwM (((-ε : ℝ) : ℂ) + t * I) * (N : ℂ) ^ (((-ε : ℝ) : ℂ) + t * I) *
      (χ.LFunction (((-ε : ℝ) : ℂ) + t * I - (u : ℂ) * I) *
        χ⁻¹.LFunction (((-ε : ℝ) : ℂ) + t * I + (u : ℂ) * I))) =
      fun t ↦ ∑' c : CopPair, pairCoef χ u c.1 * G c t := by
    funext t
    set s : ℂ := ((-ε : ℝ) : ℂ) + t * I
    have hs : s.re < 0 := by simp [s]; linarith
    have hw : 1 < (1 - s).re := by simp [s]; linarith
    rw [hχdef, pair_fe hqM hp he hs u, ← hχdef, lfun_pair_gcd χ u hw]
    simp only [G]
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun c ↦ ?_
    unfold dualFac Rfac
    ring
  rw [hpt]
  have hint : ∀ c : CopPair, Integrable fun t ↦ pairCoef χ u c.1 * G c t := fun c ↦
    (integrable_dual_term χs u hN hε hε2 c).const_mul _
  set J : ℝ := ∫ t : ℝ, ‖gwM (((-ε : ℝ) : ℂ) + t * I) * dualFac q M χs u N (((-ε : ℝ) : ℂ) + t * I)‖
  have hnorm : ∀ c : CopPair, ∫ t : ℝ, ‖pairCoef χ u c.1 * G c t‖ =
      ‖pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-((1 + ε : ℝ) : ℂ))‖ * J := by
    intro c
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [G, norm_mul, norm_cop_cpow]
    have e : (-(1 - (((-ε : ℝ) : ℂ) + t * I))).re = (-((1 + ε : ℝ) : ℂ)).re := by simp; ring
    rw [e]
    ring
  have hsum : Summable fun c : CopPair ↦ ∫ t : ℝ, ‖pairCoef χ u c.1 * G c t‖ := by
    simp only [hnorm]
    exact (summable_norm_pairCoef_cop χ u (w := ((1 + ε : ℝ) : ℂ)) (by simp; linarith)).mul_right J
  rw [← integral_tsum_of_summable_integral_norm hint hsum, ← tsum_mul_left]
  refine tsum_congr fun c ↦ ?_
  rw [integral_const_mul]
  ring

end Young.Hybrid
