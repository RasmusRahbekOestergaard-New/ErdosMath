/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.ElemMellin
import Young.Hybrid.ETrick

/-!
# The elementary side (Theorem 1.5, stage D)

For a finite family `x ∈ I` with moduli `q_x`, coefficients `c_x(a, b)` and a large-sieve bound
`D` on the coprime pairs `P` (`SieveHyp`), consider

`S = Σ_{(a,b) ∈ P} Σ_{g ≥ 1} w(g²ab/N) |Σ_{x : (g, q_x k) = 1} c_x(a, b)|²`.

Expanding the square, the `g`-sum of each pair `(x₁, x₂)` is `gsum_mellin` with `m = q₁q₂k`. The
polar terms give the main term
`M = Σ_{(a,b)} Σ_{x₁,x₂} \bar c_{x₁} c_{x₂} w̃(1/2) (N/ab)^{1/2} ∏_{p | q₁q₂k}(1 - 1/p) / 2`,
and the line `Re s = ε` is bounded with the e-trick (`etrick_bound`):
`|S - M| ≤ K_ε N^ε D Σ_x τ(q_x) τ(q_x k)² ‖β_x‖²` (`elem_side`).
-/

open Finset Complex MeasureTheory

namespace Young.Hybrid

/-! ### The weight decays like `y^{-2}` -/

theorem lgw_le_inv_sq {y : ℝ} (hy : 0 < y) : lgw y ≤ gwC * Real.exp 1 * (y ^ 2)⁻¹ := by
  unfold lgw
  have hL : -(Real.log y ^ 2) ≤ 1 + -(2 * Real.log y) := by nlinarith [sq_nonneg (Real.log y - 1)]
  have : Real.exp (-(Real.log y ^ 2)) ≤ Real.exp 1 * (y ^ 2)⁻¹ := by
    calc Real.exp (-(Real.log y ^ 2)) ≤ Real.exp (1 + -(2 * Real.log y)) := Real.exp_le_exp.2 hL
      _ = Real.exp 1 * (y ^ 2)⁻¹ := by
        rw [Real.exp_add, Real.exp_neg, show 2 * Real.log y = Real.log (y ^ 2) by
          rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  have hC := gwC_pos
  calc gwC * Real.exp (-(Real.log y ^ 2)) ≤ gwC * (Real.exp 1 * (y ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left this hC.le
    _ = _ := by ring

theorem summable_lgw_sq {X : ℝ} (hX : 0 < X) :
    Summable fun n : ℕ ↦ lgw ((((n + 1 : ℕ) : ℝ) ^ 2) / X) := by
  have hb : Summable fun n : ℕ ↦ gwC * Real.exp 1 * X ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (show 1 < 4 by norm_num))
    exact this.mul_left _
  refine hb.of_nonneg_of_le (fun n ↦ (lgw_pos _).le) fun n ↦ ?_
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  refine (lgw_le_inv_sq (by positivity)).trans (le_of_eq ?_)
  field_simp

/-! ### Expanding the square -/

theorem ite_cop_mul (g a b k : ℕ) :
    (if Nat.Coprime g (a * k) then (1 : ℂ) else 0) * (if Nat.Coprime g (b * k) then 1 else 0) =
      if Nat.Coprime g (a * b * k) then 1 else 0 := by
  simp only [Nat.coprime_mul_iff_right]
  split_ifs <;> simp_all

theorem normSq_filter_sum {ι : Type*} (I : Finset ι) (c : ι → ℂ) (q : ι → ℕ) (k g : ℕ) :
    (((‖∑ x ∈ I with Nat.Coprime g (q x * k), c x‖ ^ 2 : ℝ)) : ℂ) =
      ∑ x₁ ∈ I, ∑ x₂ ∈ I, (starRingEnd ℂ) (c x₁) * c x₂ *
        (if Nat.Coprime g (q x₁ * q x₂ * k) then 1 else 0) := by
  push_cast
  rw [← Complex.mul_conj', mul_comm, sum_filter, map_sum, sum_mul_sum]
  refine sum_congr rfl fun x₁ _ ↦ sum_congr rfl fun x₂ _ ↦ ?_
  rw [← ite_cop_mul]
  split_ifs <;> simp

/-! ### Analytic helpers -/

theorem continuous_gwM_line (σ : ℝ) : Continuous fun t : ℝ ↦ gwM (σ + t * I) := by
  unfold gwM; fun_prop

theorem integrable_gwM_mul {σ : ℝ} {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ} {A : ℕ}
    (hb : ∀ t, ‖g t‖ ≤ K * (1 + |t|) ^ A) :
    Integrable fun t : ℝ ↦ gwM (σ + t * I) * g t := by
  obtain ⟨C, hC0, hC⟩ := norm_gwM_mul_pow_le (A + 2) |σ|
  refine integrable_of_decay_g ((continuous_gwM_line σ).mul hg) (K := C * max K 0) (p := 2)
    le_rfl fun t ↦ ?_
  have h1 := hC σ t le_rfl
  have h2 : ‖g t‖ ≤ max K 0 * (1 + |t|) ^ A :=
    (hb t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [norm_mul]
  calc ‖gwM (σ + t * I)‖ * ‖g t‖ * (1 + |t|) ^ 2
      ≤ ‖gwM (σ + t * I)‖ * (max K 0 * (1 + |t|) ^ A) * (1 + |t|) ^ 2 := by gcongr
    _ = (‖gwM (σ + t * I)‖ * (1 + |t|) ^ (A + 2)) * max K 0 := by ring
    _ ≤ C * max K 0 := mul_le_mul_of_nonneg_right h1 (le_max_right _ _)

theorem two_mul_line_ne_one {ε : ℝ} (hε2 : ε < 1 / 2) (t : ℝ) :
    2 * ((ε : ℂ) + t * I) ≠ 1 := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith

theorem continuous_zeta_line {ε : ℝ} (hε2 : ε < 1 / 2) :
    Continuous fun t : ℝ ↦ riemannZeta (2 * ((ε : ℂ) + t * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact ((differentiableAt_riemannZeta (two_mul_line_ne_one hε2 t)).continuousAt).comp
    (f := fun t : ℝ ↦ 2 * ((ε : ℂ) + t * I)) (by fun_prop)

theorem zeta_line_bound {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ t : ℝ, ‖riemannZeta (2 * ((ε : ℂ) + t * I))‖ ≤ Cz * (1 + |t|) ^ 2 := by
  obtain ⟨C, hC, hz⟩ := zeta_growth
  refine ⟨4 * C + 1 / (1 - 2 * ε), by have : 0 < 1 - 2 * ε := by linarith
                                      positivity, fun t ↦ ?_⟩
  set w : ℂ := 2 * ((ε : ℂ) + t * I)
  have hre : w.re = 2 * ε := by simp [w]
  have him : w.im = 2 * t := by simp [w]
  have h1 := hz w (by rw [hre]; linarith) (two_mul_line_ne_one hε2 t)
  have hw : ‖w‖ ≤ 1 + 2 * |t| := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [hre, him, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε), abs_mul, abs_two] at this
    linarith
  have hw1 : 1 - 2 * ε ≤ ‖w - 1‖ := by
    have := Complex.abs_re_le_norm (w - 1)
    rw [sub_re, hre, one_re, abs_of_neg (by linarith)] at this
    linarith
  have hinv : ‖w - 1‖⁻¹ ≤ 1 / (1 - 2 * ε) := by
    rw [one_div]; exact inv_anti₀ (by linarith) hw1
  have ht : 0 ≤ |t| := abs_nonneg t
  have hsq : (1 + ‖w‖) ^ 2 ≤ 4 * (1 + |t|) ^ 2 := by
    have : 1 + ‖w‖ ≤ 2 * (1 + |t|) := by linarith
    nlinarith [norm_nonneg w]
  have h1t : 1 ≤ (1 + |t|) ^ 2 := by nlinarith
  have hc : 0 ≤ 1 / (1 - 2 * ε) := by have : 0 < 1 - 2 * ε := by linarith
                                      positivity
  calc ‖riemannZeta w‖ ≤ C * (1 + ‖w‖) ^ 2 + ‖w - 1‖⁻¹ := h1
    _ ≤ C * (4 * (1 + |t|) ^ 2) + 1 / (1 - 2 * ε) * (1 + |t|) ^ 2 := by
        gcongr
        nlinarith
    _ = (4 * C + 1 / (1 - 2 * ε)) * (1 + |t|) ^ 2 := by ring

theorem continuous_rhoF_line (m : ℕ) (ε : ℝ) :
    Continuous fun t : ℝ ↦ rhoF m (2 * ((ε : ℂ) + t * I)) := by
  unfold rhoF
  refine continuous_finsetProd _ fun p hp ↦ continuous_const.sub ?_
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact Continuous.const_cpow (by fun_prop) (Or.inl hp0)

/-! ### The elementary side -/

/-- The weight-free part of the `g`-sum on the line `Re s = ε`: `X^s ρ(m, 2s) ζ(2s)`. -/
noncomputable def lineFac (N : ℝ) (n m : ℕ) (ε t : ℝ) : ℂ :=
  (N : ℂ) ^ ((ε : ℂ) + t * I) * (n : ℂ) ^ (-((ε : ℂ) + t * I)) *
    rhoF m (2 * ((ε : ℂ) + t * I)) * riemannZeta (2 * ((ε : ℂ) + t * I))

theorem gsum_mellin' (m : ℕ) (hm : m ≠ 0) {N : ℝ} (hN : 0 < N) {n : ℕ} (hn : n ≠ 0) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∑' j : ℕ, copInd m j * (lgw ((((j + 1 : ℕ) : ℝ) ^ 2) / (N / n)) : ℂ) =
      gwM ((1 / 2 : ℝ) : ℂ) * (((N / n : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
          (∏ p ∈ m.primeFactors, (1 - (p : ℂ)⁻¹)) / 2 +
        1 / (2 * Real.pi) * ∫ t : ℝ, gwM (ε + t * I) * lineFac N n m ε t := by
  haveI : NeZero m := ⟨hm⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [gsum_mellin m (div_pos hN hn') hε hε2]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [lineFac]
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (two_mul_line_ne_one hε2 t),
    ofReal_div, div_cpow_ofReal_nonneg hN.le hn'.le, cpow_neg, Complex.ofReal_natCast]
  unfold rhoF
  ring

theorem norm_lineFac_le {N : ℝ} (hN : 0 < N) {n m : ℕ} (hn : n ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ) :
    ‖lineFac N n m ε t‖ ≤
      N ^ ε * 2 ^ #m.primeFactors * ‖riemannZeta (2 * ((ε : ℂ) + t * I))‖ := by
  unfold lineFac
  rw [norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hN]
  have h1 : ‖(n : ℂ) ^ (-((ε : ℂ) + t * I))‖ ≤ 1 :=
    norm_natCast_cpow_neg_le hn (by simp; linarith)
  have h2 := norm_rhoF_le m (z := 2 * ((ε : ℂ) + t * I)) (by simp; linarith)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  have hNe : 0 ≤ N ^ ε := by positivity
  calc N ^ ε * ‖(n : ℂ) ^ (-((ε : ℂ) + t * I))‖ * ‖rhoF m (2 * ((ε : ℂ) + t * I))‖ *
        ‖riemannZeta (2 * ((ε : ℂ) + t * I))‖
      ≤ N ^ ε * 1 * 2 ^ #m.primeFactors * ‖riemannZeta (2 * ((ε : ℂ) + t * I))‖ := by gcongr
    _ = _ := by ring

theorem continuous_lineFac {N : ℝ} (hN : 0 < N) {n m : ℕ} (hn : n ≠ 0) {ε : ℝ}
    (hε2 : ε < 1 / 2) : Continuous (lineFac N n m ε) := by
  unfold lineFac
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  refine (((Continuous.const_cpow (by fun_prop) (Or.inl hN0)).mul
    (Continuous.const_cpow (by fun_prop) (Or.inl hn0))).mul (continuous_rhoF_line m ε)).mul
    (continuous_zeta_line hε2)

theorem integrable_lineFac {N : ℝ} (hN : 0 < N) {n m : ℕ} (hn : n ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) : Integrable fun t : ℝ ↦ gwM (ε + t * I) * lineFac N n m ε t := by
  obtain ⟨Cz, hCz, hz⟩ := zeta_line_bound hε hε2
  refine integrable_gwM_mul (continuous_lineFac hN hn hε2)
    (K := N ^ ε * 2 ^ #m.primeFactors * Cz) (A := 2) fun t ↦ ?_
  refine (norm_lineFac_le hN hn hε t).trans ?_
  rw [mul_assoc (N ^ ε * 2 ^ #m.primeFactors)]
  exact mul_le_mul_of_nonneg_left (hz t) (by positivity)

open scoped Classical in
/-- **The elementary side of Theorem 1.5.** -/
theorem elem_side {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} (Fm : Finset ι) (c : ι → ℕ × ℕ → ℂ) (nb : ι → ℝ) (q : ι → ℕ)
      (k : ℕ) (Pset : Finset (ℕ × ℕ)) (D N : ℝ), SieveHyp Fm c nb Pset D → 0 ≤ D →
      (∀ x ∈ Fm, 0 ≤ nb x) → (∀ x ∈ Fm, q x ≠ 0) → k ≠ 0 → 0 < N →
      (∀ p ∈ Pset, p.1 * p.2 ≠ 0) →
      ‖(∑ p ∈ Pset, ∑' j : ℕ, (lgw ((((j + 1 : ℕ) : ℝ) ^ 2) / (N / (p.1 * p.2 : ℕ))) : ℂ) *
          (((‖∑ x ∈ Fm with Nat.Coprime (j + 1) (q x * k), c x p‖ ^ 2 : ℝ)) : ℂ)) -
        ∑ p ∈ Pset, ∑ x₁ ∈ Fm, ∑ x₂ ∈ Fm, (starRingEnd ℂ) (c x₁ p) * c x₂ p *
          (gwM ((1 / 2 : ℝ) : ℂ) * (((N / (p.1 * p.2 : ℕ) : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
            (∏ r ∈ (q x₁ * q x₂ * k).primeFactors, (1 - (r : ℂ)⁻¹)) / 2)‖ ≤
        K * N ^ ε * D * ∑ x ∈ Fm, (#(q x).divisors : ℝ) * (#(q x * k).divisors : ℝ) ^ 2 * nb x := by
  set G : ℝ → ℝ := fun t ↦ ‖gwM (ε + t * I)‖ * ‖riemannZeta (2 * ((ε : ℂ) + t * I))‖ with hGdef
  have hGi : Integrable G := by
    obtain ⟨Cz, hCz, hz⟩ := zeta_line_bound hε hε2
    have := (integrable_gwM_mul (σ := ε) (continuous_zeta_line hε2) hz).norm
    refine this.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [hGdef, norm_mul]
  refine ⟨1 / (2 * Real.pi) * ∫ t, G t, by
    have : 0 ≤ ∫ t, G t := integral_nonneg fun t ↦ by positivity
    positivity, ?_⟩
  intro ι Fm c nb q k Pset D N hS hD hnb hq hk hN hP
  set W := ∑ x ∈ Fm, ((q x).divisors.card : ℝ) * ((q x * k).divisors.card : ℝ) ^ 2 * nb x with hW
  have hm : ∀ x₁ ∈ Fm, ∀ x₂ ∈ Fm, q x₁ * q x₂ * k ≠ 0 := fun x₁ h₁ x₂ h₂ ↦
    mul_ne_zero (mul_ne_zero (hq x₁ h₁) (hq x₂ h₂)) hk
  -- Step 1–2: expand each `g`-sum with `gsum_mellin'`
  have hstep : ∀ p ∈ Pset, ∑' j : ℕ, (lgw ((((j + 1 : ℕ) : ℝ) ^ 2) / (N / (p.1 * p.2 : ℕ))) : ℂ) *
        (((‖∑ x ∈ Fm with Nat.Coprime (j + 1) (q x * k), c x p‖ ^ 2 : ℝ)) : ℂ) =
      ∑ x₁ ∈ Fm, ∑ x₂ ∈ Fm, (starRingEnd ℂ) (c x₁ p) * c x₂ p *
        (gwM ((1 / 2 : ℝ) : ℂ) * (((N / (p.1 * p.2 : ℕ) : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
            (∏ r ∈ (q x₁ * q x₂ * k).primeFactors, (1 - (r : ℂ)⁻¹)) / 2 +
          1 / (2 * Real.pi) * ∫ t : ℝ, gwM (ε + t * I) *
            lineFac N (p.1 * p.2) (q x₁ * q x₂ * k) ε t) := by
    intro p hp
    have hXp : 0 < N / (p.1 * p.2 : ℕ) :=
      div_pos hN (by exact_mod_cast Nat.pos_of_ne_zero (hP p hp))
    have hsum := summable_lgw_sq hXp
    simp_rw [normSq_filter_sum, Finset.mul_sum]
    have hsm : ∀ x₁ ∈ Fm, ∀ x₂ ∈ Fm, Summable fun j : ℕ ↦
        (lgw ((((j + 1 : ℕ) : ℝ) ^ 2) / (N / (p.1 * p.2 : ℕ))) : ℂ) *
          ((starRingEnd ℂ) (c x₁ p) * c x₂ p *
            (if Nat.Coprime (j + 1) (q x₁ * q x₂ * k) then 1 else 0)) := by
      intro x₁ _ x₂ _
      refine Summable.of_norm_bounded (hsum.mul_right ‖(starRingEnd ℂ) (c x₁ p) * c x₂ p‖)
        fun j ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lgw_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (lgw_pos _).le
      calc ‖(starRingEnd ℂ) (c x₁ p) * c x₂ p‖ *
            ‖(if Nat.Coprime (j + 1) (q x₁ * q x₂ * k) then (1 : ℂ) else 0)‖
          ≤ ‖(starRingEnd ℂ) (c x₁ p) * c x₂ p‖ * 1 := by
            gcongr; split_ifs <;> simp
        _ = _ := mul_one _
    rw [Summable.tsum_finsetSum fun x₁ hx₁ ↦ summable_sum fun x₂ hx₂ ↦ hsm x₁ hx₁ x₂ hx₂]
    refine sum_congr rfl fun x₁ hx₁ ↦ ?_
    rw [Summable.tsum_finsetSum fun x₂ hx₂ ↦ hsm x₁ hx₁ x₂ hx₂]
    refine sum_congr rfl fun x₂ hx₂ ↦ ?_
    rw [← gsum_mellin' _ (hm x₁ hx₁ x₂ hx₂) hN (hP p hp) hε hε2, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    simp only [copInd]
    ring
  rw [sum_congr rfl hstep]
  simp_rw [mul_add, sum_add_distrib]
  rw [add_sub_cancel_left]
  -- Step 3: interchange with the integral
  have hint : ∀ p ∈ Pset, ∀ x₁ ∈ Fm, ∀ x₂ ∈ Fm, Integrable fun t : ℝ ↦
      (starRingEnd ℂ) (c x₁ p) * c x₂ p * (gwM (ε + t * I) *
        lineFac N (p.1 * p.2) (q x₁ * q x₂ * k) ε t) := fun p hp x₁ _ x₂ _ ↦
    (integrable_lineFac hN (hP p hp) hε hε2).const_mul _
  have hswap : ∑ p ∈ Pset, ∑ x₁ ∈ Fm, ∑ x₂ ∈ Fm, (starRingEnd ℂ) (c x₁ p) * c x₂ p *
      (1 / (2 * Real.pi) * ∫ t : ℝ, gwM (ε + t * I) *
        lineFac N (p.1 * p.2) (q x₁ * q x₂ * k) ε t) =
      1 / (2 * Real.pi) * ∫ t : ℝ, ∑ p ∈ Pset, ∑ x₁ ∈ Fm, ∑ x₂ ∈ Fm,
        (starRingEnd ℂ) (c x₁ p) * c x₂ p * (gwM (ε + t * I) *
          lineFac N (p.1 * p.2) (q x₁ * q x₂ * k) ε t) := by
    rw [integral_finsetSum _ fun p hp ↦ integrable_finsetSum _ fun x₁ hx₁ ↦
      integrable_finsetSum _ fun x₂ hx₂ ↦ hint p hp x₁ hx₁ x₂ hx₂, Finset.mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [integral_finsetSum _ fun x₁ hx₁ ↦ integrable_finsetSum _ fun x₂ hx₂ ↦
      hint p hp x₁ hx₁ x₂ hx₂, Finset.mul_sum]
    refine sum_congr rfl fun x₁ hx₁ ↦ ?_
    rw [integral_finsetSum _ fun x₂ hx₂ ↦ hint p hp x₁ hx₁ x₂ hx₂, Finset.mul_sum]
    refine sum_congr rfl fun x₂ _ ↦ ?_
    rw [integral_const_mul]; ring
  rw [hswap, norm_mul]
  -- Step 4: the pointwise bound
  have hpt : ∀ t : ℝ, ‖∑ p ∈ Pset, ∑ x₁ ∈ Fm, ∑ x₂ ∈ Fm,
      (starRingEnd ℂ) (c x₁ p) * c x₂ p * (gwM (ε + t * I) *
        lineFac N (p.1 * p.2) (q x₁ * q x₂ * k) ε t)‖ ≤ G t * (N ^ ε * (D * W)) := by
    intro t
    set s : ℂ := (ε : ℂ) + t * I with hs
    have e : ∑ p ∈ Pset, ∑ x₁ ∈ Fm, ∑ x₂ ∈ Fm,
        (starRingEnd ℂ) (c x₁ p) * c x₂ p * (gwM s * lineFac N (p.1 * p.2) (q x₁ * q x₂ * k) ε t) =
        gwM s * (N : ℂ) ^ s * riemannZeta (2 * s) * ∑ p ∈ Pset,
          ((p.1 * p.2 : ℕ) : ℂ) ^ (-s) * ∑ x₁ ∈ Fm, ∑ x₂ ∈ Fm,
            (starRingEnd ℂ) (c x₁ p) * c x₂ p * rhoF (q x₁ * q x₂ * k) (2 * s) := by
      simp only [Finset.mul_sum, lineFac, hs]
      refine sum_congr rfl fun p _ ↦ sum_congr rfl fun x₁ _ ↦ sum_congr rfl fun x₂ _ ↦ ?_
      push_cast
      ring
    rw [e, norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hN]
    have hre : s.re = ε := by simp [hs]
    rw [hre]
    have hf : ∀ p ∈ Pset, ‖((p.1 * p.2 : ℕ) : ℂ) ^ (-s)‖ ≤ 1 := fun p hp ↦
      norm_natCast_cpow_neg_le (hP p hp) (by rw [hre]; exact hε.le)
    have hE := etrick_bound hS hD hnb hq hk (z := 2 * s) (by simp [hs]; linarith) hf
    have hG : G t = ‖gwM s‖ * ‖riemannZeta (2 * s)‖ := by simp [hGdef, hs]
    rw [hG]
    calc ‖gwM s‖ * N ^ ε * ‖riemannZeta (2 * s)‖ * ‖∑ p ∈ Pset,
          ((p.1 * p.2 : ℕ) : ℂ) ^ (-s) * ∑ x₁ ∈ Fm, ∑ x₂ ∈ Fm,
            (starRingEnd ℂ) (c x₁ p) * c x₂ p * rhoF (q x₁ * q x₂ * k) (2 * s)‖
        ≤ ‖gwM s‖ * N ^ ε * ‖riemannZeta (2 * s)‖ * (D * W) := by gcongr
      _ = _ := by ring
  have hbound := norm_integral_le_of_norm_le (hGi.mul_const (N ^ ε * (D * W)))
    (Filter.Eventually.of_forall hpt)
  rw [integral_mul_const] at hbound
  have hπ : ‖(1 : ℂ) / (2 * Real.pi)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hπ]
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, ∑ p ∈ Pset, ∑ x₁ ∈ Fm, ∑ x₂ ∈ Fm,
        (starRingEnd ℂ) (c x₁ p) * c x₂ p * (gwM (ε + t * I) *
          lineFac N (p.1 * p.2) (q x₁ * q x₂ * k) ε t)‖
      ≤ 1 / (2 * Real.pi) * ((∫ t, G t) * (N ^ ε * (D * W))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

end Young.Hybrid
