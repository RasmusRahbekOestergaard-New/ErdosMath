/-
Sums of `(Λ(n) − 1)(log n)^k`, smoothed and with a sharp cutoff.
-/
import ThreePrimes.ZetaDBound
import ElliottHalberstam.UnsmoothedSums

/-!
# Sums of `(Λ(n) − 1)(log n)^k`

For every `k` there are `C` and `y₀` such that for `y ≥ y₀`, with `L = log y`,

`|∑_{n ≤ y} (Λ(n) − 1)(log n)^k (1 − n/y)| ≤ C y (L^{7/8})^{k+1}`
(`exists_norm_sum_vmSubLog_smooth_le`), and

`|∑_{n ≤ y} (Λ(n) − 1)(log n)^k| ≤ C y (L^{15/16})^{k+1}` (`exists_norm_sum_vmSubLog_le`).

The proofs are those of `ElliottHalberstam.SmoothedSums` and `ElliottHalberstam.UnsmoothedSums`
for the trivial character mod `1`, with `exists_norm_LSeries_vmSubLog_le` for the Dirichlet
series: the term `−1` removes the pole of `−ζ'/ζ` at `s = 1`.
-/

open Finset MeasureTheory

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

open ElliottHalberstam

set_option maxHeartbeats 1000000 in
/-- **Smoothed sums of `(Λ − 1)(log)^k`.** -/
theorem exists_norm_sum_vmSubLog_smooth_le (k : ℕ) :
    ∃ C > (0 : ℝ), ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, vmSubLog k n * ((1 - n / y : ℝ) : ℂ)‖
        ≤ C * y * (Real.log y ^ (7 / 8 : ℝ)) ^ (k + 1) := by
  obtain ⟨M, hM, hD⟩ := exists_norm_LSeries_vmSubLog_le k
  set η : ℝ := 1 / 2 with hη
  have hη0 : 0 < η := by norm_num
  obtain ⟨K₁, hK₁, hpoly⟩ := exists_polylog_le_rpow (B := ((3 * (k + 1) : ℕ) : ℝ)) (δ := η)
    (by exact_mod_cast (by omega : 0 < 3 * (k + 1))) hη0
  have hI : Integrable fun ξ : ℝ ↦ (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) :=
    integrable_one_add_norm (E := ℝ) (r := 3 / 2) (by simp; norm_num)
  set I₀ : ℝ := ∫ ξ : ℝ, (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) with hI₀
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun ξ ↦ by positivity
  set M₁ : ℝ := M * K₁ * (k + 9) with hM₁
  have hM₁0 : 0 < M₁ := by rw [hM₁]; positivity
  refine ⟨4 * Real.exp 1 * M₁ * I₀ + 1, by positivity, Real.exp 1, fun y hy ↦ ?_⟩
  have hy0 : 0 < y := (Real.exp_pos _).trans_le hy
  set L : ℝ := Real.log y with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hy
    rwa [Real.log_exp] at this
  have hL0 : 0 < L := by linarith
  set c : ℝ := 1 + 1 / L with hc
  have hc1 : 1 < c := by rw [hc]; have : 0 < 1 / L := by positivity
                         linarith
  have hc2 : c ≤ 2 := by
    rw [hc]; have : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL1
    linarith
  set Lam : ℝ := (L ^ (7 / 8 : ℝ)) ^ (k + 1) with hLam
  have hLam0 : 0 < Lam := by rw [hLam]; positivity
  set s : ℝ → ℂ := fun ξ ↦ (c : ℂ) + 2 * Real.pi * ξ * Complex.I with hs
  have hsre : ∀ ξ, (s ξ).re = c := fun ξ ↦ by simp [hs]
  -- pointwise bound for the Dirichlet series
  have hpt : ∀ ξ : ℝ, ‖LSeries (vmSubLog k) (s ξ)‖ ≤ M₁ * Lam * (1 + |ξ|) ^ (1 / 2 : ℝ) := by
    intro ξ
    have hξ0 : 0 ≤ |ξ| := abs_nonneg ξ
    have hsn : ‖s ξ‖ ≤ 8 * (1 + |ξ|) := norm_add_mul_I_le (by linarith) hc2 ξ
    have h := hD (s ξ) (by rw [hsre]; exact hc1) (by rw [hsre]; exact hc2)
    rw [hsre] at h
    have hcL : (c - 1) ^ (-(3 / 4 : ℝ)) = L ^ (3 / 4 : ℝ) := by
      rw [hc, add_sub_cancel_left, one_div, Real.inv_rpow hL0.le, ← Real.rpow_neg hL0.le, neg_neg]
    rw [hcL] at h
    set T' : ℝ := 1 + Real.log ((k + 1 : ℕ) + ‖s ξ‖) with hT'
    set Z : ℝ := (k + 9) * (1 + |ξ|) with hZ
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hinner : ((k + 1 : ℕ) : ℝ) + ‖s ξ‖ ≤ Z := by
      have e : ((k : ℝ) + 9) * (1 + |ξ|) = k + 9 + k * |ξ| + 9 * |ξ| := by ring
      have := mul_nonneg hk0 hξ0
      rw [hZ]; push_cast; linarith
    have hinner1 : 1 ≤ ((k + 1 : ℕ) : ℝ) + ‖s ξ‖ := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have := norm_nonneg (s ξ)
      linarith
    have hZ1 : 1 ≤ Z := hinner1.trans hinner
    have hT'0 : 1 ≤ T' := by have := Real.log_nonneg hinner1; rw [hT']; linarith
    have hT'le : T' ≤ 2 + Real.log Z := by
      have := Real.log_le_log (by linarith) hinner
      rw [hT']; linarith
    have hT'pow : (T' ^ 3) ^ (k + 1) ≤ K₁ * Z ^ η := by
      have h1 := hpoly Z hZ1
      rw [Real.rpow_natCast] at h1
      calc (T' ^ 3) ^ (k + 1) = T' ^ (3 * (k + 1)) := (pow_mul _ _ _).symm
        _ ≤ (2 + Real.log Z) ^ (3 * (k + 1)) := pow_le_pow_left₀ (by linarith) hT'le _
        _ ≤ K₁ * Z ^ η := h1
    have hZη : Z ^ η ≤ (k + 9) * (1 + |ξ|) ^ (1 / 2 : ℝ) := by
      rw [hZ, hη, Real.mul_rpow (by linarith) (by linarith)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
      calc ((k : ℝ) + 9) ^ (1 / 2 : ℝ) ≤ ((k : ℝ) + 9) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = k + 9 := Real.rpow_one _
    have hLq : (L ^ (3 / 4 : ℝ)) ^ (k + 1) ≤ Lam := by
      rw [hLam]
      exact pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) _
    have hrp0 : 0 ≤ (1 + |ξ|) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc ‖LSeries (vmSubLog k) (s ξ)‖
        ≤ M * (T' ^ 3 * L ^ (3 / 4 : ℝ)) ^ (k + 1) := h
      _ = M * ((T' ^ 3) ^ (k + 1) * (L ^ (3 / 4 : ℝ)) ^ (k + 1)) := by rw [mul_pow]
      _ ≤ M * ((K₁ * ((k + 9) * (1 + |ξ|) ^ (1 / 2 : ℝ))) * Lam) := by
          refine mul_le_mul_of_nonneg_left ?_ hM.le
          refine mul_le_mul (hT'pow.trans (mul_le_mul_of_nonneg_left hZη hK₁.le)) hLq
            (by positivity) (by positivity)
      _ = M₁ * Lam * (1 + |ξ|) ^ (1 / 2 : ℝ) := by rw [hM₁]; ring
  -- apply the Perron bound
  set G : ℝ → ℝ := fun ξ ↦ 4 * M₁ * Lam * (1 + ‖ξ‖) ^ (-(3 / 2 : ℝ)) with hG
  have hGint : Integrable G := hI.const_mul _
  have hbound : ∀ ξ : ℝ, ‖LSeries (vmSubLog k) ((c : ℂ) + 2 * Real.pi * ξ * Complex.I)‖
      * ‖perronKernel c ξ‖ ≤ G ξ := by
    intro ξ
    have h1 := hpt ξ
    have h2 := norm_perronKernel_le hc1.le ξ
    rw [Real.norm_eq_abs] at h2
    have hξ1 : 0 < 1 + |ξ| := by have := abs_nonneg ξ; linarith
    have hadd : (1 + |ξ|) ^ (1 / 2 : ℝ) * (1 + |ξ|) ^ (-(2 : ℝ)) = (1 + |ξ|) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hξ1]; norm_num
    calc _ ≤ (M₁ * Lam * (1 + |ξ|) ^ (1 / 2 : ℝ)) * (4 * (1 + |ξ|) ^ (-(2 : ℝ))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 4 * M₁ * Lam * ((1 + |ξ|) ^ (1 / 2 : ℝ) * (1 + |ξ|) ^ (-(2 : ℝ))) := by ring
      _ = G ξ := by rw [hadd, hG]; simp only [Real.norm_eq_abs]
  have hperron := norm_sum_smooth_le_of_LSeries_bound hc1.le hy0
    (LSeriesSummable_vmSubLog k (by simpa using hc1)) hGint hbound
  have hintG : ∫ ξ, G ξ = 4 * M₁ * Lam * I₀ := by rw [hG, integral_const_mul]
  have hyc : y ^ c = y * Real.exp 1 := by
    rw [hc, Real.rpow_add hy0, Real.rpow_one, Real.rpow_def_of_pos hy0, ← hL,
      mul_one_div_cancel hL0.ne']
  rw [hintG, hyc] at hperron
  refine hperron.trans ?_
  have : 0 ≤ y * Lam := by positivity
  calc y * Real.exp 1 * (4 * M₁ * Lam * I₀) = (4 * Real.exp 1 * M₁ * I₀) * (y * Lam) := by ring
    _ ≤ (4 * Real.exp 1 * M₁ * I₀ + 1) * (y * Lam) :=
        mul_le_mul_of_nonneg_right (by linarith) this
    _ = (4 * Real.exp 1 * M₁ * I₀ + 1) * y * Lam := by ring

/-- The trivial bound `|(Λ(n) − 1)(log n)^k| ≤ (1 + log n)^{k+1}`. -/
theorem norm_vmSubLog_le (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖vmSubLog k n‖ ≤ (1 + Real.log n) ^ (k + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_nonneg hn'
  have hΛ : ‖(Λ n : ℂ) - 1‖ ≤ 1 + Real.log n := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, norm_one, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)]
  rw [vmSubLog, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog,
    pow_succ']
  exact mul_le_mul hΛ (pow_le_pow_left₀ hlog (by linarith) k) (by positivity) (by linarith)

set_option maxHeartbeats 1000000 in
/-- **Sums of `(Λ − 1)(log)^k` with a sharp cutoff.** -/
theorem exists_norm_sum_vmSubLog_le (k : ℕ) :
    ∃ C > (0 : ℝ), ∃ y₁ : ℝ, ∀ y : ℝ, y₁ ≤ y →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, vmSubLog k n‖ ≤ C * y * (Real.log y ^ (15 / 16 : ℝ)) ^ (k + 1) := by
  obtain ⟨C, hC, y₀, hSm⟩ := exists_norm_sum_vmSubLog_smooth_le k
  obtain ⟨K, hK, hpoly⟩ := exists_polylog_le_rpow (B := ((k + 1 : ℕ) : ℝ)) (δ := 1)
    (by exact_mod_cast Nat.succ_pos k) one_pos
  refine ⟨(4 * 2 ^ (k + 1) + 1) * C + 3 ^ (k + 1) + 3 ^ (k + 1) * K, by positivity,
    max y₀ (Real.exp 1), fun y hy ↦ ?_⟩
  have hy₀ : y₀ ≤ y := (le_max_left _ _).trans hy
  have hye : Real.exp 1 ≤ y := (le_max_right _ _).trans hy
  have hy0 : 0 < y := (Real.exp_pos 1).trans_le hye
  have hy1 : 1 ≤ y := by have := Real.add_one_le_exp (1 : ℝ); linarith
  set L : ℝ := Real.log y with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 1) hye
    rwa [Real.log_exp] at this
  have hL0 : 0 < L := by linarith
  set D : ℝ := (L ^ (1 / 16 : ℝ)) ^ (k + 1) with hD
  have hD1 : 1 ≤ D := one_le_pow₀ (Real.one_le_rpow hL1 (by norm_num))
  have hD0 : 0 < D := by linarith
  set h : ℝ := y / D with hh
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhy : h ≤ y := by rw [hh]; exact div_le_self hy0.le hD1
  have hhD : h * D = y := by rw [hh]; field_simp
  set Lam : ℝ := (L ^ (7 / 8 : ℝ)) ^ (k + 1) with hLam
  have hLam0 : 0 < Lam := by rw [hLam]; positivity
  set Θ : ℝ := (L ^ (15 / 16 : ℝ)) ^ (k + 1) with hΘ
  have hΘ1 : 1 ≤ Θ := one_le_pow₀ (Real.one_le_rpow hL1 (by norm_num))
  have hLamD : Lam * D = Θ := by
    rw [hLam, hD, hΘ, ← mul_pow, ← Real.rpow_add hL0]; norm_num
  have hLpow : L ^ (k + 1) = Θ * D := by
    rw [hΘ, hD, ← mul_pow, ← Real.rpow_add hL0]; norm_num
  -- `log (y + h) ≤ 2 L`
  have hlog2 : Real.log (y + h) ≤ 2 * L := by
    have h1 : Real.log (y + h) ≤ Real.log (2 * y) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hy0.ne'] at h1
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hlogyh : L ≤ Real.log (y + h) := Real.log_le_log hy0 (by linarith)
  -- the smoothed sums
  have hS1 : ‖smoothSum (vmSubLog k) y‖ ≤ C * y * Lam := hSm y hy₀
  have hS2 : ‖smoothSum (vmSubLog k) (y + h)‖ ≤ C * (2 * y) * (2 ^ (k + 1) * Lam) := by
    refine (hSm (y + h) (by linarith)).trans ?_
    have h78 : Real.log (y + h) ^ (7 / 8 : ℝ) ≤ 2 * L ^ (7 / 8 : ℝ) := by
      calc Real.log (y + h) ^ (7 / 8 : ℝ) ≤ (2 * L) ^ (7 / 8 : ℝ) :=
            Real.rpow_le_rpow (by linarith) hlog2 (by norm_num)
        _ = 2 ^ (7 / 8 : ℝ) * L ^ (7 / 8 : ℝ) := Real.mul_rpow (by norm_num) hL0.le
        _ ≤ 2 * L ^ (7 / 8 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL0.le _)
            calc (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hpow : (Real.log (y + h) ^ (7 / 8 : ℝ)) ^ (k + 1) ≤ 2 ^ (k + 1) * Lam := by
      rw [hLam, ← mul_pow]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) h78 _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC.le) hpow
      (pow_nonneg (Real.rpow_nonneg (by linarith) _) _) (by positivity)
  -- the trivial bound on the short interval
  set β : ℝ := (3 * L) ^ (k + 1) with hβ
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hβb : ∀ n ∈ Ioc ⌊y⌋₊ ⌊y + h⌋₊, ‖vmSubLog k n‖ ≤ β := by
    intro n hn
    have hn' := mem_Ioc.1 hn
    have hn1 : 1 ≤ n := by omega
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y + h := (Nat.cast_le.2 hn'.2).trans (Nat.floor_le (by linarith))
    have hlogn : Real.log n ≤ 2 * L := (Real.log_le_log (by linarith) hny).trans hlog2
    refine (norm_vmSubLog_le k hn1).trans (pow_le_pow_left₀ ?_ (by linarith) _)
    have := Real.log_nonneg hn1'; linarith
  have hmain := norm_sum_le_of_smooth (vmSubLog k) hy0 hh0 hβ0 hβb
  refine hmain.trans ?_
  -- first term
  have ht1 : ((y + h) * ‖smoothSum (vmSubLog k) (y + h)‖ + y * ‖smoothSum (vmSubLog k) y‖) / h
      ≤ (4 * 2 ^ (k + 1) + 1) * C * (y * Θ) := by
    rw [div_le_iff₀ hh0]
    have e : (4 * 2 ^ (k + 1) + 1) * C * (y * Θ) * h = (4 * 2 ^ (k + 1) + 1) * C * y * y * Lam := by
      rw [← hLamD, ← hhD]; ring
    rw [e]
    have a1 : (y + h) * ‖smoothSum (vmSubLog k) (y + h)‖
        ≤ (2 * y) * (C * (2 * y) * (2 ^ (k + 1) * Lam)) :=
      mul_le_mul (by linarith) hS2 (norm_nonneg _) (by linarith)
    have a2 : y * ‖smoothSum (vmSubLog k) y‖ ≤ y * (C * y * Lam) :=
      mul_le_mul_of_nonneg_left hS1 hy0.le
    calc _ ≤ (2 * y) * (C * (2 * y) * (2 ^ (k + 1) * Lam)) + y * (C * y * Lam) :=
          add_le_add a1 a2
      _ = (4 * 2 ^ (k + 1) + 1) * C * y * y * Lam := by ring
  -- second term
  have ht2 : (h + 1) * β ≤ (3 ^ (k + 1) + 3 ^ (k + 1) * K) * (y * Θ) := by
    have b1 : h * β = 3 ^ (k + 1) * (y * Θ) := by
      rw [hβ, mul_pow, hLpow, ← hhD]; ring
    have b2 : β ≤ 3 ^ (k + 1) * K * (y * Θ) := by
      have h1 := hpoly y hy1
      rw [Real.rpow_natCast, Real.rpow_one] at h1
      have h2 : L ^ (k + 1) ≤ (2 + L) ^ (k + 1) := pow_le_pow_left₀ hL0.le (by linarith) _
      have h3 : y ≤ y * Θ := le_mul_of_one_le_right hy0.le hΘ1
      rw [hβ, mul_pow]
      calc 3 ^ (k + 1) * L ^ (k + 1) ≤ 3 ^ (k + 1) * (K * y) :=
            mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
        _ ≤ 3 ^ (k + 1) * (K * (y * Θ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK.le) (by positivity)
        _ = 3 ^ (k + 1) * K * (y * Θ) := by ring
    calc (h + 1) * β = h * β + β := by ring
      _ ≤ 3 ^ (k + 1) * (y * Θ) + 3 ^ (k + 1) * K * (y * Θ) := by rw [b1]; linarith
      _ = (3 ^ (k + 1) + 3 ^ (k + 1) * K) * (y * Θ) := by ring
  calc _ ≤ (4 * 2 ^ (k + 1) + 1) * C * (y * Θ) + (3 ^ (k + 1) + 3 ^ (k + 1) * K) * (y * Θ) :=
        add_le_add ht1 ht2
    _ = ((4 * 2 ^ (k + 1) + 1) * C + 3 ^ (k + 1) + 3 ^ (k + 1) * K) * y * Θ := by ring

end ThreePrimes
