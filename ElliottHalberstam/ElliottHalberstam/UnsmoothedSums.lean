/-
Removing the smoothing from the sums of `Λ(n) χ(n) (log n)^k`.
-/
import ElliottHalberstam.SmoothedSums

/-!
# Sums of `Λ χ (log)^k` with a sharp cutoff

Write `S(y) = ∑_{n ≤ y} bₙ (1 − n/y)`.  For `h > 0`,

`h ∑_{n ≤ y} bₙ = (y + h) S(y + h) − y S(y) − ∑_{y < n ≤ y + h} bₙ (y + h − n)`,

so a bound for `S` and a trivial bound for `bₙ` on a short interval give a bound for
`∑_{n ≤ y} bₙ` (`norm_sum_le_of_smooth`).

Assuming Siegel's theorem, this gives for every `k` and `A > 0`, for `y ≥ y₁`, `q ≤ (log y)^A`
and non-principal `χ` mod `q`,

`|∑_{n ≤ y} Λ(n) χ(n) (log n)^k| ≤ C y (log y)^{(15/16)(k+1)}`

(`exists_norm_sum_vmLog_le`).
-/

open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- The smoothed sum `∑_{n ≤ y} bₙ (1 − n/y)`. -/
noncomputable def smoothSum (b : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊y⌋₊, b n * ((1 - n / y : ℝ) : ℂ)

theorem mul_smoothSum (b : ℕ → ℂ) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) * smoothSum b y = ∑ n ∈ Ioc 0 ⌊y⌋₊, b n * ((y : ℂ) - n) := by
  rw [smoothSum, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  field_simp

/-- **Removing the smoothing.** -/
theorem norm_sum_le_of_smooth (b : ℕ → ℂ) {y h β : ℝ} (hy : 0 < y) (hh : 0 < h) (hβ0 : 0 ≤ β)
    (hβ : ∀ n ∈ Ioc ⌊y⌋₊ ⌊y + h⌋₊, ‖b n‖ ≤ β) :
    ‖∑ n ∈ Ioc 0 ⌊y⌋₊, b n‖
      ≤ ((y + h) * ‖smoothSum b (y + h)‖ + y * ‖smoothSum b y‖) / h + (h + 1) * β := by
  have hyh : 0 < y + h := by linarith
  have hNN : ⌊y⌋₊ ≤ ⌊y + h⌋₊ := Nat.floor_le_floor (by linarith)
  set N := ⌊y⌋₊ with hN
  set N' := ⌊y + h⌋₊ with hN'
  set R : ℂ := ∑ n ∈ Ioc N N', b n * (((y + h : ℝ) : ℂ) - n) with hR
  have hid : (h : ℂ) * ∑ n ∈ Ioc 0 N, b n
      = ((y + h : ℝ) : ℂ) * smoothSum b (y + h) - (y : ℂ) * smoothSum b y - R := by
    rw [mul_smoothSum b hyh, mul_smoothSum b hy, ← hN, ← hN',
      ← sum_Ioc_consecutive _ (Nat.zero_le N) hNN, hR, add_sub_right_comm,
      add_sub_cancel_right, ← sum_sub_distrib,
      mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    push_cast; ring
  have hcard : ((N' : ℝ) - N) ≤ h + 1 := by
    have h1 : (N' : ℝ) ≤ y + h := Nat.floor_le hyh.le
    have h2 : y < N + 1 := Nat.lt_floor_add_one y
    linarith
  have hRle : ‖R‖ ≤ (h + 1) * β * h := by
    calc ‖R‖ ≤ ∑ n ∈ Ioc N N', β * h := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
          rw [norm_mul]
          have hn' := mem_Ioc.1 hn
          have h1 : (n : ℝ) ≤ y + h :=
            (Nat.cast_le.2 hn'.2).trans (Nat.floor_le hyh.le)
          have h2 : y < n := by
            have := Nat.lt_floor_add_one y
            have h3 : ((N + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn'.1
            push_cast at h3; linarith
          have h3 : ‖((y + h : ℝ) : ℂ) - n‖ ≤ h := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            linarith
          exact mul_le_mul (hβ n hn) h3 (norm_nonneg _) hβ0
      _ = ((N' : ℝ) - N) * (β * h) := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hNN]
      _ ≤ (h + 1) * (β * h) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (h + 1) * β * h := by ring
  have hnorm : h * ‖∑ n ∈ Ioc 0 N, b n‖
      ≤ (y + h) * ‖smoothSum b (y + h)‖ + y * ‖smoothSum b y‖ + (h + 1) * β * h := by
    have h1 : ‖(h : ℂ) * ∑ n ∈ Ioc 0 N, b n‖ = h * ‖∑ n ∈ Ioc 0 N, b n‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    rw [← h1, hid]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hRle)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hyh]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  rw [div_add' _ _ _ hh.ne', le_div_iff₀ hh]
  linarith

/-- `|χ(n) Λ(n) (log n)^k| ≤ (log n)^{k+1}`. -/
theorem norm_vmLog_le (k : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 1 ≤ n) :
    ‖vmLog k χ n‖ ≤ Real.log n ^ (k + 1) := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [vmLog, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, pow_succ']
  calc ‖χ (n : ZMod q)‖ * Λ n * Real.log n ^ k ≤ 1 * Real.log n * Real.log n ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul (χ.norm_le_one _)
          ArithmeticFunction.vonMangoldt_le_log ArithmeticFunction.vonMangoldt_nonneg zero_le_one)
          (by positivity)
    _ = Real.log n * Real.log n ^ k := by ring

set_option maxHeartbeats 1000000 in
/-- **Sums of `Λ χ (log)^k` with a sharp cutoff, assuming Siegel's theorem.** -/
theorem exists_norm_sum_vmLog_le (hS : SiegelStatement) (k : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∃ y₁ : ℝ, ∀ y : ℝ, y₁ ≤ y → ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q), χ ≠ 1 → (q : ℝ) ≤ Real.log y ^ A →
      ‖∑ n ∈ Ioc 0 ⌊y⌋₊, vmLog k χ n‖
        ≤ C * y * (Real.log y ^ (15 / 16 : ℝ)) ^ (k + 1) := by
  obtain ⟨C, hC, y₀, hSm⟩ := exists_norm_sum_vmLog_smooth_le hS k hA
  obtain ⟨K, hK, hpoly⟩ := exists_polylog_le_rpow (B := ((k + 1 : ℕ) : ℝ)) (δ := 1)
    (by exact_mod_cast Nat.succ_pos k) one_pos
  refine ⟨(4 * 2 ^ (k + 1) + 1) * C + 2 ^ (k + 1) + 2 ^ (k + 1) * K, by positivity,
    max y₀ (Real.exp 1), fun y hy q _ χ hχ hq ↦ ?_⟩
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
  have hS1 : ‖smoothSum (vmLog k χ) y‖ ≤ C * y * Lam := hSm y hy₀ q χ hχ hq
  have hS2 : ‖smoothSum (vmLog k χ) (y + h)‖ ≤ C * (2 * y) * (2 ^ (k + 1) * Lam) := by
    have hq' : (q : ℝ) ≤ Real.log (y + h) ^ A :=
      hq.trans (Real.rpow_le_rpow hL0.le hlogyh hA.le)
    refine (hSm (y + h) (by linarith) q χ hχ hq').trans ?_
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
  set β : ℝ := (2 * L) ^ (k + 1) with hβ
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hβb : ∀ n ∈ Ioc ⌊y⌋₊ ⌊y + h⌋₊, ‖vmLog k χ n‖ ≤ β := by
    intro n hn
    have hn' := mem_Ioc.1 hn
    have hn1 : 1 ≤ n := by omega
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y + h := (Nat.cast_le.2 hn'.2).trans (Nat.floor_le (by linarith))
    have hlogn : Real.log n ≤ 2 * L := (Real.log_le_log (by linarith) hny).trans hlog2
    exact (norm_vmLog_le k χ hn1).trans (pow_le_pow_left₀ (Real.log_nonneg hn1') hlogn _)
  have hmain := norm_sum_le_of_smooth (vmLog k χ) hy0 hh0 hβ0 hβb
  refine hmain.trans ?_
  -- first term
  have ht1 : ((y + h) * ‖smoothSum (vmLog k χ) (y + h)‖ + y * ‖smoothSum (vmLog k χ) y‖) / h
      ≤ (4 * 2 ^ (k + 1) + 1) * C * (y * Θ) := by
    rw [div_le_iff₀ hh0]
    have e : (4 * 2 ^ (k + 1) + 1) * C * (y * Θ) * h = (4 * 2 ^ (k + 1) + 1) * C * y * y * Lam := by
      rw [← hLamD, ← hhD]; ring
    rw [e]
    have a1 : (y + h) * ‖smoothSum (vmLog k χ) (y + h)‖
        ≤ (2 * y) * (C * (2 * y) * (2 ^ (k + 1) * Lam)) :=
      mul_le_mul (by linarith) hS2 (norm_nonneg _) (by linarith)
    have a2 : y * ‖smoothSum (vmLog k χ) y‖ ≤ y * (C * y * Lam) :=
      mul_le_mul_of_nonneg_left hS1 hy0.le
    calc _ ≤ (2 * y) * (C * (2 * y) * (2 ^ (k + 1) * Lam)) + y * (C * y * Lam) :=
          add_le_add a1 a2
      _ = (4 * 2 ^ (k + 1) + 1) * C * y * y * Lam := by ring
  -- second term
  have ht2 : (h + 1) * β ≤ (2 ^ (k + 1) + 2 ^ (k + 1) * K) * (y * Θ) := by
    have b1 : h * β = 2 ^ (k + 1) * (y * Θ) := by
      rw [hβ, mul_pow, hLpow, ← hhD]; ring
    have b2 : β ≤ 2 ^ (k + 1) * K * (y * Θ) := by
      have h1 := hpoly y hy1
      rw [Real.rpow_natCast, Real.rpow_one] at h1
      have h2 : L ^ (k + 1) ≤ (2 + L) ^ (k + 1) := pow_le_pow_left₀ hL0.le (by linarith) _
      have h3 : y ≤ y * Θ := le_mul_of_one_le_right hy0.le hΘ1
      rw [hβ, mul_pow]
      calc 2 ^ (k + 1) * L ^ (k + 1) ≤ 2 ^ (k + 1) * (K * y) :=
            mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
        _ ≤ 2 ^ (k + 1) * (K * (y * Θ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK.le) (by positivity)
        _ = 2 ^ (k + 1) * K * (y * Θ) := by ring
    calc (h + 1) * β = h * β + β := by ring
      _ ≤ 2 ^ (k + 1) * (y * Θ) + 2 ^ (k + 1) * K * (y * Θ) := by rw [b1]; linarith
      _ = (2 ^ (k + 1) + 2 ^ (k + 1) * K) * (y * Θ) := by ring
  calc _ ≤ (4 * 2 ^ (k + 1) + 1) * C * (y * Θ) + (2 ^ (k + 1) + 2 ^ (k + 1) * K) * (y * Θ) :=
        add_le_add ht1 ht2
    _ = ((4 * 2 ^ (k + 1) + 1) * C + 2 ^ (k + 1) + 2 ^ (k + 1) * K) * y * Θ := by ring

end ElliottHalberstam
