/-
Bounds for `∑ (log n)^j n^{-s}` off the real axis.
-/
import ElliottHalberstam.DirichletSeriesBounds
import ElliottHalberstam.ThetaForm
import ElliottHalberstam.LogDerivBounds

/-!
# The derivatives of `ζ` near `Re s = 1`, away from the pole

For `Re s > 1` and `|Im s| ≥ 1` (`exists_norm_LSeries_logPow_le`):

`|∑ (log n)^j n^{-s}| ≤ C_j (1 + log |s|)^{j+1}`.

This is `norm_LSeries_one_le` of the Elliott–Halberstam folder with a weight `(log n)^j`.
The sum up to `N ≈ |s|²` is bounded trivially; beyond `N` each term `(log n)^j n^{-s}` is
compared with `∫ₙ^{n+1} (log u)^j u^{-s} du`, using the antiderivative `logPrim` defined by
`logPrim₀ = u^{1-s}/(1-s)`,
`logPrim_{j+1} = (log u)^{j+1} u^{1-s}/(1-s) − (j+1)/(1-s) · logPrim_j`.
-/

open Finset Filter Topology

namespace ThreePrimes

open ElliottHalberstam

/-- An antiderivative of `(log u)^j u^{-s}`. -/
noncomputable def logPrim (s : ℂ) : ℕ → ℝ → ℂ
  | 0, u => (u : ℂ) ^ (1 - s) / (1 - s)
  | j + 1, u => ((Real.log u : ℝ) : ℂ) ^ (j + 1) * (u : ℂ) ^ (1 - s) / (1 - s) -
      ((j + 1 : ℕ) : ℂ) / (1 - s) * logPrim s j u

theorem hasDerivAt_cpow_one_sub {s : ℂ} {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (1 - s)) ((1 - s) * (u : ℂ) ^ (-s)) u := by
  have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := 1 - s)
    (Or.inl (by simpa using hu))).comp_ofReal
  simp only [id_eq, mul_one] at h
  rwa [show (1 : ℂ) - s - 1 = -s by ring] at h

theorem cpow_one_sub_eq {s : ℂ} {u : ℝ} (hu : 0 < u) :
    (u : ℂ) ^ (1 - s) = (u : ℂ) * (u : ℂ) ^ (-s) := by
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [sub_eq_add_neg, Complex.cpow_add _ _ hu', Complex.cpow_one]

theorem hasDerivAt_logPrim {s : ℂ} (hs1 : s ≠ 1) (j : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (logPrim s j) (logPowCpow j s u) u := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  induction j with
  | zero =>
    have h := (hasDerivAt_cpow_one_sub (s := s) hu).div_const (1 - s)
    have e : (1 - s) * (u : ℂ) ^ (-s) / (1 - s) = logPowCpow 0 s u := by
      rw [logPowCpow, pow_zero, one_mul]; field_simp
    rw [e] at h
    exact h
  | succ j ih =>
    have hl : HasDerivAt (fun y : ℝ ↦ ((Real.log y : ℝ) : ℂ) ^ (j + 1))
        (((j + 1 : ℕ) : ℂ) * ((Real.log u : ℝ) : ℂ) ^ j * ((u⁻¹ : ℝ) : ℂ)) u := by
      have := ((Real.hasDerivAt_log hu.ne').ofReal_comp).fun_pow (j + 1)
      simpa using this
    have h := ((hl.mul (hasDerivAt_cpow_one_sub (s := s) hu)).div_const (1 - s)).sub
      (ih.const_mul (((j + 1 : ℕ) : ℂ) / (1 - s)))
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have e : (((j + 1 : ℕ) : ℂ) * ((Real.log u : ℝ) : ℂ) ^ j * ((u⁻¹ : ℝ) : ℂ) *
          (u : ℂ) ^ (1 - s) + ((Real.log u : ℝ) : ℂ) ^ (j + 1) * ((1 - s) * (u : ℂ) ^ (-s))) /
          (1 - s) - ((j + 1 : ℕ) : ℂ) / (1 - s) * logPowCpow j s u =
        logPowCpow (j + 1) s u := by
      rw [cpow_one_sub_eq hu, logPowCpow, logPowCpow]
      push_cast
      field_simp
      ring
    rw [e] at h
    exact h

theorem norm_cpow_one_sub_le {s : ℂ} (_hs : 1 ≤ s.re) {u : ℝ} (hu : 1 ≤ u) :
    ‖(u : ℂ) ^ (1 - s)‖ = u ^ (1 - s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp

/-- `|logPrim_j(u)| ≤ (j+1)! (1 + log u)^j u^{1-σ}` when `|s − 1| ≥ 1`. -/
theorem norm_logPrim_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : 1 ≤ ‖s - 1‖) (j : ℕ) {u : ℝ}
    (hu : 1 ≤ u) :
    ‖logPrim s j u‖ ≤ (j + 1).factorial * (1 + Real.log u) ^ j * u ^ (1 - s.re) := by
  have hlog := Real.log_nonneg hu
  have h1s : 1 ≤ ‖1 - s‖ := by rwa [← norm_neg, neg_sub]
  have hpow0 : 0 ≤ u ^ (1 - s.re) := Real.rpow_nonneg (by linarith) _
  induction j with
  | zero =>
    simp only [logPrim, norm_div, norm_cpow_one_sub_le hs hu, Nat.factorial, pow_zero]
    simpa using div_le_self hpow0 h1s
  | succ j ih =>
    simp only [logPrim]
    refine (norm_sub_le _ _).trans ?_
    have hA : ‖((Real.log u : ℝ) : ℂ) ^ (j + 1) * (u : ℂ) ^ (1 - s) / (1 - s)‖ ≤
        (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog,
        norm_cpow_one_sub_le hs hu, div_le_iff₀ (by linarith)]
      have : Real.log u ^ (j + 1) ≤ (1 + Real.log u) ^ (j + 1) :=
        pow_le_pow_left₀ hlog (by linarith) _
      have h0 : 0 ≤ (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this hpow0]
    have hB : ‖((j + 1 : ℕ) : ℂ) / (1 - s) * logPrim s j u‖ ≤
        (j + 1) * ((j + 1).factorial * (1 + Real.log u) ^ j * u ^ (1 - s.re)) := by
      rw [norm_mul, norm_div, Complex.norm_natCast]
      have : ((j + 1 : ℕ) : ℝ) / ‖1 - s‖ ≤ (j + 1) := by
        rw [div_le_iff₀ (by linarith)]; push_cast; nlinarith
      exact mul_le_mul this ih (norm_nonneg _) (by positivity)
    have hfac : ((j + 1 + 1).factorial : ℝ) = (j + 2) * (j + 1).factorial := by
      push_cast [Nat.factorial_succ]; ring
    have hf1 : (1 : ℝ) ≤ (j + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hl1 : (1 + Real.log u) ^ j ≤ (1 + Real.log u) ^ (j + 1) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    rw [hfac]
    have hX : 0 ≤ (1 + Real.log u) ^ j * u ^ (1 - s.re) := by positivity
    have hY : (1 + Real.log u) ^ j * u ^ (1 - s.re) ≤ (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) :=
      mul_le_mul_of_nonneg_right hl1 hpow0
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    calc _ ≤ (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) +
          (j + 1) * ((j + 1).factorial * (1 + Real.log u) ^ j * u ^ (1 - s.re)) := add_le_add hA hB
      _ ≤ (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) +
          (j + 1) * ((j + 1).factorial * ((1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re))) := by
          refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ (j + 2) * (j + 1).factorial * (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) := by
          have hZ : 0 ≤ (1 + Real.log u) ^ (j + 1) * u ^ (1 - s.re) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hf1 hZ]

/-- One step of the comparison with the integral. -/
theorem norm_logPrim_succ_sub_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) (j : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    ‖logPrim s j ((n : ℝ) + 1) - logPrim s j n - logPowCpow j s n‖ ≤
      (j + ‖s‖) * (2 + Real.log n) ^ j / (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set Lc : ℝ := (j + ‖s‖) * (2 + Real.log n) ^ j / (n : ℝ) ^ 2 with hLc
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun u : ℝ ↦ logPrim s j u - (u : ℂ) * logPowCpow j s n) (s := Set.Icc (n : ℝ) (n + 1))
    (C := Lc)
    (fun u hu ↦ ((hasDerivAt_logPrim hs1 j (hn0.trans_le hu.1)).sub
      (((hasDerivAt_id (u : ℂ)).comp_ofReal).mul_const _)).hasDerivWithinAt) ?_
    (convex_Icc _ _) (x := (n : ℝ)) (y := (n : ℝ) + 1) ⟨le_refl _, by linarith⟩
    ⟨by linarith, le_refl _⟩
  · have e : logPrim s j ((n : ℝ) + 1) - logPrim s j n - logPowCpow j s n
        = logPrim s j ((n : ℝ) + 1) - (((n : ℝ) + 1 : ℝ) : ℂ) * logPowCpow j s n
          - (logPrim s j n - ((n : ℝ) : ℂ) * logPowCpow j s n) := by
      push_cast; ring
    rw [e]
    simpa using key
  · intro u hu
    have h := norm_logPowCpow_sub_le j hs hn (x := (n : ℝ)) (y := u) ⟨le_refl _, by linarith⟩ hu
    have hu' : ‖u - (n : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
    have h0 : 0 ≤ Lc := by positivity
    simp only [one_mul] at h ⊢
    exact h.trans (by nlinarith)

theorem term_logPow_eq (j : ℕ) (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n = logPowCpow j s n := by
  rw [LSeries.term_def, if_neg hn, logPowCpow, Complex.ofReal_natCast, Complex.cpow_neg,
    div_eq_mul_inv]

theorem LSeriesSummable_logPow (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s := by
  have h : (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) = LSeries.logMul^[j] (1 : ℕ → ℂ) := by
    funext n; rw [logMul_iterate_apply]; simp
  rw [h]
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  rw [LSeries.absicssaOfAbsConv_logPowMul, LSeries.abscissaOfAbsConv_one]
  exact_mod_cast hs

set_option maxHeartbeats 1000000 in
/-- **The log-weighted zeta series off the real axis.**  For `Re s > 1`, `|Im s| ≥ 1`,
`|∑ (log n)^j n^{-s}| ≤ C (1 + log |s|)^{j+1}`. -/
theorem exists_norm_LSeries_logPow_le (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, 1 < s.re → 1 ≤ |s.im| →
      ‖LSeries (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ C * (1 + Real.log ‖s‖) ^ (j + 1) := by
  obtain ⟨K, hK1, hK⟩ := exists_pow_log_le_sqrt j
  set A0 : ℝ := 4 * K ^ 2 * (j + 1) ^ 2 + 1 with hA0
  have hA01 : 1 ≤ A0 := by rw [hA0]; nlinarith [sq_nonneg (K * (j + 1))]
  set c0 : ℝ := Real.log (2 * A0) + 2 with hc0
  have hc01 : 1 ≤ c0 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * A0 by linarith); rw [hc0]; linarith
  set C : ℝ := c0 ^ j * (2 * c0) + (j + 1).factorial * (2 * c0) ^ j + 1 with hC
  refine ⟨C, by positivity, fun s hs hsim ↦ ?_⟩
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hsim
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hs1n : 1 ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero] at this; linarith
  set Λs : ℝ := 1 + Real.log ‖s‖ with hΛs
  have hΛs1 : 1 ≤ Λs := by have := Real.log_nonneg hsn; rw [hΛs]; linarith
  -- the cut-off
  set N : ℕ := ⌈(2 * K * (j + ‖s‖)) ^ 2⌉₊ with hN
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hNle : (2 * K * (j + ‖s‖)) ^ 2 ≤ N := Nat.le_ceil _
  have hNlt : (N : ℝ) < (2 * K * (j + ‖s‖)) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2K : 1 ≤ 2 * K * (j + ‖s‖) := by nlinarith
  have hN1' : (1 : ℝ) ≤ N := by nlinarith
  have hN1 : 1 ≤ N := by exact_mod_cast hN1'
  have hsqrtN : 2 * K * (j + ‖s‖) ≤ √(N : ℝ) := Real.le_sqrt_of_sq_le hNle
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
  -- `log (N + 1) ≤ c0 Λs`
  have hNA : (N : ℝ) + 1 ≤ 2 * A0 * ‖s‖ ^ 2 := by
    have h1 : (j : ℝ) + ‖s‖ ≤ (j + 1) * ‖s‖ := by nlinarith
    have h2 : (2 * K * (j + ‖s‖)) ^ 2 ≤ 4 * K ^ 2 * (j + 1) ^ 2 * ‖s‖ ^ 2 := by
      have : 0 ≤ (j : ℝ) + ‖s‖ := by linarith
      calc (2 * K * (j + ‖s‖)) ^ 2 = 4 * K ^ 2 * ((j : ℝ) + ‖s‖) ^ 2 := by ring
        _ ≤ 4 * K ^ 2 * ((j + 1) * ‖s‖) ^ 2 := by gcongr
        _ = 4 * K ^ 2 * (j + 1) ^ 2 * ‖s‖ ^ 2 := by ring
    have h3 : (1 : ℝ) ≤ ‖s‖ ^ 2 := by nlinarith
    rw [hA0]; nlinarith
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ c0 * Λs := by
    have h1 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * A0 * ‖s‖ ^ 2) :=
      Real.log_le_log (by linarith) hNA
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have hl0 : 0 ≤ Real.log ‖s‖ := Real.log_nonneg hsn
    have : Real.log (2 * A0) + 2 * Real.log ‖s‖ ≤ c0 * Λs := by
      rw [hc0, hΛs]; nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * A0 by linarith)]
    push_cast at h1; linarith
  have hlogN : Real.log N ≤ c0 * Λs :=
    (Real.log_le_log (by linarith) (by linarith)).trans hlogN1
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1'
  -- the bound for the partial sums
  have hterm : ∀ n : ℕ, n ≠ 0 →
      LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n = logPowCpow j s n :=
    fun n hn ↦ term_logPow_eq j s hn
  set B : ℝ := Real.log N ^ j * (1 + Real.log N) +
    (j + 1).factorial * (1 + Real.log ((N : ℝ) + 1)) ^ j + 1 with hB
  set E : ℕ → ℝ := fun M ↦ (j + 1).factorial * (1 + Real.log M) ^ j * (M : ℝ) ^ (1 - s.re)
    with hE
  have hhead : ∑ n ∈ range (N + 1), ‖LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n‖
      ≤ Real.log N ^ j * (1 + Real.log N) := by
    rw [sum_range_succ', LSeries.term_zero, norm_zero, add_zero]
    calc ∑ i ∈ range N, ‖LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s (i + 1)‖
        ≤ ∑ i ∈ range N, Real.log N ^ j * ((i : ℝ) + 1)⁻¹ := by
          refine sum_le_sum fun i hi ↦ ?_
          have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by
            have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
          rw [hterm _ (Nat.succ_ne_zero i), norm_logPowCpow j s (by push_cast; linarith)]
          have hiN : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (mem_range.1 hi)
          push_cast at hiN ⊢
          have hl0 : 0 ≤ Real.log ((i : ℝ) + 1) := Real.log_nonneg hi1
          refine mul_le_mul (pow_le_pow_left₀ hl0 (Real.log_le_log (by linarith) hiN) j) ?_
            (by positivity) (by positivity)
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hi1 (by linarith)
      _ = Real.log N ^ j * (harmonic N : ℝ) := by
          rw [← mul_sum]; congr 1; simp [harmonic]
      _ ≤ Real.log N ^ j * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
  have hpart : ∀ M, N + 1 ≤ M →
      ‖∑ n ∈ range M, LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n‖ ≤ B + E M := by
    intro M hM
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (N + 1)) hM]
    have h1 : ‖∑ n ∈ Ico 0 (N + 1), LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n‖
        ≤ Real.log N ^ j * (1 + Real.log N) := by
      rw [← range_eq_Ico]; exact (norm_sum_le _ _).trans hhead
    have hcongr : ∑ n ∈ Ico (N + 1) M, LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n
        = ∑ n ∈ Ico (N + 1) M, logPowCpow j s n :=
      sum_congr rfl fun n hn ↦ hterm n (by have := (mem_Ico.1 hn).1; omega)
    rw [hcongr]
    have e : ∑ n ∈ Ico (N + 1) M, logPowCpow j s n
        = logPrim s j M - logPrim s j (N + 1 : ℕ)
          - ∑ n ∈ Ico (N + 1) M, (logPrim s j ((n : ℝ) + 1) - logPrim s j n - logPowCpow j s n) := by
      have := sum_Ico_sub (fun n : ℕ ↦ logPrim s j n) hM
      simp only [Nat.cast_add, Nat.cast_one] at this
      rw [sum_sub_distrib, this]
      push_cast; ring
    rw [e]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have h2 : ‖logPrim s j M‖ ≤ E M := norm_logPrim_le hs.le hs1n j hM1
    have h3 : ‖logPrim s j (N + 1 : ℕ)‖ ≤ (j + 1).factorial * (1 + Real.log ((N : ℝ) + 1)) ^ j := by
      have h := norm_logPrim_le hs.le hs1n j (u := ((N + 1 : ℕ) : ℝ)) (by push_cast; linarith)
      have hp : ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by push_cast; linarith) (by linarith)
      push_cast at h hp ⊢
      have h0 : 0 ≤ ((j + 1).factorial : ℝ) * (1 + Real.log ((N : ℝ) + 1)) ^ j := by
        have : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
        positivity
      exact h.trans (by nlinarith)
    have h4 : ‖∑ n ∈ Ico (N + 1) M,
        (logPrim s j ((n : ℝ) + 1) - logPrim s j n - logPowCpow j s n)‖ ≤ 1 := by
      calc _ ≤ ∑ n ∈ Ico (N + 1) M, (j + ‖s‖) * (K * (√(n : ℝ) / (n : ℝ) ^ 2)) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
            have hn1 : 1 ≤ n := by have := (mem_Ico.1 hn).1; omega
            have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
            refine (norm_logPrim_succ_sub_le hs.le hs1 j hn1).trans ?_
            have := hK n hn1'
            rw [mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right this (by positivity)
        _ = (j + ‖s‖) * K * ∑ n ∈ Ico (N + 1) M, √(n : ℝ) / (n : ℝ) ^ 2 := by
            rw [mul_sum]; refine sum_congr rfl fun n _ ↦ ?_; ring
        _ ≤ (j + ‖s‖) * K * (2 / √(N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h5 : ∑ n ∈ Ico (N + 1) M, √(n : ℝ) / (n : ℝ) ^ 2 ≤
                ∑ n ∈ Ico (N + 1) (M + 1), √(n : ℝ) / (n : ℝ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (Nat.le_succ M))
                (fun _ _ _ ↦ by positivity)
            have := sum_sqrt_div_sq_le N M hN1 (by omega)
            have h6 : 0 ≤ 1 / √(M : ℝ) := by positivity
            rw [div_eq_mul_one_div]; linarith
        _ ≤ 1 := by
            rw [← mul_div_assoc, div_le_iff₀ hsN]; linarith
    calc _ ≤ ‖∑ n ∈ Ico 0 (N + 1), LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n‖ +
          (‖logPrim s j M‖ + ‖logPrim s j (N + 1 : ℕ)‖ + 1) := by
          refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
          refine (norm_sub_le _ _).trans ?_
          refine add_le_add ((norm_sub_le _ _)) h4
      _ ≤ Real.log N ^ j * (1 + Real.log N) +
          (E M + (j + 1).factorial * (1 + Real.log ((N : ℝ) + 1)) ^ j + 1) := by
          gcongr
      _ = B + E M := by rw [hB]; ring
  -- `E M → 0`
  have hEt : Tendsto E atTop (𝓝 0) := by
    set δ : ℝ := (s.re - 1) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
        have := (tendsto_rpow_neg_atTop (y := s.re - 1) (by linarith)).comp
          tendsto_natCast_atTop_atTop
        refine this.congr fun M ↦ ?_
        simp only [Function.comp_apply, neg_sub]
      simpa [hE] using this
    obtain ⟨K', hK', hK'b⟩ := exists_polylog_le_rpow (B := (j : ℝ)) (δ := δ)
      (by exact_mod_cast hj) hδ0
    have hg : Tendsto (fun M : ℕ ↦ (j + 1).factorial * K' * (M : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop hδ0).comp tendsto_natCast_atTop_atTop).const_mul
        ((j + 1).factorial * K')
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun M ↦ ?_) ?_ hg
    · simp only [hE]
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM; simp
        positivity
      · have : 0 ≤ Real.log M := Real.log_natCast_nonneg M
        positivity
    · filter_upwards [eventually_ge_atTop 1] with M hM
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have h1 := hK'b M hM1
      rw [Real.rpow_natCast] at h1
      have h2 : (1 + Real.log M) ^ j ≤ (2 + Real.log M) ^ j :=
        pow_le_pow_left₀ (by have := Real.log_nonneg hM1; linarith) (by linarith) j
      simp only [hE]
      have h3 : (M : ℝ) ^ δ * (M : ℝ) ^ (1 - s.re) = (M : ℝ) ^ (-δ) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; rw [hδ]; ring
      have hp : 0 ≤ (M : ℝ) ^ (1 - s.re) := Real.rpow_nonneg (by linarith) _
      calc ((j + 1).factorial : ℝ) * (1 + Real.log M) ^ j * (M : ℝ) ^ (1 - s.re)
          ≤ (j + 1).factorial * (K' * (M : ℝ) ^ δ) * (M : ℝ) ^ (1 - s.re) := by
            gcongr; exact h2.trans h1
        _ = (j + 1).factorial * K' * ((M : ℝ) ^ δ * (M : ℝ) ^ (1 - s.re)) := by ring
        _ = (j + 1).factorial * K' * (M : ℝ) ^ (-δ) := by rw [h3]
  -- pass to the limit
  have hsum := (LSeriesSummable_logPow j hs).hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun M ↦ ‖∑ n ∈ range M,
      LSeries.term (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s n‖ - E M) atTop
      (𝓝 (‖LSeries (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s‖ - 0)) :=
    hsum.norm.sub hEt
  have hLB : ‖LSeries (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ B := by
    have := le_of_tendsto (b := B) hlim (by
      filter_upwards [eventually_ge_atTop (N + 1)] with M hM
      have := hpart M hM; linarith)
    simpa using this
  refine hLB.trans ?_
  -- `B ≤ C Λs^{j+1}`
  have hΛpow : Λs ^ j ≤ Λs ^ (j + 1) := pow_le_pow_right₀ hΛs1 (by omega)
  have b1 : Real.log N ^ j * (1 + Real.log N) ≤ c0 ^ j * (2 * c0) * Λs ^ (j + 1) := by
    have h1 : Real.log N ^ j ≤ (c0 * Λs) ^ j := pow_le_pow_left₀ hlogN0 hlogN j
    have h2 : 1 + Real.log N ≤ 2 * c0 * Λs := by nlinarith
    calc Real.log N ^ j * (1 + Real.log N) ≤ (c0 * Λs) ^ j * (2 * c0 * Λs) :=
          mul_le_mul h1 h2 (by linarith) (by positivity)
      _ = c0 ^ j * (2 * c0) * Λs ^ (j + 1) := by ring_nf
  have b2 : ((j + 1).factorial : ℝ) * (1 + Real.log ((N : ℝ) + 1)) ^ j ≤
      (j + 1).factorial * (2 * c0) ^ j * Λs ^ (j + 1) := by
    have hl0 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    have h1 : (1 + Real.log ((N : ℝ) + 1)) ^ j ≤ (2 * c0 * Λs) ^ j :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) j
    calc ((j + 1).factorial : ℝ) * (1 + Real.log ((N : ℝ) + 1)) ^ j
        ≤ (j + 1).factorial * (2 * c0 * Λs) ^ j := by gcongr
      _ = (j + 1).factorial * (2 * c0) ^ j * Λs ^ j := by ring_nf
      _ ≤ (j + 1).factorial * (2 * c0) ^ j * Λs ^ (j + 1) := by gcongr
  have b3 : (1 : ℝ) ≤ Λs ^ (j + 1) := one_le_pow₀ hΛs1
  rw [hB, hC]
  nlinarith

end ThreePrimes
