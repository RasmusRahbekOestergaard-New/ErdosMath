/-
The Dirichlet series of `(Λ − 1)(log)^k` on `1 < Re s ≤ 2`.
-/
import ThreePrimes.ZetaPole
import ThreePrimes.ZetaLogSeries
import ElliottHalberstam.SmoothedSums

/-!
# A bound for `∑ (Λ(n) − 1)(log n)^k n^{-s}` on `1 < Re s ≤ 2`

Write `σ = Re s`.  For every `k` there is `M` with (`exists_norm_LSeries_vmSubLog_le`)

`|∑ (Λ(n) − 1) (log n)^k n^{-s}| ≤ M ((1 + log(k + 1 + |s|))^3 (σ − 1)^{-3/4})^{k+1}`.

Near the pole (`|Im s| ≤ 1`) this is `exists_norm_LSeries_vmSub_le_of_im_le`.  For `|Im s| ≥ 1`
the two pieces are bounded separately: `∑ Λ(n) (log n)^k n^{-s}` by the Leibniz-rule bound of
the Elliott–Halberstam folder for the trivial character mod `1` (with the lower bound for `|ζ|`
there and `exists_norm_LSeries_logPow_le` for the derivatives of `ζ`), and `∑ (log n)^k n^{-s}`
by `exists_norm_LSeries_logPow_le`.
-/

open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

open ElliottHalberstam

/-- The coefficients `(Λ(n) − 1)(log n)^k`. -/
noncomputable def vmSubLog (k : ℕ) (n : ℕ) : ℂ := ((Λ n : ℂ) - 1) * ((Real.log n : ℝ) : ℂ) ^ k

theorem one_char_apply (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton _)

theorem LSeriesSummable_vmLog_one (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s := by
  refine (LSeriesSummable_congr s fun {n} _ ↦ ?_).1 (LSeriesSummable_vmLog k (1 : DirichletCharacter ℂ 1) hs)
  rw [vmLog, one_char_apply, one_mul]

theorem LSeriesSummable_vmSubLog (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (vmSubLog k) s := by
  have h := (LSeriesSummable_vmLog_one k hs).sub (LSeriesSummable_logPow k hs)
  refine (LSeriesSummable_congr s fun {n} _ ↦ ?_).1 h
  simp only [Pi.sub_apply, vmSubLog]; ring

theorem LSeries_vmSubLog_eq (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (vmSubLog k) s = LSeries (fun n : ℕ ↦ (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s -
      LSeries (fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ k) s := by
  rw [← LSeries_sub (LSeriesSummable_vmLog_one k hs) (LSeriesSummable_logPow k hs)]
  congr 1; funext n; simp only [Pi.sub_apply, vmSubLog]; ring

/-- `|∑ Λ(n)(log n)^k n^{-s}| ≪ ((1 + log |s|)^3 (σ − 1)^{-3/4})^{k+1}` for `|Im s| ≥ 1`. -/
theorem exists_norm_LSeries_vmLog_one_le (k : ℕ) :
    ∃ M > (0 : ℝ), ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖LSeries (fun n : ℕ ↦ (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s‖
        ≤ M * ((1 + Real.log ‖s‖) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ))) ^ (k + 1) := by
  obtain ⟨c, hc1, hc⟩ := exists_norm_LSeries_vonMangoldt_logPow_le k
  obtain ⟨cl, hcl, hlow⟩ := exists_le_norm_LSeries_of_sq_eq_one
  choose Cj hCj hj using exists_norm_LSeries_logPow_le
  set C' : ℝ := 1 + ∑ j ∈ range (k + 2), Cj j with hC'
  have hC'j : ∀ j ≤ k + 1, Cj j ≤ C' := by
    intro j hj'
    have : Cj j ≤ ∑ j ∈ range (k + 2), Cj j :=
      single_le_sum (fun i _ ↦ (hCj i).le) (mem_range.2 (by omega))
    rw [hC']; linarith
  have hC'1 : 1 ≤ C' := by
    have : 0 ≤ ∑ j ∈ range (k + 2), Cj j := sum_nonneg fun i _ ↦ (hCj i).le
    rw [hC']; linarith
  set c' : ℝ := min cl 1 with hc'
  have hc'0 : 0 < c' := lt_min hcl one_pos
  refine ⟨c * (C' ^ 2 / c') ^ (k + 1), by positivity, fun s hs hs2 hsim ↦ ?_⟩
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  set Λs : ℝ := 1 + Real.log ‖s‖ with hΛs
  have hΛs1 : 1 ≤ Λs := by have := Real.log_nonneg hsn; rw [hΛs]; linarith
  have hx : 0 < s.re - 1 := by linarith
  have hx1 : s.re - 1 ≤ 1 := by linarith
  have hxp : 0 < (s.re - 1) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have hxp1 : (s.re - 1) ^ (3 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hx.le hx1 (by norm_num)
  set δ : ℝ := c' * (s.re - 1) ^ (3 / 4 : ℝ) / Λs with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by linarith)]
    have : c' ≤ 1 := min_le_right _ _
    nlinarith
  have hL := hlow 1 (1 : DirichletCharacter ℂ 1) (one_pow 2) s hs hs2 1 one_pos le_rfl hsim
  simp only [Nat.cast_one, one_mul, mul_one] at hL
  have hδL : δ ≤ ‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ 1) n) s‖ := by
    refine le_trans ?_ hL
    rw [hδ]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hxp.le)
      (by linarith)
  set P : ℝ := C' * Λs with hP
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le hC'1 hΛs1
  have hW : ∀ j ≤ k + 1, ‖LSeries (fun n ↦ (1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
      ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ P ^ (j + 1) := by
    intro j hj'
    have e : (fun n : ℕ ↦ (1 : DirichletCharacter ℂ 1) (n : ZMod 1) * ((Real.log n : ℝ) : ℂ) ^ j)
        = fun n : ℕ ↦ ((Real.log n : ℝ) : ℂ) ^ j := by
      funext n; rw [one_char_apply, one_mul]
    rw [e]
    refine (hj j s hs hsim).trans ?_
    rw [hP, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc Cj j ≤ C' := hC'j j hj'
      _ ≤ C' ^ (j + 1) := le_self_pow₀ hC'1 (by omega)
  have h := hc 1 (1 : DirichletCharacter ℂ 1) s hs P δ hP1 hδ0 hδ1 hδL hW
  have e : (fun n : ℕ ↦ (1 : DirichletCharacter ℂ 1) (n : ZMod 1) * (Λ n : ℂ) *
      ((Real.log n : ℝ) : ℂ) ^ k) = fun n : ℕ ↦ (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k := by
    funext n; rw [one_char_apply, one_mul]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  have hΛ0 : Λs ≠ 0 := by linarith
  have hx0 : (s.re - 1) ^ (3 / 4 : ℝ) ≠ 0 := hxp.ne'
  rw [hP, hδ, Real.rpow_neg hx.le, mul_assoc, ← mul_pow]
  congr 2
  field_simp

/-- **The Dirichlet series of `(Λ − 1)(log)^k`.** -/
theorem exists_norm_LSeries_vmSubLog_le (k : ℕ) :
    ∃ M > (0 : ℝ), ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      ‖LSeries (vmSubLog k) s‖
        ≤ M * ((1 + Real.log ((k + 1 : ℕ) + ‖s‖)) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ))) ^ (k + 1) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_LSeries_vmSub_le_of_im_le k 1
  obtain ⟨M₁, hM₁, h₁⟩ := exists_norm_LSeries_vmLog_one_le k
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_LSeries_logPow_le k
  refine ⟨|C₀| + M₁ + C₂, by have := abs_nonneg C₀; linarith, fun s hs hs2 ↦ ?_⟩
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hx : 0 < s.re - 1 := by linarith
  have hx1 : s.re - 1 ≤ 1 := by linarith
  have hk0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlog : Real.log ‖s‖ ≤ Real.log ((k + 1 : ℕ) + ‖s‖) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog0 := Real.log_nonneg hsn
  set T : ℝ := (1 + Real.log ((k + 1 : ℕ) + ‖s‖)) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ)) with hT
  have hX1 : 1 ≤ (s.re - 1) ^ (-(3 / 4 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by norm_num)
  have hT1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hX1
  have hTp : 1 ≤ T ^ (k + 1) := one_le_pow₀ hT1
  set T' : ℝ := (1 + Real.log ‖s‖) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ)) with hT'
  have hT'T : T' ≤ T := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hT'0 : 0 ≤ T' := by positivity
  rcases le_or_gt |s.im| 1 with him | him
  · have := hC₀ s hs hs2 him
    have e : (fun n : ℕ ↦ ((Λ n : ℂ) - 1) * ((Real.log n : ℝ) : ℂ) ^ k) = vmSubLog k := rfl
    rw [e] at this
    calc _ ≤ |C₀| := this.trans (le_abs_self _)
      _ ≤ (|C₀| + M₁ + C₂) * 1 := by linarith
      _ ≤ (|C₀| + M₁ + C₂) * T ^ (k + 1) := mul_le_mul_of_nonneg_left hTp (by positivity)
  · rw [LSeries_vmSubLog_eq k hs]
    refine (norm_sub_le _ _).trans ?_
    have a1 := h₁ s hs hs2 him.le
    have a2 := h₂ s hs him.le
    have b1 : M₁ * T' ^ (k + 1) ≤ M₁ * T ^ (k + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT'0 hT'T _) hM₁.le
    have b2 : (1 + Real.log ‖s‖) ^ (k + 1) ≤ T ^ (k + 1) := by
      refine pow_le_pow_left₀ (by linarith) ?_ _
      calc 1 + Real.log ‖s‖ ≤ (1 + Real.log ‖s‖) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
        _ ≤ (1 + Real.log ((k + 1 : ℕ) + ‖s‖)) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        _ ≤ T := le_mul_of_one_le_right (pow_nonneg (by linarith) 3) hX1
    have b3 : 0 ≤ |C₀| * T ^ (k + 1) := mul_nonneg (abs_nonneg _) (by linarith)
    calc _ ≤ M₁ * T' ^ (k + 1) + C₂ * (1 + Real.log ‖s‖) ^ (k + 1) := add_le_add a1 a2
      _ ≤ M₁ * T ^ (k + 1) + C₂ * T ^ (k + 1) :=
          add_le_add b1 (mul_le_mul_of_nonneg_left b2 hC₂.le)
      _ ≤ (|C₀| + M₁ + C₂) * T ^ (k + 1) := by nlinarith

end ThreePrimes
