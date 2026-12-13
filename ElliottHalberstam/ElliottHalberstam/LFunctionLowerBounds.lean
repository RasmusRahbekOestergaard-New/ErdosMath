/-
Lower bounds for Dirichlet L-functions to the right of `Re s = 1`.
-/
import ElliottHalberstam.DirichletSeriesBounds

/-!
# Lower bounds for `|L(s, χ)|` for `Re s > 1`

Write `σ = Re s`, `t = Im s`, and let `χ` be a non-principal character mod `q`.

* `exists_le_norm_LSeries_of_sq_ne_one`: if `χ² ≠ 1` then, for `1 < σ ≤ 2`,
  `|L(s, χ)| ≥ c (σ − 1)^{3/4} / (1 + log (q |s|))`.
* `exists_le_norm_LSeries_of_sq_eq_one`: if `χ² = 1` and `|t| ≥ τ` with `0 < τ ≤ 1`, then
  `|L(s, χ)| ≥ c (σ − 1)^{3/4} τ / (1 + log (q |s|))`.
* `exists_norm_LFunction_one_sub_le`: `|L(s, χ) − L(1, χ)| ≤ C |s − 1| (1 + log q)²` for
  `1 < σ ≤ 2`, `|t| ≤ 1`.
* `SiegelStatement`: Siegel's theorem, `L(1, χ) ≥ c(ε) q^{-ε}` for real `χ`.  It is a statement
  in this file; it is proved in `SiegelTheorem.lean`.
* `exists_le_norm_LSeries_of_siegel`: assuming `SiegelStatement`, for every `ε > 0` there is
  `c > 0` with `|L(s, χ)| ≥ c (σ − 1)^{3/4} q^{-ε} / (1 + log (q |s|))` for every non-principal
  `χ` mod `q` and every `s` with `1 < σ ≤ 2` and `σ − 1 ≤ c q^{-ε}`.

The first two come from the inequality `|L(σ, χ₀)|³ |L(σ + it, χ)|⁴ |L(σ + 2it, χ²)| ≥ 1`
(`DirichletCharacter.norm_LSeries_product_ge_one` in Mathlib) and the upper bounds of
`ElliottHalberstam.DirichletSeriesBounds`.
-/

open Finset Filter Topology

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- `|L(s, χ)| ≤ C (1 + log (q |s|))` for non-principal `χ` and `Re s ≥ 1`. -/
theorem exists_norm_LSeries_char_le₀ :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 ≤ s.re →
      ‖LSeries (fun n : ℕ ↦ χ n) s‖ ≤ C * (1 + Real.log (q * ‖s‖)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_LSeries_char_le 0
  refine ⟨max C 1, le_max_right _ _, fun q _ χ hχ s hs ↦ ?_⟩
  have h' := h q χ hχ s hs
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, pow_one] at h'
  have hsn : 1 ≤ ‖s‖ := hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have : 0 ≤ Real.log (q * ‖s‖) := Real.log_nonneg (by nlinarith)
  exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))

/-- `|L(σ, χ₀)| ≤ C (1 + log q)/(σ − 1)` for `1 < σ ≤ 2`. -/
theorem exists_norm_LSeries_principal_real_le :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (x : ℝ), 0 < x → x ≤ 1 →
      ‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ q) n) (1 + x)‖
        ≤ C * (1 + Real.log q) / x := by
  obtain ⟨C, hC, h⟩ := exists_norm_LSeries_principal_le
  refine ⟨2 + 2 * C, by linarith, fun q _ x hx hx1 ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hlogq := Real.log_nonneg hq1
  have h' := h q (1 + x) (by simp; linarith)
  have e1 : ‖(1 + (x : ℂ)) - 1‖ = x := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have e2 : ‖(1 + (x : ℂ))‖ = 1 + x := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  rw [e1, e2] at h'
  have hlog : Real.log (q * (1 + x)) ≤ 1 + Real.log q := by
    have h1 : Real.log (q * (1 + x)) ≤ Real.log (q * Real.exp 1) :=
      Real.log_le_log (by nlinarith) (mul_le_mul_of_nonneg_left
        (by have := Real.add_one_le_exp (1 : ℝ); linarith) (by linarith))
    rw [Real.log_mul (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at h1
    linarith
  rw [div_eq_mul_inv]
  have hxinv : 1 ≤ x⁻¹ := (one_le_inv₀ hx).2 hx1
  have hbig : C * (1 + Real.log (q * (1 + x))) ≤ 2 * C * (1 + Real.log q) := by nlinarith
  calc _ ≤ 2 / x + C * (1 + Real.log (q * (1 + x))) := h'
    _ ≤ 2 * x⁻¹ + 2 * C * (1 + Real.log q) * x⁻¹ := by
        rw [div_eq_mul_inv]
        have : 0 ≤ 2 * C * (1 + Real.log q) := by positivity
        nlinarith
    _ ≤ (2 + 2 * C) * (1 + Real.log q) * x⁻¹ := by
        have : 0 ≤ x⁻¹ := by positivity
        nlinarith

/-- Rewriting `s` in the form used by Mathlib's 3-4-1 inequality. -/
theorem eq_one_add_add (s : ℂ) :
    s = 1 + ((s.re - 1 : ℝ) : ℂ) + Complex.I * (s.im : ℂ) := by
  apply Complex.ext <;> simp

theorem norm_one_add_add_two_le (s : ℂ) :
    ‖1 + ((s.re - 1 : ℝ) : ℂ) + 2 * Complex.I * (s.im : ℂ)‖ ≤ 2 * ‖s‖ := by
  have e : 1 + ((s.re - 1 : ℝ) : ℂ) + 2 * Complex.I * (s.im : ℂ)
      = s + Complex.I * (s.im : ℂ) := by
    conv_rhs => rw [eq_one_add_add s]
    simp; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith [Complex.abs_im_le_norm s]

/-- The arithmetic behind the 3-4-1 argument. -/
theorem le_of_three_four_one {P L R a b T x κ c : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (h : 1 ≤ P ^ 3 * L ^ 4 * R) (hx : 0 < x) (hT : 1 ≤ T) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hPa : P ≤ a * T / x) (hRb : R ≤ b * T / κ)
    (hc : c = 1 / (a * b)) :
    c * x ^ (3 / 4 : ℝ) * κ / T ≤ L := by
  have hT0 : 0 < T := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by rw [hc]; positivity
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hL ?_
  have hx34 : (x ^ (3 / 4 : ℝ)) ^ 4 = x ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hP3 : P ^ 3 ≤ (a * T / x) ^ 3 := pow_le_pow_left₀ hP hPa 3
  have hbound : 1 ≤ (a * T / x) ^ 3 * L ^ 4 * (b * T / κ) := by
    have hL4 : 0 ≤ L ^ 4 := by positivity
    calc 1 ≤ P ^ 3 * L ^ 4 * R := h
      _ ≤ (a * T / x) ^ 3 * L ^ 4 * (b * T / κ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hP3 hL4) hRb hR (by positivity)
  have hrew : (a * T / x) ^ 3 * L ^ 4 * (b * T / κ) = L ^ 4 * (a ^ 3 * b * T ^ 4 / (x ^ 3 * κ)) := by
    field_simp
  rw [hrew] at hbound
  have hpos : 0 < a ^ 3 * b * T ^ 4 / (x ^ 3 * κ) := by positivity
  have hL4 : x ^ 3 * κ / (a ^ 3 * b * T ^ 4) ≤ L ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := hbound
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at this
    linarith
  refine le_trans ?_ hL4
  rw [div_pow, mul_pow, mul_pow, hx34, hc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hκ4 : κ ^ 4 ≤ κ := by
    calc κ ^ 4 = κ * κ ^ 3 := by ring
      _ ≤ κ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hκ.le hκ1) hκ.le
      _ = κ := mul_one κ
  have hab : a ^ 3 * b ≤ (a * b) ^ 4 := by
    have h1 : a ^ 3 ≤ a ^ 4 := pow_le_pow_right₀ ha (by norm_num)
    have h2 : b ≤ b ^ 4 := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ 4 := pow_le_pow_right₀ hb (by norm_num)
    rw [mul_pow]
    exact mul_le_mul h1 h2 hb0.le (by positivity)
  have hx3 : 0 < x ^ 3 := by positivity
  have hT4 : 0 < T ^ 4 := by positivity
  rw [one_div, inv_pow]
  have key : (a * b) ^ 4 * (x ^ 3 * κ) - (a ^ 3 * b) * (x ^ 3 * κ ^ 4) ≥ 0 := by
    have : (a ^ 3 * b) * (x ^ 3 * κ ^ 4) ≤ (a * b) ^ 4 * (x ^ 3 * κ) :=
      mul_le_mul hab (mul_le_mul_of_nonneg_left hκ4 hx3.le) (by positivity) (by positivity)
    linarith
  have hab0 : 0 < (a * b) ^ 4 := by positivity
  calc ((a * b) ^ 4)⁻¹ * x ^ 3 * κ ^ 4 * (a ^ 3 * b * T ^ 4)
      = ((a * b) ^ 4)⁻¹ * ((a ^ 3 * b) * (x ^ 3 * κ ^ 4)) * T ^ 4 := by ring
    _ ≤ ((a * b) ^ 4)⁻¹ * ((a * b) ^ 4 * (x ^ 3 * κ)) * T ^ 4 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hT4.le
        linarith
    _ = x ^ 3 * κ * T ^ 4 := by field_simp

/-- `1 + log (q |s'|) ≤ 2 (1 + log (q |s|))` when `1 ≤ |s'| ≤ 2 |s|`. -/
theorem one_add_log_le_two_mul {q : ℕ} [NeZero q] {r r' : ℝ} (hr1 : 1 ≤ r) (hr' : 1 ≤ r')
    (h : r' ≤ 2 * r) :
    1 + Real.log (q * r') ≤ 2 * (1 + Real.log (q * r)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hr : 0 < r := by linarith
  have h1 : Real.log (q * r') ≤ Real.log (2 * (q * r)) :=
    Real.log_le_log (by nlinarith) (by nlinarith)
  rw [Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num)
    (mul_pos (show (0 : ℝ) < q by linarith) hr).ne'] at h1
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h3 : 0 ≤ Real.log (q * r) := Real.log_nonneg (by nlinarith)
  linarith

/-- **Lower bound for `L(s, χ)` when `χ²` is non-principal.** -/
theorem exists_le_norm_LSeries_of_sq_ne_one :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      c * (s.re - 1) ^ (3 / 4 : ℝ) / (1 + Real.log (q * ‖s‖))
        ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_LSeries_char_le₀
  obtain ⟨Cp, hCp, hp⟩ := exists_norm_LSeries_principal_real_le
  refine ⟨1 / (Cp * (2 * C₀)), by positivity, fun q _ χ hχ2 s hs hs2 ↦ ?_⟩
  have hx : 0 < s.re - 1 := by linarith
  have hx1 : s.re - 1 ≤ 1 := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hlog0 : 0 ≤ Real.log (q * ‖s‖) := Real.log_nonneg (by nlinarith)
  set T : ℝ := 1 + Real.log (q * ‖s‖) with hT
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have h341 := DirichletCharacter.norm_LSeries_product_ge_one χ hx s.im
  rw [← eq_one_add_add s, norm_mul, norm_mul, norm_pow, norm_pow] at h341
  set s' : ℂ := 1 + ((s.re - 1 : ℝ) : ℂ) + 2 * Complex.I * (s.im : ℂ) with hs'
  have hs're : s'.re = s.re := by simp [hs']
  have hs'n : 1 ≤ ‖s'‖ := by
    have := (le_abs_self _).trans (Complex.abs_re_le_norm s'); rw [hs're] at this; linarith
  have hPa : ‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ q) n) (1 + ((s.re - 1 : ℝ) : ℂ))‖
      ≤ Cp * T / (s.re - 1) := by
    refine (hp q _ hx hx1).trans (div_le_div_of_nonneg_right ?_ hx.le)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : Real.log q ≤ Real.log (q * ‖s‖) := Real.log_le_log (by linarith) (by nlinarith)
    rw [hT]; linarith
  have hRb : ‖LSeries (fun n : ℕ ↦ (χ ^ 2 : DirichletCharacter ℂ q) n) s'‖
      ≤ 2 * C₀ * T / 1 := by
    refine (h₀ q (χ ^ 2) hχ2 s' (by rw [hs're]; exact hs.le)).trans ?_
    have := one_add_log_le_two_mul (q := q) hsn hs'n (norm_one_add_add_two_le s)
    rw [div_one]
    have hC0 : 0 ≤ C₀ := by linarith
    nlinarith
  have key := le_of_three_four_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h341 hx hT1
    hCp (show 1 ≤ 2 * C₀ by linarith) one_pos le_rfl hPa hRb rfl
  rw [mul_one] at key
  exact key

/-- **Lower bound for `L(s, χ)` for real `χ`, away from the real axis.** -/
theorem exists_le_norm_LSeries_of_sq_eq_one :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → τ ≤ |s.im| →
      c * (s.re - 1) ^ (3 / 4 : ℝ) * τ / (1 + Real.log (q * ‖s‖))
        ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_norm_LSeries_principal_le
  obtain ⟨Cp, hCp, hp⟩ := exists_norm_LSeries_principal_real_le
  refine ⟨1 / (Cp * (1 + 2 * C₀)), by positivity, fun q _ χ hχ2 s hs hs2 τ hτ hτ1 hτt ↦ ?_⟩
  have hx : 0 < s.re - 1 := by linarith
  have hx1 : s.re - 1 ≤ 1 := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hlog0 : 0 ≤ Real.log (q * ‖s‖) := Real.log_nonneg (by nlinarith)
  set T : ℝ := 1 + Real.log (q * ‖s‖) with hT
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have h341 := DirichletCharacter.norm_LSeries_product_ge_one χ hx s.im
  rw [← eq_one_add_add s, norm_mul, norm_mul, norm_pow, norm_pow, hχ2] at h341
  set s' : ℂ := 1 + ((s.re - 1 : ℝ) : ℂ) + 2 * Complex.I * (s.im : ℂ) with hs'
  have hs're : s'.re = s.re := by simp [hs']
  have hs'im : (s' - 1).im = 2 * s.im := by simp [hs']
  have hs'n : 1 ≤ ‖s'‖ := by
    have := (le_abs_self _).trans (Complex.abs_re_le_norm s'); rw [hs're] at this; linarith
  have hs'1 : 2 * τ ≤ ‖s' - 1‖ := by
    have := Complex.abs_im_le_norm (s' - 1)
    rw [hs'im, abs_mul, abs_two] at this
    linarith
  have hPa : ‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ q) n) (1 + ((s.re - 1 : ℝ) : ℂ))‖
      ≤ Cp * T / (s.re - 1) := by
    refine (hp q _ hx hx1).trans (div_le_div_of_nonneg_right ?_ hx.le)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : Real.log q ≤ Real.log (q * ‖s‖) := Real.log_le_log (by linarith) (by nlinarith)
    rw [hT]; linarith
  have hRb : ‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ q) n) s'‖
      ≤ (1 + 2 * C₀) * T / τ := by
    refine (h₀ q s' (by rw [hs're]; exact hs)).trans ?_
    have h1 := one_add_log_le_two_mul (q := q) hsn hs'n (norm_one_add_add_two_le s)
    have h2 : 2 / ‖s' - 1‖ ≤ 1 / τ := by
      rw [div_le_div_iff₀ (by linarith) hτ]; linarith
    have h3 : C₀ * (1 + Real.log (q * ‖s'‖)) ≤ 2 * C₀ * T := by nlinarith
    have h4 : 2 * C₀ * T ≤ 2 * C₀ * T / τ := by
      rw [le_div_iff₀ hτ]
      have : 0 ≤ 2 * C₀ * T := by positivity
      nlinarith
    have h5 : 1 / τ ≤ T / τ := div_le_div_of_nonneg_right hT1 hτ.le
    calc 2 / ‖s' - 1‖ + C₀ * (1 + Real.log (q * ‖s'‖)) ≤ T / τ + 2 * C₀ * T / τ := by linarith
      _ = (1 + 2 * C₀) * T / τ := by ring
  exact le_of_three_four_one (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) h341 hx hT1
    hCp (show 1 ≤ 1 + 2 * C₀ by linarith) hτ hτ1 hPa hRb rfl

/-- **`L(s, χ)` is Lipschitz near `s = 1`**, with constant `C (1 + log q)²`. -/
theorem exists_norm_LFunction_one_sub_le :
    ∃ C ≥ (1 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ 1 →
      ‖LSeries (fun n : ℕ ↦ χ n) s - DirichletCharacter.LFunction χ 1‖
        ≤ C * ‖s - 1‖ * (1 + Real.log q) ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_LSeries_char_le 1
  refine ⟨max (16 * C₁) 1, le_max_right _ _, fun q _ χ hχ s hs hs2 him ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hlogq := Real.log_nonneg hq1
  set f : ℕ → ℂ := fun n : ℕ ↦ χ n with hf
  set Cd : ℝ := 16 * C₁ * (1 + Real.log q) ^ 2 with hCd
  set U : Set ℂ := {z | 1 < z.re} ∩ Metric.closedBall 0 3 with hU
  have hUc : Convex ℝ U := (convex_halfSpace_re_gt 1).inter (convex_closedBall 0 3)
  have hderiv : ∀ z ∈ U, HasDerivWithinAt (LSeries f) (-LSeries (LSeries.logMul f) z) U z := by
    intro z hz
    refine (LSeries_hasDerivAt ?_).hasDerivWithinAt
    rw [hf, DirichletCharacter.absicssaOfAbsConv_eq_one (NeZero.ne q) χ]
    exact_mod_cast hz.1
  have hbound : ∀ z ∈ U, ‖-LSeries (LSeries.logMul f) z‖ ≤ Cd := by
    intro z hz
    rw [norm_neg]
    have hcongr : LSeries (LSeries.logMul f) z
        = LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ 1) z :=
      LSeries_congr (fun {n} _ ↦ by simp [LSeries.logMul, hf, Complex.natCast_log, mul_comm]) z
    rw [hcongr]
    have hz3 : ‖z‖ ≤ 3 := by simpa using hz.2
    have h := h₁ q χ hχ z hz.1.le
    have hlog : Real.log (q * ((1 : ℕ) + ‖z‖)) ≤ 3 + Real.log q := by
      have h1 : Real.log (q * ((1 : ℕ) + ‖z‖)) ≤ Real.log (4 * q) := by
        refine Real.log_le_log (by have := norm_nonneg z; push_cast; nlinarith) ?_
        push_cast; nlinarith
      rw [Real.log_mul (show (4 : ℝ) ≠ 0 by norm_num)
        (show (q : ℝ) ≠ 0 by linarith)] at h1
      have h4 : Real.log 4 ≤ 3 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
      linarith
    have hlog0 : 0 ≤ Real.log (q * ((1 : ℕ) + ‖z‖)) :=
      Real.log_nonneg (by have := norm_nonneg z; push_cast; nlinarith)
    have hsq : (1 + Real.log (q * ((1 : ℕ) + ‖z‖))) ^ (1 + 1) ≤ (4 * (1 + Real.log q)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc _ ≤ C₁ * (1 + Real.log (q * ((1 : ℕ) + ‖z‖))) ^ (1 + 1) := h
      _ ≤ C₁ * (4 * (1 + Real.log q)) ^ 2 := mul_le_mul_of_nonneg_left hsq hC₁.le
      _ = Cd := by rw [hCd]; ring
  have hsU : s ∈ U := by
    refine ⟨hs, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have := Complex.norm_le_abs_re_add_abs_im s
    have : |s.re| ≤ 2 := by rw [abs_of_pos (by linarith)]; exact hs2
    linarith
  have hlip : ∀ σ' : ℝ, 1 < σ' → σ' ≤ 2 →
      ‖LSeries f s - LSeries f σ'‖ ≤ Cd * ‖s - σ'‖ := by
    intro σ' h1 h2
    refine hUc.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound ⟨?_, ?_⟩ hsU
    · simpa using h1
    · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]; linarith
  have hcont : Tendsto (fun σ' : ℝ ↦ ‖LSeries f s - DirichletCharacter.LFunction χ (σ' : ℂ)‖)
      (𝓝[>] 1) (𝓝 ‖LSeries f s - DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ)‖) :=
    ((continuous_const.sub ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)).norm.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hcont2 : Tendsto (fun σ' : ℝ ↦ Cd * ‖s - (σ' : ℂ)‖) (𝓝[>] 1)
      (𝓝 (Cd * ‖s - ((1 : ℝ) : ℂ)‖)) :=
    ((continuous_const.mul (continuous_const.sub Complex.continuous_ofReal).norm).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ σ' : ℝ in 𝓝[>] (1 : ℝ),
      ‖LSeries f s - DirichletCharacter.LFunction χ (σ' : ℂ)‖ ≤ Cd * ‖s - (σ' : ℂ)‖ := by
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with σ' hσ'
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hσ'.1)]
    exact hlip σ' hσ'.1 hσ'.2
  have hfin := le_of_tendsto_of_tendsto hcont hcont2 hev
  rw [Complex.ofReal_one] at hfin
  refine hfin.trans ?_
  rw [hCd]
  have h0 : 0 ≤ ‖s - 1‖ * (1 + Real.log q) ^ 2 := by positivity
  calc 16 * C₁ * (1 + Real.log q) ^ 2 * ‖s - 1‖
      = 16 * C₁ * (‖s - 1‖ * (1 + Real.log q) ^ 2) := by ring
    _ ≤ max (16 * C₁) 1 * (‖s - 1‖ * (1 + Real.log q) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ = max (16 * C₁) 1 * ‖s - 1‖ * (1 + Real.log q) ^ 2 := by ring

/-- **Siegel's theorem** (a statement; proved in `SiegelTheorem.lean`, `siegel`): for every `ε > 0` there is `c > 0` such
that `L(1, χ) ≥ c q^{-ε}` for every real non-principal character `χ` mod `q`. -/
def SiegelStatement : Prop :=
  ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ ≠ 1 → χ ^ 2 = 1 → c * (q : ℝ) ^ (-ε) ≤ ‖DirichletCharacter.LFunction χ 1‖

/-- **Lower bound for `L(s, χ)` for all non-principal `χ`, assuming Siegel's theorem.** -/
theorem exists_le_norm_LSeries_of_siegel (hS : SiegelStatement) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → s.re - 1 ≤ c * (q : ℝ) ^ (-ε) →
      c * (s.re - 1) ^ (3 / 4 : ℝ) * (q : ℝ) ^ (-ε) / (1 + Real.log (q * ‖s‖))
        ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_le_norm_LSeries_of_sq_ne_one
  obtain ⟨c₂, hc₂, h₂⟩ := exists_le_norm_LSeries_of_sq_eq_one
  obtain ⟨CL, hCL, hL⟩ := exists_norm_LFunction_one_sub_le
  obtain ⟨c₀, hc₀, h₀⟩ := hS (ε / 2) (by linarith)
  obtain ⟨K, hK, hKb⟩ := exists_polylog_le_rpow (B := 2) (δ := ε / 2) (by norm_num) (by linarith)
  set c₀' : ℝ := min c₀ 1 with hc₀'
  have hc₀'0 : 0 < c₀' := lt_min hc₀ one_pos
  have hc₀'1 : c₀' ≤ 1 := min_le_right _ _
  set K' : ℝ := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  set ρ : ℝ := c₀' / (4 * CL * K') with hρ
  have hCL0 : 0 < CL := by linarith
  have hK'0 : 0 < K' := by linarith
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    have : 1 ≤ CL * K' := one_le_mul_of_one_le_of_one_le hCL hK'1
    rw [hρ, div_le_one (by positivity)]; linarith
  have hρeq : 4 * ρ * CL * K' = c₀' := by rw [hρ]; field_simp
  set c : ℝ := min c₁ (min (c₂ * ρ) (min (c₀' / 2) ρ)) with hc
  have hc0 : 0 < c := by
    rw [hc]; exact lt_min hc₁ (lt_min (by positivity) (lt_min (by positivity) hρ0))
  have hcc₁ : c ≤ c₁ := min_le_left _ _
  have hcc₂ : c ≤ c₂ * ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hcc₀ : c ≤ c₀' / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcρ : c ≤ ρ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c, hc0, fun q _ χ hχ s hs hs2 hsc ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hlog0 : 0 ≤ Real.log (q * ‖s‖) := Real.log_nonneg (by nlinarith)
  set T : ℝ := 1 + Real.log (q * ‖s‖) with hT
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have hT0 : 0 < T := by linarith
  set X : ℝ := (s.re - 1) ^ (3 / 4 : ℝ) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos (by linarith) _
  have hX1 : X ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
  set Qh : ℝ := (q : ℝ) ^ (-(ε / 2)) with hQh
  set Q : ℝ := (q : ℝ) ^ (-ε) with hQ
  have hQh0 : 0 < Qh := Real.rpow_pos_of_pos hq0 _
  have hQh1 : Qh ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
  have hQeq : Q = Qh * Qh := by
    rw [hQ, hQh, ← Real.rpow_add hq0]; congr 1; ring
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hq0 _
  have hQQh : Q ≤ Qh := by rw [hQeq]; exact mul_le_of_le_one_left hQh0.le hQh1
  have hQ1 : Q ≤ 1 := hQQh.trans hQh1
  have hρQ1 : ρ * Q ≤ 1 := mul_le_one₀ hρ1 hQ0.le hQ1
  by_cases hχ2 : χ ^ 2 = 1
  · by_cases ht : ρ * Q ≤ |s.im|
    · -- away from the real axis
      have h := h₂ q χ hχ2 s hs hs2 (ρ * Q) (by positivity) hρQ1 ht
      refine le_trans ?_ h
      refine div_le_div_of_nonneg_right ?_ hT0.le
      calc c * X * Q ≤ (c₂ * ρ) * X * Q :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc₂ hX0.le) hQ0.le
        _ = c₂ * X * (ρ * Q) := by ring
    · -- near the real axis
      rw [not_le] at ht
      have him : |s.im| ≤ 1 := by linarith
      have hLip := hL q χ hχ s hs hs2 him
      have hSieg := h₀ q χ hχ hχ2
      rw [← hQh] at hSieg
      have hs1 : ‖s - 1‖ ≤ 2 * ρ * Q := by
        have h1 := Complex.norm_le_abs_re_add_abs_im (s - 1)
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h1
        rw [abs_of_pos (by linarith)] at h1
        have : c * Q ≤ ρ * Q := mul_le_mul_of_nonneg_right hcρ hQ0.le
        linarith
      set G : ℝ := (q : ℝ) ^ (ε / 2) with hG
      have hG0 : 0 < G := Real.rpow_pos_of_pos hq0 _
      have hGQh : G * Qh = 1 := by
        rw [hG, hQh, ← Real.rpow_add hq0]; simp
      have hlogsq : (1 + Real.log q) ^ 2 ≤ K' * G := by
        have h := hKb q hq1
        rw [Real.rpow_two] at h
        have hl := Real.log_nonneg hq1
        calc (1 + Real.log q) ^ 2 ≤ (2 + Real.log q) ^ 2 :=
              pow_le_pow_left₀ (by linarith) (by linarith) 2
          _ ≤ K * G := h
          _ ≤ K' * G := mul_le_mul_of_nonneg_right (le_max_left _ _) hG0.le
      have hD : ‖LSeries (fun n : ℕ ↦ χ n) s - DirichletCharacter.LFunction χ 1‖
          ≤ c₀' * Qh / 2 := by
        calc _ ≤ CL * ‖s - 1‖ * (1 + Real.log q) ^ 2 := hLip
          _ ≤ CL * (2 * ρ * Q) * (K' * G) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hs1 hCL0.le) hlogsq (by positivity)
                (by positivity)
          _ = (4 * ρ * CL * K') * (Qh * (G * Qh)) / 2 := by rw [hQeq]; ring
          _ = c₀' * Qh / 2 := by rw [hρeq, hGQh, mul_one]
      have hrev : ‖DirichletCharacter.LFunction χ 1‖
          - ‖LSeries (fun n : ℕ ↦ χ n) s - DirichletCharacter.LFunction χ 1‖
          ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by
        have := norm_sub_norm_le (DirichletCharacter.LFunction χ 1) (LSeries (fun n : ℕ ↦ χ n) s)
        rw [norm_sub_rev] at this
        linarith
      have hc₀Qh : c₀' * Qh ≤ c₀ * Qh := mul_le_mul_of_nonneg_right (min_le_left _ _) hQh0.le
      have hlow : c₀' * Qh / 2 ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by linarith
      refine le_trans ?_ hlow
      rw [div_le_iff₀ hT0]
      have h1 : c * X * Q ≤ c₀' / 2 * Qh := by
        calc c * X * Q ≤ c₀' / 2 * 1 * Qh :=
              mul_le_mul (mul_le_mul hcc₀ hX1 hX0.le (by positivity)) hQQh hQ0.le (by positivity)
          _ = c₀' / 2 * Qh := by ring
      have h2 : c₀' * Qh / 2 ≤ c₀' * Qh / 2 * T := by
        have : 0 ≤ c₀' * Qh / 2 := by positivity
        exact le_mul_of_one_le_right this hT1
      linarith
  · have h := h₁ q χ hχ2 s hs hs2
    refine le_trans ?_ h
    refine div_le_div_of_nonneg_right ?_ hT0.le
    calc c * X * Q ≤ c₁ * X * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcc₁ hX0.le) hQ1 hQ0.le (by positivity)
      _ = c₁ * X := mul_one _

end ElliottHalberstam
