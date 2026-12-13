/-
Bounds for Dirichlet series of periodic sequences of mean zero, to the right of `Re s = 1`.
-/
import ElliottHalberstam.CharacterSums
import ElliottHalberstam.ThetaForm

/-!
# Dirichlet series of periodic sequences near the line `Re s = 1`

Let `f` be a function on `ZMod q` with `∑ f = 0` and `|f| ≤ 1` (for example a non-principal
Dirichlet character).  For `Re s ≥ 1` and every `j`,

`|∑ₙ f(n) (log n)^j n^{-s}| ≤ C_j (1 + log (q (j + |s|)))^(j+1)`

(`exists_norm_LSeries_periodic_le`), with `C_j` independent of `q`, `f` and `s`.  The series is
absolutely convergent only for `Re s > 1`, and the bound does not degenerate as `Re s → 1`.

The proof is partial summation: the terms up to `N ≈ (q |s|)²` are bounded trivially, and the tail
is bounded using that the partial sums of `f` are at most `q`.
-/

open Finset

namespace ElliottHalberstam

/-! ### Abel summation with complex weights -/

/-- Summation by parts. -/
theorem sum_mul_eq_abel (c g : ℕ → ℂ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Ico a b, c n * g n = (∑ n ∈ Ico a b, c n) * g b
      - ∑ n ∈ Ico a b, (∑ m ∈ Ico a (n + 1), c m) * (g (n + 1) - g n) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    simp only [sum_Ico_succ_top hab, ih]
    ring

/-- Abel's inequality: if the partial sums of `c` from `a` are at most `B`, then
`|∑_{a ≤ n < b} c_n g_n| ≤ B (|g_b| + ∑ |g_{n+1} − g_n|)`. -/
theorem norm_sum_mul_le_abel (c g : ℕ → ℂ) (B : ℝ) (a b : ℕ) (hab : a ≤ b)
    (hB : ∀ k, ‖∑ n ∈ Ico a k, c n‖ ≤ B) :
    ‖∑ n ∈ Ico a b, c n * g n‖ ≤ B * (‖g b‖ + ∑ n ∈ Ico a b, ‖g (n + 1) - g n‖) := by
  rw [sum_mul_eq_abel c g a b hab, mul_add, mul_sum]
  refine (norm_sub_le _ _).trans
    (add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)))
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB b) (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB (n + 1)) (norm_nonneg _)

/-! ### Partial sums of a periodic sequence of mean zero -/

section Periodic

variable {q : ℕ} [NeZero q]

/-- A `q`-periodic sequence of mean zero and absolute value at most `1` has partial sums over
`[a, a + L)` at most `q`. -/
theorem norm_sum_periodic_Ico_add_le (f : ZMod q → ℂ) (h0 : ∑ i, f i = 0)
    (h1 : ∀ i, ‖f i‖ ≤ 1) (a L : ℕ) : ‖∑ n ∈ Ico a (a + L), f (n : ZMod q)‖ ≤ q := by
  induction L using Nat.strong_induction_on generalizing a with
  | _ L ih =>
    by_cases hL : L < q
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Ico a (a + L), ‖f (n : ZMod q)‖ ≤ ∑ _n ∈ Ico a (a + L), (1 : ℝ) :=
            sum_le_sum fun n _ ↦ h1 _
        _ ≤ q := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
            exact_mod_cast (by omega : a + L - a ≤ q)
    · have hq : 0 < q := NeZero.pos q
      have h := ih (L - q) (by omega) (a + q)
      rw [← sum_Ico_consecutive _ (show a ≤ a + q by omega) (show a + q ≤ a + L by omega),
        sum_Ico_period f a, h0, zero_add]
      rwa [show a + q + (L - q) = a + L by omega] at h

/-- A `q`-periodic sequence of mean zero and absolute value at most `1` has all partial sums at
most `q`. -/
theorem norm_sum_periodic_Ico_le (f : ZMod q → ℂ) (h0 : ∑ i, f i = 0)
    (h1 : ∀ i, ‖f i‖ ≤ 1) (a b : ℕ) : ‖∑ n ∈ Ico a b, f (n : ZMod q)‖ ≤ q := by
  by_cases hab : a ≤ b
  · have h := norm_sum_periodic_Ico_add_le f h0 h1 a (b - a)
    rwa [show a + (b - a) = b by omega] at h
  · rw [Ico_eq_empty (by omega), sum_empty, norm_zero]
    exact Nat.cast_nonneg q

end Periodic

/-! ### The weight `(log u)^j u^{-s}` -/

/-- The weight `(log u)^j u^{-s}`. -/
noncomputable def logPowCpow (j : ℕ) (s : ℂ) (u : ℝ) : ℂ :=
  ((Real.log u : ℝ) : ℂ) ^ j * (u : ℂ) ^ (-s)

theorem hasDerivAt_logPowCpow (j : ℕ) (s : ℂ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (logPowCpow j s)
      ((j : ℂ) * ((Real.log u : ℝ) : ℂ) ^ (j - 1) * ((u⁻¹ : ℝ) : ℂ) * (u : ℂ) ^ (-s)
        + ((Real.log u : ℝ) : ℂ) ^ j * (-s * (u : ℂ) ^ (-s - 1))) u := by
  have h1 : HasDerivAt (fun y : ℝ ↦ ((Real.log y : ℝ) : ℂ) ^ j)
      ((j : ℂ) * ((Real.log u : ℝ) : ℂ) ^ (j - 1) * ((u⁻¹ : ℝ) : ℂ)) u :=
    ((Real.hasDerivAt_log hu.ne').ofReal_comp).pow j
  have h2 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-s - 1)) u := by
    have h := ((hasDerivAt_id (u : ℂ)).cpow_const (c := -s)
      (Or.inl (by simpa using hu))).comp_ofReal
    simpa using h
  exact h1.mul h2

theorem norm_logPowCpow (j : ℕ) (s : ℂ) {u : ℝ} (hu : 1 ≤ u) :
    ‖logPowCpow j s u‖ = Real.log u ^ j * u ^ (-s.re) := by
  have hu0 : 0 < u := by linarith
  rw [logPowCpow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hu), Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re]

/-- `log u ≤ 2 + log n` for `u ≤ n + 1`. -/
theorem log_le_two_add_log {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 < u) (hu : u ≤ n + 1) :
    Real.log u ≤ 2 + Real.log n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.log u ≤ Real.log (Real.exp 1 * n) := by
    refine Real.log_le_log hu0 (hu.trans ?_)
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp] at h1
  linarith

/-- The weight is Lipschitz on `[n, n + 1]`, with constant `(j + |s|) (2 + log n)^j / n²`. -/
theorem norm_logPowCpow_sub_le (j : ℕ) {s : ℂ} (hs : 1 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : x ∈ Set.Icc (n : ℝ) (n + 1)) (hy : y ∈ Set.Icc (n : ℝ) (n + 1)) :
    ‖logPowCpow j s y - logPowCpow j s x‖
      ≤ (j + ‖s‖) * (2 + Real.log n) ^ j / (n : ℝ) ^ 2 * ‖y - x‖ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set ℓ : ℝ := 2 + Real.log n with hℓ
  have hℓ1 : 1 ≤ ℓ := by have := Real.log_nonneg hn1; rw [hℓ]; linarith
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := logPowCpow j s) (s := Set.Icc (n : ℝ) (n + 1))
    (C := (j + ‖s‖) * ℓ ^ j / (n : ℝ) ^ 2)
    (fun u hu ↦ (hasDerivAt_logPowCpow j s (hn0.trans_le hu.1)).hasDerivWithinAt) ?_
    (convex_Icc _ _) hx hy
  · exact key
  · intro u hu
    have hu1 : 1 ≤ u := hn1.trans hu.1
    have hu0 : 0 < u := by linarith
    have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hlog : Real.log u ≤ ℓ := log_le_two_add_log hn hu0 hu.2
    have hpow : ∀ k ≤ j, ‖((Real.log u : ℝ) : ℂ) ^ k‖ ≤ ℓ ^ j := by
      intro k hk
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
      exact (pow_le_pow_left₀ hlog0 hlog k).trans (pow_le_pow_right₀ hℓ1 hk)
    have hinv : u⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hn0 hu.1
    have hinv0 : 0 < u⁻¹ := inv_pos.2 hu0
    have hc1 : ‖(u : ℂ) ^ (-s)‖ ≤ u⁻¹ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have hc2 : ‖(u : ℂ) ^ (-s - 1)‖ ≤ u⁻¹ * u⁻¹ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have : u⁻¹ * u⁻¹ = u ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hu0, Real.rpow_neg_one]
      rw [this]
      refine Real.rpow_le_rpow_of_exponent_le hu1 ?_
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
    have hsq : u⁻¹ * u⁻¹ ≤ 1 / (n : ℝ) ^ 2 := by
      have := mul_le_mul hinv hinv hinv0.le (inv_pos.2 hn0).le
      calc u⁻¹ * u⁻¹ ≤ (n : ℝ)⁻¹ * (n : ℝ)⁻¹ := this
        _ = 1 / (n : ℝ) ^ 2 := by field_simp
    have hℓj : 0 ≤ ℓ ^ j := by positivity
    have t1 : ‖(j : ℂ) * ((Real.log u : ℝ) : ℂ) ^ (j - 1) * ((u⁻¹ : ℝ) : ℂ) * (u : ℂ) ^ (-s)‖
        ≤ j * ℓ ^ j * (u⁻¹ * u⁻¹) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hinv0, mul_assoc, mul_assoc, mul_assoc (j : ℝ) (ℓ ^ j)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) j)
      exact mul_le_mul (hpow _ (Nat.sub_le j 1)) (mul_le_mul_of_nonneg_left hc1 hinv0.le)
        (by positivity) hℓj
    have t2 : ‖((Real.log u : ℝ) : ℂ) ^ j * (-s * (u : ℂ) ^ (-s - 1))‖
        ≤ ‖s‖ * ℓ ^ j * (u⁻¹ * u⁻¹) := by
      rw [norm_mul, norm_mul, norm_neg]
      calc ‖((Real.log u : ℝ) : ℂ) ^ j‖ * (‖s‖ * ‖(u : ℂ) ^ (-s - 1)‖)
          ≤ ℓ ^ j * (‖s‖ * (u⁻¹ * u⁻¹)) :=
            mul_le_mul (hpow j le_rfl) (mul_le_mul_of_nonneg_left hc2 (norm_nonneg _))
              (by positivity) hℓj
        _ = ‖s‖ * ℓ ^ j * (u⁻¹ * u⁻¹) := by ring
    calc _ ≤ j * ℓ ^ j * (u⁻¹ * u⁻¹) + ‖s‖ * ℓ ^ j * (u⁻¹ * u⁻¹) :=
          (norm_add_le _ _).trans (add_le_add t1 t2)
      _ = (j + ‖s‖) * ℓ ^ j * (u⁻¹ * u⁻¹) := by ring
      _ ≤ (j + ‖s‖) * ℓ ^ j * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (j + ‖s‖) * ℓ ^ j / (n : ℝ) ^ 2 := by ring

/-- The increment of the weight over `[n, n + 1]`. -/
theorem norm_logPowCpow_succ_sub_le (j : ℕ) {s : ℂ} (hs : 1 ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖logPowCpow j s ((n : ℝ) + 1) - logPowCpow j s n‖
      ≤ (j + ‖s‖) * (2 + Real.log n) ^ j / (n : ℝ) ^ 2 := by
  simpa using norm_logPowCpow_sub_le j hs hn (x := (n : ℝ)) (y := (n : ℝ) + 1)
    ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩

/-! ### A telescoping bound for `∑ n^{-3/2}` -/

theorem sqrt_div_sq_le {x : ℝ} (hx : 1 ≤ x) :
    √(x + 1) / (x + 1) ^ 2 ≤ 2 * (1 / √x - 1 / √(x + 1)) := by
  have hx0 : 0 < x := by linarith
  set a := √x with ha
  set b := √(x + 1) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 hx0
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = x := Real.sq_sqrt hx0.le
  have hb2 : b ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  rw [← hb2]
  have e1 : b / (b ^ 2) ^ 2 = 1 / b ^ 3 := by field_simp
  have e2 : 2 * (1 / a - 1 / b) = 2 * (b - a) / (a * b) := by field_simp
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (b - a) * (b + a) = 1 := by nlinarith
  have h2 : 1 ≤ 2 * (b - a) * b := by nlinarith [sq_nonneg (b - a)]
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg b), mul_le_mul_of_nonneg_right hab hb0.le]

theorem sum_sqrt_div_sq_le (a M : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) :
    ∑ n ∈ Ico (a + 1) (M + 1), √(n : ℝ) / (n : ℝ) ^ 2 ≤ 2 * (1 / √(a : ℝ) - 1 / √(M : ℝ)) := by
  induction M, haM using Nat.le_induction with
  | base => simp
  | succ M haM ih =>
    rw [sum_Ico_succ_top (by omega)]
    have hM : (1 : ℝ) ≤ M := by exact_mod_cast ha.trans haM
    have h := sqrt_div_sq_le hM
    push_cast
    linarith

/-! ### The main bound -/

theorem exists_pow_log_le_sqrt (j : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ j ≤ K * √x := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨1, le_rfl, fun x hx ↦ ?_⟩
    rw [pow_zero, one_mul]; exact Real.one_le_sqrt.2 hx
  · obtain ⟨K, hK, hKb⟩ := exists_polylog_le_rpow (B := (j : ℝ)) (δ := 1 / 2)
      (by exact_mod_cast hj) (by norm_num)
    refine ⟨max K 1, le_max_right _ _, fun x hx ↦ ?_⟩
    have h := hKb x hx
    rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

theorem norm_logPowCpow_le (j : ℕ) {s : ℂ} (hs : 1 ≤ s.re) {u : ℝ} (hu : 1 ≤ u) :
    ‖logPowCpow j s u‖ ≤ (2 + Real.log u) ^ j / u := by
  rw [norm_logPowCpow j s hu, div_eq_mul_inv, ← Real.rpow_neg_one]
  have h0 := Real.log_nonneg hu
  exact mul_le_mul (pow_le_pow_left₀ h0 (by linarith) j)
    (Real.rpow_le_rpow_of_exponent_le hu (by linarith)) (Real.rpow_nonneg (by linarith) _)
    (by positivity)

section Main

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem term_periodic_eq (f : ZMod q → ℂ) (j : ℕ) (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    LSeries.term (fun n ↦ f (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s n
      = f (n : ZMod q) * logPowCpow j s n := by
  rw [LSeries.term_def, if_neg hn, logPowCpow, Complex.ofReal_natCast, Complex.cpow_neg,
    div_eq_mul_inv, mul_assoc]

/-- The tail of the series from `N + 1`. -/
theorem norm_sum_tail_le (f : ZMod q → ℂ) (h0 : ∑ i, f i = 0) (h1 : ∀ i, ‖f i‖ ≤ 1) (j : ℕ)
    {s : ℂ} (hs : 1 ≤ s.re) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ j ≤ K * √x) {N M : ℕ} (hN : 1 ≤ N)
    (hNM : N + 1 ≤ M) :
    ‖∑ n ∈ Ico (N + 1) M, f (n : ZMod q) * logPowCpow j s n‖
      ≤ q * (3 * (j + ‖s‖) * K / √(N : ℝ)) := by
  set D : ℝ := j + ‖s‖ with hD
  have hs1 : 1 ≤ ‖s‖ := hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hD1 : 1 ≤ D := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; rw [hD]; linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast (by omega : N ≤ M)
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsNM : √(N : ℝ) ≤ √(M : ℝ) := Real.sqrt_le_sqrt hNM'
  have hinv : 1 / √(M : ℝ) ≤ 1 / √(N : ℝ) := one_div_le_one_div_of_le hsN hsNM
  have A := norm_sum_mul_le_abel (fun n ↦ f (n : ZMod q)) (fun n ↦ logPowCpow j s n) q (N + 1) M
    hNM (fun k ↦ norm_sum_periodic_Ico_le f h0 h1 _ k)
  refine A.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
  have hgM : ‖logPowCpow j s M‖ ≤ K * (1 / √(N : ℝ)) := by
    refine (norm_logPowCpow_le j hs hM1).trans ?_
    calc (2 + Real.log M) ^ j / (M : ℝ) ≤ K * √(M : ℝ) / M :=
          div_le_div_of_nonneg_right (hK _ hM1) (by linarith)
      _ = K * (1 / √(M : ℝ)) := by rw [mul_div_assoc, Real.sqrt_div_self']
      _ ≤ K * (1 / √(N : ℝ)) := mul_le_mul_of_nonneg_left hinv hK0
  have hsum : ∑ n ∈ Ico (N + 1) M, ‖logPowCpow j s (n + 1 : ℕ) - logPowCpow j s n‖
      ≤ D * K * (2 * (1 / √(N : ℝ))) := by
    calc ∑ n ∈ Ico (N + 1) M, ‖logPowCpow j s (n + 1 : ℕ) - logPowCpow j s n‖
        ≤ ∑ n ∈ Ico (N + 1) M, D * K * (√(n : ℝ) / (n : ℝ) ^ 2) := by
          refine sum_le_sum fun n hn ↦ ?_
          have hn1 : 1 ≤ n := by have := (mem_Ico.1 hn).1; omega
          have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          have h := norm_logPowCpow_succ_sub_le j hs hn1
          rw [Nat.cast_add, Nat.cast_one]
          refine h.trans ?_
          rw [hD.symm, mul_div_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hK _ hn1') (by positivity)
      _ = D * K * ∑ n ∈ Ico (N + 1) M, √(n : ℝ) / (n : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ D * K * ∑ n ∈ Ico (N + 1) (M + 1), √(n : ℝ) / (n : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (Nat.le_succ M))
            (fun _ _ _ ↦ by positivity)
      _ ≤ D * K * (2 * (1 / √(N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := sum_sqrt_div_sq_le N M hN (by omega)
          have h2 : 0 ≤ 1 / √(M : ℝ) := by positivity
          linarith
  have hKD : K * (1 / √(N : ℝ)) ≤ D * K * (1 / √(N : ℝ)) := by
    have : 0 ≤ K * (1 / √(N : ℝ)) := by positivity
    nlinarith
  calc ‖logPowCpow j s M‖ + ∑ n ∈ Ico (N + 1) M, ‖logPowCpow j s (n + 1 : ℕ) - logPowCpow j s n‖
      ≤ K * (1 / √(N : ℝ)) + D * K * (2 * (1 / √(N : ℝ))) := add_le_add hgM hsum
    _ = 3 * D * K / √(N : ℝ) + (K * (1 / √(N : ℝ)) - D * K * (1 / √(N : ℝ))) := by ring
    _ ≤ 3 * D * K / √(N : ℝ) := by linarith

/-- **Dirichlet series of a periodic sequence of mean zero near `Re s = 1`.**  For every `j`
there is a constant `C` such that for every modulus `q`, every `f : ZMod q → ℂ` with `∑ f = 0`
and `|f| ≤ 1`, and every `s` with `Re s ≥ 1`,
`|∑ₙ f(n) (log n)^j n^{-s}| ≤ C (1 + log (q (j + |s|)))^(j+1)`. -/
theorem exists_norm_LSeries_periodic_le (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℂ), ∑ i, f i = 0 → (∀ i, ‖f i‖ ≤ 1) →
      ∀ s : ℂ, 1 ≤ s.re →
      ‖LSeries (fun n ↦ f (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖
        ≤ C * (1 + Real.log (q * (j + ‖s‖))) ^ (j + 1) := by
  obtain ⟨K, hK1, hK⟩ := exists_pow_log_le_sqrt j
  have hK0 : 0 ≤ K := by linarith
  refine ⟨6 ^ (j + 1) + 2 * K, by positivity, fun q _ f h0 h1 s hs ↦ ?_⟩
  set F : ℕ → ℂ := fun n ↦ f (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j with hF
  set D : ℝ := j + ‖s‖ with hD
  have hs1 : 1 ≤ ‖s‖ := hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hD1 : 1 ≤ D := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; rw [hD]; linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hqD : 1 ≤ q * D := by nlinarith
  set N : ℕ := ⌈(2 * q * D) ^ 2⌉₊ with hN
  have hNle : (2 * q * D) ^ 2 ≤ N := Nat.le_ceil _
  have hNlt : (N : ℝ) < (2 * q * D) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN1' : (1 : ℝ) ≤ N := by nlinarith
  have hN1 : 1 ≤ N := by exact_mod_cast hN1'
  have hsqrt : 2 * q * D ≤ √(N : ℝ) := Real.le_sqrt_of_sq_le hNle
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
  set L : ℝ := 1 + Real.log (N + 1) with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N + 1 by linarith); rw [hL]; linarith
  set T : ℝ := 1 + Real.log (q * D) with hT
  have hT1 : 1 ≤ T := by have := Real.log_nonneg hqD; rw [hT]; linarith
  -- the terms up to `N`
  have hhead : ∑ n ∈ range (N + 1), ‖LSeries.term F s n‖ ≤ L ^ (j + 1) := by
    rw [sum_range_succ', LSeries.term_zero, norm_zero, add_zero]
    calc ∑ i ∈ range N, ‖LSeries.term F s (i + 1)‖
        ≤ ∑ i ∈ range N, L ^ j * ((i : ℝ) + 1)⁻¹ := by
          refine sum_le_sum fun i hi ↦ ?_
          have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ i + 1)
          have hiN : ((i + 1 : ℕ) : ℝ) ≤ N + 1 := by
            have := mem_range.1 hi
            exact_mod_cast (by omega : i + 1 ≤ N + 1)
          rw [hF, term_periodic_eq f j s (Nat.succ_ne_zero i), norm_mul,
            norm_logPowCpow j s hi1]
          have hlog : Real.log ((i + 1 : ℕ) : ℝ) ≤ L := by
            have := Real.log_le_log (by linarith) hiN
            rw [hL]; linarith
          have hpow : Real.log ((i + 1 : ℕ) : ℝ) ^ j ≤ L ^ j :=
            pow_le_pow_left₀ (Real.log_nonneg hi1) hlog j
          have hrp : ((i + 1 : ℕ) : ℝ) ^ (-s.re) ≤ ((i : ℝ) + 1)⁻¹ := by
            rw [← Real.rpow_neg_one, Nat.cast_add, Nat.cast_one]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hi1) (by linarith)
          calc ‖f ((i + 1 : ℕ) : ZMod q)‖ * (Real.log ((i + 1 : ℕ) : ℝ) ^ j
                * ((i + 1 : ℕ) : ℝ) ^ (-s.re))
              ≤ 1 * (L ^ j * ((i : ℝ) + 1)⁻¹) :=
                mul_le_mul (h1 _) (mul_le_mul hpow hrp (Real.rpow_nonneg (by linarith) _)
                  (by positivity)) (by positivity) zero_le_one
            _ = L ^ j * ((i : ℝ) + 1)⁻¹ := one_mul _
      _ = L ^ j * (harmonic N : ℝ) := by
          rw [← mul_sum]; simp [harmonic]
      _ ≤ L ^ j * L := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h := harmonic_le_one_add_log N
          have h2 : Real.log N ≤ Real.log (N + 1) := Real.log_le_log (by linarith) (by linarith)
          rw [hL]; linarith
      _ = L ^ (j + 1) := (pow_succ L j).symm
  -- all partial sums
  have hpart : ∀ M, ‖∑ n ∈ range M, LSeries.term F s n‖ ≤ L ^ (j + 1) + 2 * K := by
    intro M
    by_cases hM : M ≤ N + 1
    · calc ‖∑ n ∈ range M, LSeries.term F s n‖ ≤ ∑ n ∈ range M, ‖LSeries.term F s n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ range (N + 1), ‖LSeries.term F s n‖ :=
            sum_le_sum_of_subset_of_nonneg (range_mono hM) (fun _ _ _ ↦ norm_nonneg _)
        _ ≤ L ^ (j + 1) + 2 * K := by linarith
    · rw [not_le] at hM
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (N + 1)) hM.le]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← range_eq_Ico]; exact (norm_sum_le _ _).trans hhead
      · have hcongr : ∑ n ∈ Ico (N + 1) M, LSeries.term F s n
            = ∑ n ∈ Ico (N + 1) M, f (n : ZMod q) * logPowCpow j s n :=
          sum_congr rfl fun n hn ↦ by
            have := (mem_Ico.1 hn).1
            rw [hF, term_periodic_eq f j s (by omega)]
        rw [hcongr]
        refine (norm_sum_tail_le f h0 h1 j hs hK0 hK hN1 hM.le).trans ?_
        rw [← hD, ← mul_div_assoc, div_le_iff₀ hsN]
        nlinarith [mul_le_mul_of_nonneg_left hsqrt hK0]
  have hfinal : L ^ (j + 1) + 2 * K ≤ (6 ^ (j + 1) + 2 * K) * T ^ (j + 1) := by
    have hlog6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
    have hLT : L ≤ 6 * T := by
      have h1 : (N : ℝ) + 1 ≤ 6 * (q * D) ^ 2 := by nlinarith
      have h2 : Real.log (N + 1) ≤ Real.log (6 * (q * D) ^ 2) :=
        Real.log_le_log (by linarith) h1
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
      have h3 := Real.log_nonneg hqD
      push_cast at h2
      rw [hL, hT]; linarith
    have hT' : 1 ≤ T ^ (j + 1) := one_le_pow₀ hT1
    calc L ^ (j + 1) + 2 * K ≤ (6 * T) ^ (j + 1) + 2 * K * T ^ (j + 1) := by
          have := pow_le_pow_left₀ (by linarith) hLT (j + 1)
          nlinarith
      _ = (6 ^ (j + 1) + 2 * K) * T ^ (j + 1) := by rw [mul_pow]; ring
  refine le_trans ?_ hfinal
  by_cases hsum : Summable (LSeries.term F s)
  · exact le_of_tendsto' hsum.hasSum.tendsto_sum_nat.norm hpart
  · rw [LSeries, tsum_eq_zero_of_not_summable hsum, norm_zero]; positivity

/-- The bound for a non-principal Dirichlet character. -/
theorem exists_norm_LSeries_char_le (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 ≤ s.re →
      ‖LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖
        ≤ C * (1 + Real.log (q * (j + ‖s‖))) ^ (j + 1) := by
  obtain ⟨C, hC, h⟩ := exists_norm_LSeries_periodic_le j
  exact ⟨C, hC, fun q _ χ hχ s hs ↦
    h q (fun i ↦ χ i) (MulChar.sum_eq_zero_of_ne_one hχ) (fun i ↦ χ.norm_le_one i) s hs⟩

/-! ### The series `∑ n^{-s}` -/

/-- The antiderivative `u^{1-s}/(1-s)` of `u^{-s}`. -/
noncomputable def cpowPrim (s : ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ (1 - s) / (1 - s)

theorem hasDerivAt_cpowPrim {s : ℂ} (hs1 : s ≠ 1) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (cpowPrim s) ((u : ℂ) ^ (-s)) u := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have h := (((hasDerivAt_id (u : ℂ)).cpow_const (c := 1 - s)
    (Or.inl (by simpa using hu))).comp_ofReal).div_const (1 - s)
  have e : (1 - s) * (u : ℂ) ^ (1 - s - 1) * 1 / (1 - s) = (u : ℂ) ^ (-s) := by
    rw [show (1 : ℂ) - s - 1 = -s by ring]; field_simp
  simp only [id_eq] at h
  rw [e] at h
  exact h

theorem norm_cpowPrim_le {s : ℂ} (hs : 1 ≤ s.re) {u : ℝ} (hu : 1 ≤ u) :
    ‖cpowPrim s u‖ ≤ 1 / ‖s - 1‖ := by
  rw [cpowPrim, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), ← norm_neg (1 - s),
    neg_sub]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  exact Real.rpow_le_one_of_one_le_of_nonpos hu (by simp; linarith)

/-- `n^{-s}` is within `|s|/n²` of `∫ₙ^{n+1} u^{-s} du`. -/
theorem norm_cpowPrim_succ_sub_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖cpowPrim s ((n : ℝ) + 1) - cpowPrim s n - (n : ℂ) ^ (-s)‖ ≤ ‖s‖ / (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun u : ℝ ↦ cpowPrim s u - (u : ℂ) * (n : ℂ) ^ (-s)) (s := Set.Icc (n : ℝ) (n + 1))
    (C := ‖s‖ / (n : ℝ) ^ 2)
    (fun u hu ↦ ((hasDerivAt_cpowPrim hs1 (hn0.trans_le hu.1)).sub
      (((hasDerivAt_id (u : ℂ)).comp_ofReal).mul_const _)).hasDerivWithinAt) ?_
    (convex_Icc _ _) (x := (n : ℝ)) (y := (n : ℝ) + 1) ⟨le_refl _, by linarith⟩
    ⟨by linarith, le_refl _⟩
  · have e : cpowPrim s ((n : ℝ) + 1) - cpowPrim s n - (n : ℂ) ^ (-s)
        = cpowPrim s ((n : ℝ) + 1) - (((n : ℝ) + 1 : ℝ) : ℂ) * (n : ℂ) ^ (-s)
          - (cpowPrim s n - ((n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) := by
      push_cast; ring
    rw [e]
    simpa using key
  · intro u hu
    have h := norm_logPowCpow_sub_le 0 hs hn (x := (n : ℝ)) (y := u) ⟨le_refl _, by linarith⟩ hu
    simp only [logPowCpow, pow_zero, one_mul, Nat.cast_zero, zero_add, mul_one,
      Complex.ofReal_natCast] at h
    have hu' : ‖u - (n : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
    have h0 : 0 ≤ ‖s‖ / (n : ℝ) ^ 2 := by positivity
    simp only [one_mul]
    exact h.trans (by nlinarith)

/-- Partial sums of `∑ n^{-s}` from `N + 1`. -/
theorem norm_sum_cpow_tail_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) {N M : ℕ} (hN : 1 ≤ N)
    (hNM : N + 1 ≤ M) :
    ‖∑ n ∈ Ico (N + 1) M, (n : ℂ) ^ (-s)‖ ≤ 2 / ‖s - 1‖ + ‖s‖ * (2 / √(N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have e : ∑ n ∈ Ico (N + 1) M, (n : ℂ) ^ (-s)
      = cpowPrim s M - cpowPrim s (N + 1 : ℕ)
        - ∑ n ∈ Ico (N + 1) M, (cpowPrim s ((n : ℝ) + 1) - cpowPrim s n - (n : ℂ) ^ (-s)) := by
    have := sum_Ico_sub (fun n : ℕ ↦ cpowPrim s n) hNM
    simp only [Nat.cast_add, Nat.cast_one] at this
    rw [sum_sub_distrib, this]
    push_cast; ring
  rw [e]
  have h1 := norm_cpowPrim_le hs hM1
  have h2 := norm_cpowPrim_le hs (u := ((N + 1 : ℕ) : ℝ)) (by push_cast; linarith)
  have h3 : ‖∑ n ∈ Ico (N + 1) M, (cpowPrim s ((n : ℝ) + 1) - cpowPrim s n - (n : ℂ) ^ (-s))‖
      ≤ ‖s‖ * (2 / √(N : ℝ)) := by
    calc _ ≤ ∑ n ∈ Ico (N + 1) M, ‖s‖ * (√(n : ℝ) / (n : ℝ) ^ 2) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
          have hn1 : 1 ≤ n := by have := (mem_Ico.1 hn).1; omega
          have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          refine (norm_cpowPrim_succ_sub_le hs hs1 hn1).trans ?_
          rw [div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact div_le_div_of_nonneg_right (Real.one_le_sqrt.2 hn1') (by positivity)
      _ = ‖s‖ * ∑ n ∈ Ico (N + 1) M, √(n : ℝ) / (n : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ ‖s‖ * ∑ n ∈ Ico (N + 1) (M + 1), √(n : ℝ) / (n : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (Nat.le_succ M))
            (fun _ _ _ ↦ by positivity)
      _ ≤ ‖s‖ * (2 / √(N : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have := sum_sqrt_div_sq_le N M hN (by omega)
          have h2 : 0 ≤ 1 / √(M : ℝ) := by positivity
          rw [div_eq_mul_one_div]; linarith
  calc _ ≤ ‖cpowPrim s M‖ + ‖cpowPrim s (N + 1 : ℕ)‖ + _ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ 1 / ‖s - 1‖ + 1 / ‖s - 1‖ + ‖s‖ * (2 / √(N : ℝ)) := add_le_add (add_le_add h1 h2) h3
    _ = 2 / ‖s - 1‖ + ‖s‖ * (2 / √(N : ℝ)) := by ring

/-- **The zeta series near `Re s = 1`.**  For `Re s ≥ 1`, `s ≠ 1`,
`|∑ₙ n^{-s}| ≤ 2/|s − 1| + 6 (1 + log |s|)`. -/
theorem norm_LSeries_one_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    ‖LSeries 1 s‖ ≤ 2 / ‖s - 1‖ + 6 * (1 + Real.log ‖s‖) := by
  have hsn : 1 ≤ ‖s‖ := hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  set N : ℕ := ⌈(2 * ‖s‖) ^ 2⌉₊ with hN
  have hNle : (2 * ‖s‖) ^ 2 ≤ N := Nat.le_ceil _
  have hNlt : (N : ℝ) < (2 * ‖s‖) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN1' : (1 : ℝ) ≤ N := by nlinarith
  have hN1 : 1 ≤ N := by exact_mod_cast hN1'
  have hsqrt : 2 * ‖s‖ ≤ √(N : ℝ) := Real.le_sqrt_of_sq_le hNle
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hterm : ∀ n : ℕ, n ≠ 0 → LSeries.term 1 s n = (n : ℂ) ^ (-s) := fun n hn ↦ by
    rw [LSeries.term_def, if_neg hn, Pi.one_apply, Complex.cpow_neg, one_div]
  have hhead : ∑ n ∈ range (N + 1), ‖LSeries.term 1 s n‖ ≤ 1 + Real.log N := by
    rw [sum_range_succ', LSeries.term_zero, norm_zero, add_zero]
    calc ∑ i ∈ range N, ‖LSeries.term 1 s (i + 1)‖ ≤ ∑ i ∈ range N, ((i : ℝ) + 1)⁻¹ := by
          refine sum_le_sum fun i _ ↦ ?_
          have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
          rw [hterm _ (Nat.succ_ne_zero i), ← Real.rpow_neg_one]
          have : ((i + 1 : ℕ) : ℂ) = (((i : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
          exact Real.rpow_le_rpow_of_exponent_le hi1 (by linarith)
      _ = (harmonic N : ℝ) := by simp [harmonic]
      _ ≤ 1 + Real.log N := harmonic_le_one_add_log N
  have hlogN : Real.log N ≤ 4 + 2 * Real.log ‖s‖ := by
    have h1 : (N : ℝ) ≤ 5 * ‖s‖ ^ 2 := by nlinarith
    have h2 : Real.log N ≤ Real.log (5 * ‖s‖ ^ 2) := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have h5 : Real.log 5 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num); linarith
    push_cast at h2; linarith
  have hlog0 := Real.log_nonneg hsn
  have hs10 : 0 ≤ 2 / ‖s - 1‖ := by positivity
  have hpart : ∀ M, ‖∑ n ∈ range M, LSeries.term 1 s n‖
      ≤ 2 / ‖s - 1‖ + 6 * (1 + Real.log ‖s‖) := by
    intro M
    by_cases hM : M ≤ N + 1
    · calc ‖∑ n ∈ range M, LSeries.term 1 s n‖ ≤ ∑ n ∈ range M, ‖LSeries.term 1 s n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ range (N + 1), ‖LSeries.term 1 s n‖ :=
            sum_le_sum_of_subset_of_nonneg (range_mono hM) (fun _ _ _ ↦ norm_nonneg _)
        _ ≤ 2 / ‖s - 1‖ + 6 * (1 + Real.log ‖s‖) := by linarith
    · rw [not_le] at hM
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (N + 1)) hM.le]
      have h1 : ‖∑ n ∈ Ico 0 (N + 1), LSeries.term 1 s n‖ ≤ 1 + Real.log N := by
        rw [← range_eq_Ico]; exact (norm_sum_le _ _).trans hhead
      have hcongr : ∑ n ∈ Ico (N + 1) M, LSeries.term 1 s n
          = ∑ n ∈ Ico (N + 1) M, (n : ℂ) ^ (-s) :=
        sum_congr rfl fun n hn ↦ hterm n (by have := (mem_Ico.1 hn).1; omega)
      have h2 := norm_sum_cpow_tail_le hs hs1 hN1 hM.le
      rw [← hcongr] at h2
      have h3 : ‖s‖ * (2 / √(N : ℝ)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_iff₀ hsN]; linarith
      refine (norm_add_le _ _).trans ?_
      linarith
  by_cases hsum : Summable (LSeries.term 1 s)
  · exact le_of_tendsto' hsum.hasSum.tendsto_sum_nat.norm hpart
  · rw [LSeries, tsum_eq_zero_of_not_summable hsum, norm_zero]; positivity

/-- **The principal character near `Re s = 1`.**  There is a constant `C` such that for every
modulus `q` and every `s` with `Re s > 1`,
`|L(s, χ₀)| ≤ 2/|s − 1| + C (1 + log (q |s|))`. -/
theorem exists_norm_LSeries_principal_le :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (s : ℂ), 1 < s.re →
      ‖LSeries (fun n ↦ (1 : DirichletCharacter ℂ q) (n : ZMod q)) s‖
        ≤ 2 / ‖s - 1‖ + C * (1 + Real.log (q * ‖s‖)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_LSeries_periodic_le 0
  refine ⟨C + 6, by positivity, fun q _ s hs ↦ ?_⟩
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hs; simp at hs
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  set m : ℝ := (Nat.totient q : ℝ) / q with hm
  have hm0 : 0 ≤ m := by positivity
  have hm1 : m ≤ 1 := by
    rw [hm, div_le_one hq0]; exact_mod_cast Nat.totient_le q
  set f : ZMod q → ℂ := fun i ↦ (1 : DirichletCharacter ℂ q) i - (m : ℂ) with hf
  have hf0 : ∑ i, f i = 0 := by
    classical
    rw [hf, sum_sub_distrib, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, hm]
    have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
    push_cast
    field_simp
    ring
  have hf1 : ∀ i, ‖f i‖ ≤ 1 := by
    intro i
    by_cases hi : IsUnit i
    · rw [hf]; simp only; rw [MulChar.one_apply hi, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    · rw [hf]; simp only; rw [MulChar.map_nonunit _ hi, zero_sub, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hm0]; exact hm1
  have hA := h q f hf0 hf1 s hs.le
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, pow_one] at hA
  have hZ := norm_LSeries_one_le hs.le hs1
  have hsumf : LSeriesSummable (fun n : ℕ ↦ f (n : ZMod q)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ hf1 _) hs
  have hsum1 : LSeriesSummable (1 : ℕ → ℂ) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ by simp) hs
  have hdecomp : (fun n : ℕ ↦ (1 : DirichletCharacter ℂ q) (n : ZMod q))
      = (fun n : ℕ ↦ f (n : ZMod q)) + (m : ℂ) • (1 : ℕ → ℂ) := by
    funext n; simp [hf]
  rw [hdecomp, LSeries_add hsumf (hsum1.smul _), LSeries_smul]
  have hlogq : Real.log ‖s‖ ≤ Real.log (q * ‖s‖) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlog0 := Real.log_nonneg hsn
  have hs10 : 0 ≤ 2 / ‖s - 1‖ := by positivity
  have hmZ : ‖(m : ℂ) * LSeries 1 s‖ ≤ 2 / ‖s - 1‖ + 6 * (1 + Real.log ‖s‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm0]
    have : m * ‖LSeries 1 s‖ ≤ 1 * ‖LSeries 1 s‖ :=
      mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)
    linarith
  refine (norm_add_le _ _).trans ?_
  linarith

end Main

end ElliottHalberstam
