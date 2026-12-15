/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.ConductorSplit
import Young.Hybrid.Orthogonality
import Young.Hybrid.GcdParam

/-!
# `S_∞`: orthogonality, the diagonal and the divisor switch (blueprint, Prop. 5.5, Steps 1–4)

`S_∞` is Young's smooth sum over *all* characters `ψ mod qk`. This file carries out the finite,
exact steps of the blueprint's treatment of `S_∞`.

* `wHat w T L = ∫ w(|t|/T) e^{itL} dt` (the paper's `T ŵ(TL)`), with `wHat_neg` (it is
  conjugated by `L ↦ −L`) and `norm_wHat_le` (it is at most `wHat w T 0 = ∫ w(|t|/T) dt`).
* **Step 1** (`smoothSumInf_eq`): by orthogonality,
  `S_∞ = ∑_q w(q/Q) qk ∑_{x, y} 1[(a₂b₁, qk) = 1, a₁b₂ ≡ a₂b₁ (qk)] α_x \bar α_y W(log a₁b₂ − log a₂b₁)`.
  The weight `qk/φ(qk)` cancels `φ(qk)` exactly.
* **Step 3, the diagonal (5.26)** (`smoothSumInf_diag_le`): the terms with `a₁b₂ = a₂b₁` are the
  terms `x = y`, and they contribute at most `(∑_q w(q/Q) qk) W(0) ‖α‖²`, which is `≪ Q²kT ‖α‖²`.
* **Step 4, sign symmetry** (`offDiag_eq_two_re`): the off-diagonal part is `2 Re O₊`, where `O₊`
  keeps the terms with `a₁b₂ > a₂b₁`.
* **The congruence simplifies** (`coprime_dvd_sub_iff`): with `u = g m₁`, `v = g m₂` and
  `(m₁, m₂) = 1`, the condition `(v, n) = 1 ∧ n ∣ u − v` is `(g, n) = 1 ∧ n ∣ m₁ − m₂`.
* **Möbius and the divisor switch** (`sum_moduli_eq_sum_r`): for `D = m₁ − m₂ > 0`, the sum over
  moduli `q` with `(q, g) = 1` and `qk ∣ D` becomes `∑_{d ∣ g} μ(d) ∑_{r : dkr ∣ D}` evaluated at
  `q = D/(kr)`.
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

/-! ### The Fourier weight `W(L) = ∫ w(|t|/T) e^{itL} dt` -/

/-- `W_T(L) = ∫ w(|t|/T) e^{itL} dt`, the paper's `T ŵ(TL)`. -/
noncomputable def wHat (w : YWeight) (T L : ℝ) : ℂ :=
  ∫ t : ℝ, (w.w (|t| / T) : ℂ) * Complex.exp ((t * L : ℝ) * Complex.I)

theorem w_abs_div_eq_zero (w : YWeight) {T t : ℝ} (hT : 0 < T) (ht : 2 * T ≤ |t|) :
    w.w (|t| / T) = 0 := by
  by_contra h
  have := (w.supp _ h).2
  rw [div_lt_iff₀ hT] at this
  linarith

theorem hasCompactSupport_w_abs_div (w : YWeight) {T : ℝ} (hT : 0 < T) (f : ℝ → ℂ) :
    HasCompactSupport fun t : ℝ ↦ (w.w (|t| / T) : ℂ) * f t := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * T)) (b := 2 * T)) fun t ht ↦ ?_
  have h : 2 * T ≤ |t| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h' | h'
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  simp [w_abs_div_eq_zero w hT h]

theorem continuous_wHat_integrand (w : YWeight) (T L : ℝ) :
    Continuous fun t : ℝ ↦ (w.w (|t| / T) : ℂ) * Complex.exp ((t * L : ℝ) * Complex.I) := by
  refine (Complex.continuous_ofReal.comp (w.continuous.comp (continuous_abs.div_const T))).mul ?_
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)

theorem integrable_wHat_integrand (w : YWeight) {T : ℝ} (hT : 0 < T) (L : ℝ) :
    Integrable fun t : ℝ ↦ (w.w (|t| / T) : ℂ) * Complex.exp ((t * L : ℝ) * Complex.I) := by
  refine (continuous_wHat_integrand w T L).integrable_of_hasCompactSupport ?_
  have := hasCompactSupport_w_abs_div w hT (fun t : ℝ ↦ Complex.exp ((t * L : ℝ) * Complex.I))
  exact this

theorem integrable_w_abs_div (w : YWeight) {T : ℝ} (hT : 0 < T) :
    Integrable fun t : ℝ ↦ w.w (|t| / T) := by
  refine (w.continuous.comp (continuous_abs.div_const T)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * T)) (b := 2 * T)) fun t ht ↦ ?_
  have h : 2 * T ≤ |t| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h' | h'
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact w_abs_div_eq_zero w hT h

/-- `W(−L) = \bar{W(L)}`, since `w` is real. -/
theorem wHat_neg (w : YWeight) (T L : ℝ) : wHat w T (-L) = conj (wHat w T L) := by
  unfold wHat
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  congr 2
  push_cast
  ring

/-- `W(0) = ∫ w(|t|/T) dt`. -/
theorem wHat_zero (w : YWeight) (T : ℝ) : wHat w T 0 = ((∫ t : ℝ, w.w (|t| / T) : ℝ) : ℂ) := by
  unfold wHat
  rw [← integral_complex_ofReal]
  simp

/-- `|W(L)| ≤ W(0)`. -/
theorem norm_wHat_le (w : YWeight) (T L : ℝ) :
    ‖wHat w T L‖ ≤ ∫ t : ℝ, w.w (|t| / T) := by
  unfold wHat
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
    (Filter.Eventually.of_forall fun t ↦ ?_))
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (w.nonneg _)]

theorem integral_w_abs_div_nonneg (w : YWeight) (T : ℝ) : 0 ≤ ∫ t : ℝ, w.w (|t| / T) :=
  integral_nonneg fun _ ↦ w.nonneg _

/-! ### Step 1: orthogonality -/

/-- The orthogonality condition `(a₂b₁, m) = 1` and `a₁b₂ ≡ a₂b₁ (mod m)`. -/
def orthCond (m : ℕ) (x y : ℕ × ℕ) : Prop :=
  Nat.Coprime (y.1 * x.2) m ∧ ((x.1 * y.2 : ℕ) : ZMod m) = (y.1 * x.2 : ℕ)

/-- `log(a₁b₂) − log(a₂b₁)`. -/
noncomputable def logRatio (x y : ℕ × ℕ) : ℝ :=
  Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)

open scoped Classical in
/-- The `(x, y)` term of `S_∞` for the modulus `m = qk`. -/
noncomputable def sInfTerm (w : YWeight) (T : ℝ) (m : ℕ) (α : ℕ × ℕ → ℂ) (x y : ℕ × ℕ) : ℂ :=
  if orthCond m x y then α x * conj (α y) * wHat w T (logRatio x y) else 0

open scoped Classical in
theorem smoothGP_true_eq (w : YWeight) {Q T N : ℝ} {k : ℕ} (hk : 1 ≤ k) (α : ℕ × ℕ → ℂ)
    (t : ℝ) :
    ((smoothGP w (k := k) (fun _ _ ↦ True) Q T N α t : ℝ) : ℂ) =
      ∑ q ∈ moduliW Q, ∑ x ∈ pairs N, ∑ y ∈ pairs N,
        ((w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
          (if orthCond (q * k) x y then α x * conj (α y) else 0)) *
        ((w.w (|t| / T) : ℂ) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I)) := by
  unfold smoothGP
  rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun q hq ↦ ?_
  have hq1 : 1 ≤ q := (mem_Icc.1 hq).1
  have : NeZero (q * k) := ⟨by positivity⟩
  have htot : ((q * k).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (by positivity)).ne'
  rw [filter_true, ← mul_sum]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, sum_norm_sq_lam1]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  unfold orthCond logRatio
  push_cast
  field_simp
  split_ifs <;> ring

open scoped Classical in
/-- **Step 1**: `S_∞` expanded by orthogonality. The weight `qk/φ(qk)` cancels `φ(qk)`. -/
theorem smoothSumInf_eq (w : YWeight) {Q T N : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (α : ℕ × ℕ → ℂ) :
    ((smoothSumP w (k := k) (fun _ _ ↦ True) Q T N α : ℝ) : ℂ) =
      ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
        ∑ x ∈ pairs N, ∑ y ∈ pairs N, sInfTerm w T (q * k) α x y := by
  unfold smoothSumP
  rw [← integral_complex_ofReal]
  simp_rw [smoothGP_true_eq w hk α]
  rw [integral_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun x _ ↦
    integrable_finsetSum _ fun y _ ↦ (integrable_wHat_integrand w hT _).const_mul _]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [integral_finsetSum _ fun x _ ↦
    integrable_finsetSum _ fun y _ ↦ (integrable_wHat_integrand w hT _).const_mul _, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun y _ ↦ (integrable_wHat_integrand w hT _).const_mul _, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [integral_const_mul]
  unfold sInfTerm wHat
  split_ifs <;> ring

/-! ### Steps 3–4: the diagonal and sign symmetry -/

theorem orthCond_comm {m : ℕ} {x y : ℕ × ℕ} : orthCond m y x ↔ orthCond m x y := by
  unfold orthCond
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2.symm⟩
    rw [← ZMod.isUnit_iff_coprime] at h1 ⊢
    rwa [← h2] at h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2.symm⟩
    rw [← ZMod.isUnit_iff_coprime] at h1 ⊢
    rwa [h2]

theorem logRatio_comm (x y : ℕ × ℕ) : logRatio y x = -logRatio x y := by
  unfold logRatio; ring

open scoped Classical in
/-- Swapping `x` and `y` conjugates a term. -/
theorem sInfTerm_comm (w : YWeight) (T : ℝ) (m : ℕ) (α : ℕ × ℕ → ℂ) (x y : ℕ × ℕ) :
    sInfTerm w T m α y x = conj (sInfTerm w T m α x y) := by
  unfold sInfTerm
  rw [logRatio_comm, wHat_neg]
  by_cases h : orthCond m x y
  · rw [if_pos (orthCond_comm.2 h), if_pos h]
    simp only [map_mul, Complex.conj_conj]
    ring
  · rw [if_neg (fun h' ↦ h (orthCond_comm.1 h')), if_neg h, _root_.map_zero]

open scoped Classical in
/-- `O₊`: the off-diagonal terms with `a₁b₂ > a₂b₁`. -/
noncomputable def offPlus (w : YWeight) (T N : ℝ) (m : ℕ) (α : ℕ × ℕ → ℂ) : ℂ :=
  ∑ x ∈ pairs N, ∑ y ∈ pairs N, if y.1 * x.2 < x.1 * y.2 then sInfTerm w T m α x y else 0

open scoped Classical in
/-- **Diagonal plus sign symmetry**: `∑_{x,y} = ∑_x (x, x) + 2 Re O₊`. On pairs, `a₁b₂ = a₂b₁` forces
`x = y`, and the terms with `a₁b₂ < a₂b₁` are the conjugates of those with `a₁b₂ > a₂b₁`. -/
theorem sum_sInfTerm_eq (w : YWeight) (T N : ℝ) (m : ℕ) (α : ℕ × ℕ → ℂ) :
    ∑ x ∈ pairs N, ∑ y ∈ pairs N, sInfTerm w T m α x y =
      ∑ x ∈ pairs N, sInfTerm w T m α x x + ((2 * (offPlus w T N m α).re : ℝ) : ℂ) := by
  have split : ∀ x y : ℕ × ℕ, sInfTerm w T m α x y =
      (if x.1 * y.2 = y.1 * x.2 then sInfTerm w T m α x y else 0) +
      (if y.1 * x.2 < x.1 * y.2 then sInfTerm w T m α x y else 0) +
      (if x.1 * y.2 < y.1 * x.2 then sInfTerm w T m α x y else 0) := by
    intro x y
    rcases lt_trichotomy (x.1 * y.2) (y.1 * x.2) with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hdiag : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 = y.1 * x.2 then sInfTerm w T m α x y else 0) =
      ∑ x ∈ pairs N, sInfTerm w T m α x x := by
    refine sum_congr rfl fun x hx ↦ ?_
    rw [sum_eq_single x]
    · rw [if_pos rfl]
    · intro y hy hyx
      rw [if_neg]
      intro h
      exact hyx (eq_of_mul_eq (coprime_of_mem_pairs hx) (coprime_of_mem_pairs hy) h).symm
    · intro hx'; exact absurd hx hx'
  have hneg : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 < y.1 * x.2 then sInfTerm w T m α x y else 0) = conj (offPlus w T N m α) := by
    unfold offPlus
    rw [sum_comm, map_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [map_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sInfTerm_comm w T m α y x]
    split_ifs <;> simp
  rw [show ∑ x ∈ pairs N, ∑ y ∈ pairs N, sInfTerm w T m α x y = _ from
    sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ split x y]
  simp only [sum_add_distrib]
  rw [hdiag, hneg, add_assoc]
  congr 1
  change offPlus w T N m α + conj (offPlus w T N m α) = _
  rw [Complex.add_conj]

open scoped Classical in
theorem sInfTerm_self (w : YWeight) (T : ℝ) (m : ℕ) (α : ℕ × ℕ → ℂ) (x : ℕ × ℕ) :
    ‖sInfTerm w T m α x x‖ ≤ (∫ t : ℝ, w.w (|t| / T)) * ‖α x‖ ^ 2 := by
  unfold sInfTerm
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm, ← pow_two]
    exact mul_le_mul_of_nonneg_right (norm_wHat_le w T _) (sq_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (integral_w_abs_div_nonneg w T) (sq_nonneg _)

/-- `∫ w(|t|/T) dt ≤ 4 B T` when `w ≤ B`. -/
theorem integral_w_abs_div_le (w : YWeight) {T B : ℝ} (hT : 0 < T) (hB : ∀ x, w.w x ≤ B) :
    ∫ t : ℝ, w.w (|t| / T) ≤ 4 * B * T := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-(2 * T)) (2 * T))
    fun t ht ↦ ?_]
  · refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((norm_setIntegral_le_of_norm_le_const (C := B) (by simp) fun t _ ↦ ?_).trans_eq ?_))
    · rw [Real.norm_eq_abs, abs_of_nonneg (w.nonneg _)]; exact hB _
    · rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  · apply w_abs_div_eq_zero w hT
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h' | h'
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- `∑_{1 ≤ q ≤ 2Q} w(q/Q) qk ≤ 4 B Q² k` when `w ≤ B`. -/
theorem sum_moduliW_le (w : YWeight) {Q B : ℝ} {k : ℕ} (hQ : 0 ≤ Q) (hB : ∀ x, w.w x ≤ B) :
    ∑ q ∈ moduliW Q, w.w (q / Q) * ((q * k : ℕ) : ℝ) ≤ 4 * B * Q ^ 2 * k := by
  have hB0 : 0 ≤ B := (w.nonneg 0).trans (hB 0)
  calc ∑ q ∈ moduliW Q, w.w (q / Q) * ((q * k : ℕ) : ℝ)
      ≤ ∑ q ∈ moduliW Q, B * (2 * Q * k) := by
        refine sum_le_sum fun q hq ↦ ?_
        have hq2 : (q : ℝ) ≤ 2 * Q := by
          have := (mem_Icc.1 hq).2
          exact (Nat.cast_le.2 this).trans (Nat.floor_le (by positivity))
        push_cast
        exact mul_le_mul (hB _) (mul_le_mul_of_nonneg_right hq2 (Nat.cast_nonneg _))
          (by positivity) hB0
    _ = (moduliW Q).card * (B * (2 * Q * k)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * (B * (2 * Q * k)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        unfold moduliW
        rw [Nat.card_Icc, Nat.add_sub_cancel]
        exact Nat.floor_le (by positivity)
    _ = 4 * B * Q ^ 2 * k := by ring

open scoped Classical in
/-- **The diagonal (5.26)**: `|∑_q w(q/Q) qk ∑_x (x, x)| ≤ 16 B² Q²kT ‖α‖²` when `w ≤ B`. -/
theorem smoothSumInf_diag_le (w : YWeight) {Q T N B : ℝ} {k : ℕ} (hQ : 0 ≤ Q) (hT : 0 < T)
    (hB : ∀ x, w.w x ≤ B) (α : ℕ × ℕ → ℂ) :
    ‖∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
        ∑ x ∈ pairs N, sInfTerm w T (q * k) α x x‖ ≤
      16 * B ^ 2 * Q ^ 2 * k * T * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  set I := ∫ t : ℝ, w.w (|t| / T)
  have hI0 : 0 ≤ I := integral_w_abs_div_nonneg w T
  have hA : 0 ≤ ∑ x ∈ pairs N, ‖α x‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  calc _ ≤ ∑ q ∈ moduliW Q, ‖(w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
        ∑ x ∈ pairs N, sInfTerm w T (q * k) α x x‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ moduliW Q, w.w (q / Q) * ((q * k : ℕ) : ℝ) * (I * ∑ x ∈ pairs N, ‖α x‖ ^ 2) := by
        refine sum_le_sum fun q _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.nonneg _),
          Complex.norm_natCast, mul_sum]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (sum_le_sum fun x _ ↦ sInfTerm_self w T _ α x)) (mul_nonneg (w.nonneg _) (Nat.cast_nonneg _))
    _ = (∑ q ∈ moduliW Q, w.w (q / Q) * ((q * k : ℕ) : ℝ)) * (I * ∑ x ∈ pairs N, ‖α x‖ ^ 2) := by
        rw [sum_mul]
    _ ≤ (4 * B * Q ^ 2 * k) * ((4 * B * T) * ∑ x ∈ pairs N, ‖α x‖ ^ 2) := by
        have hB0 : 0 ≤ B := (w.nonneg 0).trans (hB 0)
        exact mul_le_mul (sum_moduliW_le w hQ hB)
          (mul_le_mul_of_nonneg_right (integral_w_abs_div_le w hT hB) hA) (by positivity)
          (by positivity)
    _ = _ := by ring

/-! ### The congruence condition, Möbius detection and the divisor switch -/

/-- With `u = g m₁`, `v = g m₂` and `(m₁, m₂) = 1`:
`(v, n) = 1 ∧ n ∣ u − v` iff `(g, n) = 1 ∧ n ∣ m₁ − m₂`. Coprimality with `m₂` is automatic. -/
theorem coprime_dvd_sub_iff {g m₁ m₂ n : ℕ} (h : Nat.Coprime m₁ m₂) :
    (Nat.Coprime (g * m₂) n ∧ (n : ℤ) ∣ ((g * m₁ : ℕ) : ℤ) - (g * m₂ : ℕ)) ↔
      (Nat.Coprime g n ∧ (n : ℤ) ∣ (m₁ : ℤ) - m₂) := by
  have e : ((g * m₁ : ℕ) : ℤ) - (g * m₂ : ℕ) = g * ((m₁ : ℤ) - m₂) := by push_cast; ring
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    have hg : Nat.Coprime g n := Nat.Coprime.coprime_mul_right h1
    refine ⟨hg, ?_⟩
    have : IsCoprime (n : ℤ) g := Nat.isCoprime_iff_coprime.2 hg.symm
    exact this.dvd_of_dvd_mul_left h2
  · rintro ⟨hg, h2⟩
    refine ⟨Nat.Coprime.mul_left hg ?_, dvd_mul_of_dvd_right h2 _⟩
    -- `(m₂, n)` divides `m₂` and `m₁ − m₂`, hence `m₁`, hence `(m₁, m₂) = 1`
    set e := Nat.gcd m₂ n
    have he2 : (e : ℤ) ∣ m₂ := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
    have hen : (e : ℤ) ∣ n := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
    have he1 : (e : ℤ) ∣ m₁ := by
      have := dvd_add (hen.trans h2) he2
      simpa using this
    have : e ∣ Nat.gcd m₁ m₂ :=
      Nat.dvd_gcd (Int.natCast_dvd_natCast.1 he1) (Nat.gcd_dvd_left _ _)
    rw [h] at this
    exact Nat.dvd_one.1 this

/-- **Möbius detection**: for `g ≠ 0`, `1[(g, q) = 1] = ∑_{d ∣ g, d ∣ q} μ(d)`. -/
theorem coprime_indicator_moebius {g : ℕ} (hg : g ≠ 0) (q : ℕ) :
    (if Nat.Coprime g q then (1 : ℂ) else 0) =
      ∑ d ∈ g.divisors with d ∣ q, (μ d : ℂ) := by
  have : g.divisors.filter (· ∣ q) = (Nat.gcd g q).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, Nat.gcd_ne_zero_left hg⟩,
      fun ⟨⟨h1, h3⟩, _⟩ ↦ ⟨⟨h1, hg⟩, h3⟩⟩
  rw [this, sum_moebius_divisors_eq]

/-- **The divisor switch**: for `D, k ≥ 1`, the moduli `q` with `d ∣ q` and `qk ∣ D` correspond to
the `r` with `dkr ∣ D`, via `q = D/(kr)`. -/
theorem sum_dvd_switch {D k d : ℕ} (hD : D ≠ 0) (hk : k ≠ 0) (F : ℕ → ℂ) :
    ∑ q ∈ D.divisors with d ∣ q ∧ q * k ∣ D, F q =
      ∑ r ∈ D.divisors with d * k * r ∣ D, F (D / (k * r)) := by
  refine sum_nbij' (fun q ↦ D / (q * k)) (fun r ↦ D / (k * r)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, Nat.mem_divisors] at hq ⊢
    obtain ⟨⟨-, -⟩, ⟨d', rfl⟩, ⟨r, hr⟩⟩ := hq
    have hqk : d * d' * k ≠ 0 := by rintro h; rw [h, zero_mul] at hr; exact hD hr
    have hD' := hD
    rw [hr] at hD'
    rw [hr, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hqk)]
    exact ⟨⟨Dvd.intro_left _ rfl, hD'⟩, ⟨d', by ring⟩⟩
  · intro r hr
    simp only [mem_filter, Nat.mem_divisors] at hr ⊢
    obtain ⟨⟨-, -⟩, ⟨s, hs⟩⟩ := hr
    have hkr : k * r ≠ 0 := by
      intro h; apply hD; rw [hs, show d * k * r * s = d * s * (k * r) by ring, h, mul_zero]
    have e : D / (k * r) = d * s := by
      rw [hs, show d * k * r * s = (k * r) * (d * s) by ring,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hkr)]
    rw [e]
    refine ⟨⟨⟨k * r, by rw [hs]; ring⟩, hD⟩, ⟨s, rfl⟩, ⟨r, by rw [hs]; ring⟩⟩
  · intro q hq
    simp only [mem_filter, Nat.mem_divisors] at hq
    obtain ⟨⟨-, -⟩, -, ⟨r, hr⟩⟩ := hq
    have hqk : q * k ≠ 0 := by rintro h; rw [h, zero_mul] at hr; exact hD hr
    have hq0 : q ≠ 0 := left_ne_zero_of_mul hqk
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hD hr
    show D / (k * (D / (q * k))) = q
    rw [hr, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hqk),
      show q * k * r = q * (k * r) by ring,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (mul_ne_zero hk hr0))]
  · intro r hr
    simp only [mem_filter, Nat.mem_divisors] at hr
    obtain ⟨⟨-, -⟩, ⟨s, hs⟩⟩ := hr
    have hkr : k * r ≠ 0 := by
      intro h; apply hD; rw [hs, show d * k * r * s = d * s * (k * r) by ring, h, mul_zero]
    have hds : d * s ≠ 0 := by rintro h; apply hD; rw [hs, show d * k * r * s = k * r * (d * s) by
      ring, h, mul_zero]
    show D / (D / (k * r) * k) = r
    rw [hs, show d * k * r * s = (k * r) * (d * s) by ring,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hkr),
      show k * r * (d * s) = (d * s * k) * r by ring,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (mul_ne_zero hds hk))]
  · intro q hq
    simp only [mem_filter, Nat.mem_divisors] at hq
    obtain ⟨⟨-, -⟩, -, ⟨r, hr⟩⟩ := hq
    have hqk : q * k ≠ 0 := by rintro h; rw [h, zero_mul] at hr; exact hD hr
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hD hr
    congr 1
    rw [hr, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hqk),
      show q * k * r = q * (k * r) by ring,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (mul_ne_zero hk hr0))]

/-! ### Assembling the moduli sum for one off-diagonal pair -/

/-- For `u = a₁b₂ > v = a₂b₁` with `g = (u, v)`, `m₁ = u/g`, `m₂ = v/g`, the orthogonality condition
mod `qk` is `(g, q) = 1 ∧ qk ∣ m₁ − m₂`, provided `(g, k) = 1`. -/
theorem orthCond_iff {k q : ℕ} {x y : ℕ × ℕ} (hv : 0 < y.1 * x.2) (huv : y.1 * x.2 < x.1 * y.2)
    (hgk : Nat.Coprime (Nat.gcd (x.1 * y.2) (y.1 * x.2)) k) :
    orthCond (q * k) x y ↔
      Nat.Coprime (Nat.gcd (x.1 * y.2) (y.1 * x.2)) q ∧
        q * k ∣ (x.1 * y.2) / Nat.gcd (x.1 * y.2) (y.1 * x.2) -
          (y.1 * x.2) / Nat.gcd (x.1 * y.2) (y.1 * x.2) := by
  set u := x.1 * y.2
  set v := y.1 * x.2
  set g := Nat.gcd u v
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hv
  set m₁ := u / g
  set m₂ := v / g
  have hu : u = g * m₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)).symm
  have hv' : v = g * m₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)).symm
  have hcop : Nat.Coprime m₁ m₂ := Nat.coprime_div_gcd_div_gcd hg
  have hm : m₂ < m₁ := by
    by_contra h; push Not at h
    have := Nat.mul_le_mul_left g h; rw [← hu, ← hv'] at this; omega
  unfold orthCond
  change Nat.Coprime v (q * k) ∧ ((u : ℕ) : ZMod (q * k)) = (v : ℕ) ↔ _
  rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd, ← dvd_neg, neg_sub]
  conv_lhs => rw [hu, hv']
  rw [coprime_dvd_sub_iff hcop, Nat.coprime_mul_iff_right, ← Nat.cast_sub hm.le,
    Int.natCast_dvd_natCast]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hgk⟩, h2⟩⟩

/-- `g = (a₁b₂, a₂b₁)`, which is `g₁g₂` by Lemma A (`gcd_mul_cross`). -/
def crossGcd (x y : ℕ × ℕ) : ℕ := Nat.gcd (x.1 * y.2) (y.1 * x.2)

/-- `D = m₁ − m₂ = (a₁b₂ − a₂b₁)/g`. -/
def crossDiff (x y : ℕ × ℕ) : ℕ := (x.1 * y.2) / crossGcd x y - (y.1 * x.2) / crossGcd x y

open scoped Classical in
/-- **Steps 2 and 4 for one pair**: the moduli sum `∑_q w(q/Q) qk 1[orthCond]` for an off-diagonal
pair `a₁b₂ > a₂b₁`, after the congruence reduction, Möbius detection of `(q, g) = 1`, and the
divisor switch `q = D/(kr)`, where `D = m₁ − m₂`:
`∑_q w(q/Q) qk 1[…] = ∑_{d ∣ g} μ(d) ∑_{r : dkr ∣ D} w(D/(krQ)) (D/(kr)) k`. -/
theorem sum_moduliW_orthCond (w : YWeight) {Q : ℝ} (hQ : 0 < Q) {k : ℕ} (hk : k ≠ 0)
    {x y : ℕ × ℕ} (hv : 0 < y.1 * x.2) (huv : y.1 * x.2 < x.1 * y.2)
    (hgk : Nat.Coprime (crossGcd x y) k) :
    ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
        (if orthCond (q * k) x y then 1 else 0) =
      ∑ d ∈ (crossGcd x y).divisors, (μ d : ℂ) *
        ∑ r ∈ (crossDiff x y).divisors with d * k * r ∣ crossDiff x y,
          (w.w (((crossDiff x y / (k * r) : ℕ) : ℝ) / Q) : ℂ) *
            ((crossDiff x y / (k * r) * k : ℕ) : ℂ) := by
  unfold crossDiff crossGcd at *
  set u := x.1 * y.2
  set v := y.1 * x.2
  set g := Nat.gcd u v
  set D := u / g - v / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hv
  have hD : D ≠ 0 := by
    have hu : u = g * (u / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)).symm
    have hv' : v = g * (v / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)).symm
    intro h
    have : u / g ≤ v / g := Nat.sub_eq_zero_iff_le.1 h
    have := Nat.mul_le_mul_left g this; rw [← hu, ← hv'] at this; omega
  set G : ℕ → ℂ := fun q ↦ (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ)
  -- the condition, and the range of `q`
  have hc : ∀ q, orthCond (q * k) x y ↔ Nat.Coprime g q ∧ q * k ∣ D := fun q ↦
    orthCond_iff hv huv hgk
  have step1 : ∑ q ∈ moduliW Q, G q * (if orthCond (q * k) x y then 1 else 0) =
      ∑ q ∈ D.divisors, G q * (if Nat.Coprime g q ∧ q * k ∣ D then 1 else 0) := by
    simp_rw [hc]
    rw [← sum_subset (inter_subset_left (s₁ := moduliW Q) (s₂ := D.divisors)),
      ← sum_subset (inter_subset_right (s₁ := moduliW Q) (s₂ := D.divisors))]
    · intro q hq hq'
      have hq0 : q ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hq)
      by_cases hin : q ∈ moduliW Q
      · exact absurd (mem_inter.2 ⟨hin, hq⟩) hq'
      unfold moduliW at hin
      rw [mem_Icc, not_and_or] at hin
      rcases hin with h1 | hlt
      · exact absurd (Nat.one_le_iff_ne_zero.2 hq0) h1
      push Not at hlt
      have h2 : 2 * Q < q := Nat.lt_of_floor_lt hlt
      have : w.w (q / Q) = 0 := by
        by_contra hw
        have := (w.supp _ hw).2
        rw [div_lt_iff₀ hQ] at this; linarith
      simp [G, this]
    · intro q hq hq'
      rw [if_neg, mul_zero]
      rintro ⟨-, h⟩
      refine hq' (mem_inter.2 ⟨hq, Nat.mem_divisors.2 ⟨(Dvd.intro k rfl).trans h, hD⟩⟩)
  have step2 : ∑ q ∈ D.divisors, G q * (if Nat.Coprime g q ∧ q * k ∣ D then 1 else 0) =
      ∑ d ∈ g.divisors, (μ d : ℂ) * ∑ q ∈ D.divisors with d ∣ q ∧ q * k ∣ D, G q := by
    have per : ∀ q, G q * (if Nat.Coprime g q ∧ q * k ∣ D then 1 else 0) =
        ∑ d ∈ g.divisors, (if d ∣ q ∧ q * k ∣ D then (μ d : ℂ) * G q else 0) := by
      intro q
      by_cases e : q * k ∣ D
      · simp only [e, and_true]
        rw [coprime_indicator_moebius hg.ne' q, sum_filter, mul_sum]
        refine sum_congr rfl fun d _ ↦ ?_
        split_ifs <;> ring
      · simp [e]
    simp_rw [per]
    rw [sum_comm]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> simp
  show ∑ q ∈ moduliW Q, G q * (if orthCond (q * k) x y then 1 else 0) = _
  rw [step1, step2]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [sum_dvd_switch hD hk G]

open scoped Classical in
/-- **`O₊` after Steps 1–4**: if `α` vanishes off `(ab, k) = 1` (the blueprint's first reduction, which
changes no `S_P`), then
`∑_q w(q/Q) qk O₊(qk) = ∑_{x, y : a₁b₂ > a₂b₁} α_x \bar α_y W(log(a₁b₂/a₂b₁))
  ∑_{d ∣ g} μ(d) ∑_{r : dkr ∣ D} w(D/(krQ)) (D/(kr)) k`. -/
theorem sum_offPlus_eq (w : YWeight) {Q T N : ℝ} (hQ : 0 < Q) {k : ℕ} (hk : k ≠ 0)
    (α : ℕ × ℕ → ℂ) (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) :
    ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) * offPlus w T N (q * k) α =
      ∑ x ∈ pairs N, ∑ y ∈ pairs N, if y.1 * x.2 < x.1 * y.2 then
        α x * conj (α y) * wHat w T (logRatio x y) *
          ∑ d ∈ (crossGcd x y).divisors, (μ d : ℂ) *
            ∑ r ∈ (crossDiff x y).divisors with d * k * r ∣ crossDiff x y,
              (w.w (((crossDiff x y / (k * r) : ℕ) : ℝ) / Q) : ℂ) *
                ((crossDiff x y / (k * r) * k : ℕ) : ℂ)
      else 0 := by
  unfold offPlus
  conv_lhs => simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun y hy ↦ ?_
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  split_ifs with huv
  · by_cases h0 : α x = 0 ∨ α y = 0
    · have : ∀ q, sInfTerm w T (q * k) α x y = 0 := fun q ↦ by
        unfold sInfTerm; rcases h0 with h | h <;> simp [h]
      rcases h0 with h | h <;> simp [this, h]
    push Not at h0
    have hxk : Nat.Coprime (x.1 * x.2) k := by_contra fun h ↦ h0.1 (hα x h)
    have hyk : Nat.Coprime (y.1 * y.2) k := by_contra fun h ↦ h0.2 (hα y h)
    have hgk : Nat.Coprime (crossGcd x y) k := by
      refine Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) ?_
      exact Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_right hxk)
        (Nat.Coprime.coprime_mul_left hyk)
    have hv : 0 < y.1 * x.2 := Nat.mul_pos hy1 hx2
    rw [← sum_moduliW_orthCond w hQ hk hv huv hgk, mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    unfold sInfTerm
    split_ifs <;> ring
  · simp

end Young.Hybrid
