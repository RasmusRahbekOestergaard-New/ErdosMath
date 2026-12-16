/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.ModuliSeries
import Young.Hybrid.SInfty

/-!
# `S_{≤Y}` expanded (blueprint, Prop. 5.3)

`smoothGP_small_eq`: the integrand of `S_{≤Y}` as a sum over moduli `q`, primitive `χ*` mod
`q'* ∣ q'` with `q'* r_k ≤ Y`, and pairs `x, y`:
`Σ_q Σ_{χ*} Σ_{x,y} w(q/Q) (qk/φ(q')) 1[orth mod r_k k] α_x χ(x₁)\bar χ(x₂) \bar{α_y χ(y₁) \bar χ(y₂)} · w(|t|/T) e^{it log(x₁y₂/(y₁x₂))}`,
where `χ` is `χ*` lifted to level `q'`. The weight `qk/φ(qk)` and the `θ`-orthogonality factor
`φ(r_k k)` combine to `qk/φ(q')`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid

open scoped Classical in
/-- The `(q, χ*, x, y)` term of `S_{≤Y}`, without the `t`-factor. -/
noncomputable def smallTerm (w : YWeight) (Q : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ) (q : ℕ)
    (x : Σ j : ℕ, DirichletCharacter ℂ j) (u v : ℕ × ℕ) : ℂ :=
  (w.w (q / Q) : ℂ) * (((q * k : ℕ) : ℂ) / ((kCompl q k).totient : ℂ)) *
    (if orthCond (kPart q k * k) u v then
      α u * (liftChar (kCompl q k) x u.1 * conj (liftChar (kCompl q k) x u.2)) *
        conj (α v * (liftChar (kCompl q k) x v.1 * conj (liftChar (kCompl q k) x v.2)))
    else 0)

theorem totient_qk {q k : ℕ} (hq : q ≠ 0) :
    (q * k).totient = (kPart q k * k).totient * (kCompl q k).totient := by
  rw [← kPart_mul_mul_kCompl hq k, Nat.totient_mul (coprime_kPart_mul_kCompl q k)]

open scoped Classical in
theorem sum_small_char_eq (w : YWeight) {Q N Y : ℝ} {k : ℕ} (hk : 1 ≤ k) (α : ℕ × ℕ → ℂ)
    (t : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    (((∑ ψ : DirichletCharacter ℂ (q * k) with (charSize ψ : ℝ) ≤ Y,
        ((q * k : ℕ) : ℝ) / ((q * k).totient : ℝ) * ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2 : ℝ)) :
          ℂ) * (w.w (q / Q) : ℂ) =
      ∑ x ∈ primSigma (kCompl q k), ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        (if ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y then smallTerm w Q k α q x u v else 0) *
          Complex.exp ((t * logRatio u v : ℝ) * Complex.I) := by
  have hq0 : q ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have : NeZero (kPart q k * k) := ⟨mul_ne_zero (kPart_pos q k).ne' hk0⟩
  have : NeZero (kCompl q k) := ⟨kCompl_ne_zero hq0 k⟩
  rw [sum_small_eq hq0 hk0 Y, sum_comm, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hY : ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y
  · simp only [if_pos hY]
    rw [← mul_sum, Complex.ofReal_mul, sum_theta_norm_sq]
    have htA : ((kPart q k * k).totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
    have htB : ((kCompl q k).totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    simp only [smallTerm, orthCond, logRatio]
    push_cast
    rw [totient_qk hq0]
    push_cast
    split_ifs
    · field_simp
    · simp
  · simp only [if_neg hY, zero_mul, sum_const_zero]
    simp

open scoped Classical in
/-- **`S_{≤Y}` expanded.** -/
theorem smoothGP_small_eq (w : YWeight) {Q T N Y : ℝ} {k : ℕ} (hk : 1 ≤ k) (α : ℕ × ℕ → ℂ)
    (t : ℝ) :
    ((smoothGP w (k := k) (fun _ ψ ↦ (charSize ψ : ℝ) ≤ Y) Q T N α t : ℝ) : ℂ) =
      ∑ q ∈ moduliW Q, ∑ x ∈ primSigma (kCompl q k), ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        (if ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y then smallTerm w Q k α q x u v else 0) *
          ((w.w (|t| / T) : ℂ) * Complex.exp ((t * logRatio u v : ℝ) * Complex.I)) := by
  unfold smoothGP
  rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun q hq ↦ ?_
  have hq1 : 1 ≤ q := (mem_Icc.1 hq).1
  rw [Complex.ofReal_mul, mul_comm (w.w (q / Q) : ℂ), sum_small_char_eq w hk α t hq1, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  ring

open scoped Classical in
/-- **`S_{≤Y}` after the `t`-integral**: each term carries `W_T(log(x₁y₂/(y₁x₂)))`. -/
theorem smoothSumSmall_eq (w : YWeight) {Q T N Y : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (α : ℕ × ℕ → ℂ) :
    ((smoothSumP w (k := k) (fun _ ψ ↦ (charSize ψ : ℝ) ≤ Y) Q T N α : ℝ) : ℂ) =
      ∑ q ∈ moduliW Q, ∑ x ∈ primSigma (kCompl q k), ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        (if ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y then smallTerm w Q k α q x u v else 0) *
          wHat w T (logRatio u v) := by
  unfold smoothSumP
  rw [← integral_complex_ofReal]
  simp_rw [smoothGP_small_eq w hk α]
  have hI : ∀ (c : ℂ) (u v : ℕ × ℕ), MeasureTheory.Integrable fun t : ℝ ↦
      c * ((w.w (|t| / T) : ℂ) * Complex.exp ((t * logRatio u v : ℝ) * Complex.I)) :=
    fun c u v ↦ (integrable_wHat_integrand w hT _).const_mul c
  rw [MeasureTheory.integral_finsetSum _ fun q _ ↦ MeasureTheory.integrable_finsetSum _ fun x _ ↦
    MeasureTheory.integrable_finsetSum _ fun u _ ↦ MeasureTheory.integrable_finsetSum _ fun v _ ↦
      hI _ u v]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun x _ ↦ MeasureTheory.integrable_finsetSum _ fun u _ ↦
    MeasureTheory.integrable_finsetSum _ fun v _ ↦ hI _ u v]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun u _ ↦ MeasureTheory.integrable_finsetSum _ fun v _ ↦
    hI _ u v]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun v _ ↦ hI _ u v]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, wHat]

/-- **The lifted character**: `χ(n) = χ*(n) 1[(n, q') = 1]`. -/
theorem liftChar_apply' {q' : ℕ} {x : Σ j : ℕ, DirichletCharacter ℂ j} (hx : x ∈ primSigma q')
    (n : ℕ) : liftChar q' x n = x.2 n * (if Nat.Coprime n q' then 1 else 0) := by
  rw [liftChar_apply (mem_primSigma.1 hx).1.1]
  split_ifs <;> simp

end Young.Hybrid
