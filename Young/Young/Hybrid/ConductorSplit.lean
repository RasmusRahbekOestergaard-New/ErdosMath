/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.CharDecomp

/-!
# The conductor split `S ≤ S_∞ − S_{≤Y}` (Young's Section 5.2)

Write `q = r_k q'` with `r_k ∣ k^∞` the `k`-smooth part of `q` and `(q', k) = 1`
(`kPart`, `kCompl`). For `ψ mod qk` Young measures the size `cond_{q'}(ψ) · r_k`, where
`cond_{q'}(ψ) = (cond ψ, q')` is the conductor of the `q'`-component of `ψ` (`charSize`).
For primitive `ψ` this is `q`. Since `w(q/Q) = 0` unless `q > Q/4`, for `Y ≤ Q/4` the
primitive characters all have size `> Y`, so

`S ≤ S_{>Y} = S_∞ − S_{≤Y}` (`smoothSum_le_sub`),

where `S_∞` sums over all `ψ mod qk` and `S_{≤Y}` over those of size `≤ Y`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-- The `k`-smooth part `r_k` of `q`: the product of `p^{v_p(q)}` over primes `p ∣ (q, k)`. -/
noncomputable def kPart (q k : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors with p ∣ k, p ^ q.factorization p

/-- The `k`-coprime part `q'` of `q`. -/
noncomputable def kCompl (q k : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors with ¬ p ∣ k, p ^ q.factorization p

theorem kPart_mul_kCompl {q : ℕ} (hq : q ≠ 0) (k : ℕ) : kPart q k * kCompl q k = q := by
  unfold kPart kCompl
  rw [prod_filter_mul_prod_filter_not]
  have := Nat.prod_factorization_pow_eq_self hq
  rwa [Finsupp.prod, Nat.support_factorization] at this

theorem kCompl_coprime (q k : ℕ) : Nat.Coprime (kCompl q k) k := by
  unfold kCompl
  refine Nat.Coprime.prod_left fun p hp ↦ ?_
  rw [mem_filter] at hp
  exact Nat.Coprime.pow_left _
    ((Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp.1)).2 hp.2)

theorem kCompl_dvd {q : ℕ} (hq : q ≠ 0) (k : ℕ) : kCompl q k ∣ q :=
  ⟨kPart q k, by rw [mul_comm, kPart_mul_kCompl hq]⟩

theorem kPart_pos (q k : ℕ) : 0 < kPart q k := by
  unfold kPart
  exact prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).pos _

/-- Young's size `cond_{q'}(ψ) · r_k` of a character `ψ mod qk`. -/
noncomputable def charSize {q k : ℕ} (ψ : DirichletCharacter ℂ (q * k)) : ℕ :=
  Nat.gcd ψ.conductor (kCompl q k) * kPart q k

/-- Primitive characters mod `qk` have size `q`. -/
theorem charSize_of_isPrimitive {q k : ℕ} (hq : q ≠ 0) {ψ : DirichletCharacter ℂ (q * k)}
    (hψ : ψ.IsPrimitive) : charSize ψ = q := by
  unfold charSize
  rw [hψ, Nat.gcd_eq_right ((kCompl_dvd hq k).trans (dvd_mul_right q k)), mul_comm,
    kPart_mul_kCompl hq]

open scoped Classical in
/-- The integrand of `S_P`: Young's smooth sum over the `ψ mod qk` with `P q ψ`. -/
noncomputable def smoothGP (w : YWeight) {k : ℕ} (P : (q : ℕ) → DirichletCharacter ℂ (q * k) → Prop)
    (Q : ℝ) (T N : ℝ) (α : ℕ × ℕ → ℂ) (t : ℝ) : ℝ :=
  w.w (|t| / T) * ∑ q ∈ moduliW Q, w.w (q / Q) *
    ∑ ψ : DirichletCharacter ℂ (q * k) with P q ψ,
      ((q * k : ℕ) : ℝ) / ((q * k).totient : ℝ) * ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2

/-- Young's `S_P`. -/
noncomputable def smoothSumP (w : YWeight) {k : ℕ}
    (P : (q : ℕ) → DirichletCharacter ℂ (q * k) → Prop) (Q T N : ℝ) (α : ℕ × ℕ → ℂ) : ℝ :=
  ∫ t, smoothGP w P Q T N α t

theorem continuous_smoothGP (w : YWeight) {k : ℕ}
    (P : (q : ℕ) → DirichletCharacter ℂ (q * k) → Prop) (Q T N : ℝ) (α : ℕ × ℕ → ℂ) :
    Continuous (smoothGP w P Q T N α) := by
  unfold smoothGP
  refine (w.continuous.comp (continuous_abs.div_const T)).mul
    (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun ψ _ ↦ continuous_const.mul ?_))
  exact (continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_lam1 ψ p)).norm.pow 2

theorem integrable_smoothGP (w : YWeight) {k : ℕ}
    (P : (q : ℕ) → DirichletCharacter ℂ (q * k) → Prop) {Q T N : ℝ} (hT : 0 < T)
    (α : ℕ × ℕ → ℂ) : Integrable (smoothGP w P Q T N α) := by
  refine (continuous_smoothGP w P Q T N α).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * T)) (b := 2 * T)) fun t ht ↦ ?_
  have hw : w.w (|t| / T) = 0 := by
    by_contra h
    have := (w.supp _ h).2
    rw [div_lt_iff₀ hT] at this
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h' | h'
    · rw [abs_of_neg (by linarith)] at this; linarith
    · rw [abs_of_pos (by linarith)] at this; linarith
  unfold smoothGP
  rw [hw, zero_mul]

theorem smoothSum_eq_P (w : YWeight) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) :
    smoothSum w Q k T N α = smoothSumP w (k := k) (fun _ ψ ↦ ψ.IsPrimitive) Q T N α := rfl

open scoped Classical in
/-- `S_P = S_∞ − S_{¬P}`. -/
theorem smoothGP_add_not (w : YWeight) {k : ℕ}
    (P : (q : ℕ) → DirichletCharacter ℂ (q * k) → Prop) (Q T N : ℝ) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    smoothGP w P Q T N α t + smoothGP w (fun q ψ ↦ ¬ P q ψ) Q T N α t =
      smoothGP w (k := k) (fun _ _ ↦ True) Q T N α t := by
  unfold smoothGP
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← mul_add]
  congr 1
  rw [sum_filter_add_sum_filter_not]
  simp

open scoped Classical in
/-- `S_P ≤ S_{P'}` when `P ⊆ P'` on the moduli `q > Q/4` that `w` sees. -/
theorem smoothGP_mono (w : YWeight) {k : ℕ}
    {P P' : (q : ℕ) → DirichletCharacter ℂ (q * k) → Prop} {Q : ℝ} (hQ : 0 < Q)
    (h : ∀ q : ℕ, Q / 4 < q → ∀ ψ, P q ψ → P' q ψ) (T N : ℝ) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    smoothGP w P Q T N α t ≤ smoothGP w P' Q T N α t := by
  unfold smoothGP
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ ↦ ?_) (w.nonneg _)
  by_cases hq : Q / 4 < q
  · refine mul_le_mul_of_nonneg_left ?_ (w.nonneg _)
    refine sum_le_sum_of_subset_of_nonneg (fun ψ hψ ↦ ?_) fun ψ _ _ ↦
      mul_nonneg (by positivity) (sq_nonneg _)
    rw [mem_filter] at hψ ⊢
    exact ⟨hψ.1, h q hq ψ hψ.2⟩
  · have : w.w (q / Q) = 0 := by
      by_contra h0
      have := (w.supp _ h0).1
      rw [lt_div_iff₀ hQ] at this
      exact hq (by linarith)
    simp [this]

/-- **The conductor split**: for `Y ≤ Q/4`, `S ≤ S_∞ − S_{≤Y}`, where `S_∞` sums over all
`ψ mod qk` and `S_{≤Y}` over the `ψ` of size `cond_{q'}(ψ) r_k ≤ Y`. -/
theorem smoothSum_le_sub (w : YWeight) {Q T N Y : ℝ} {k : ℕ} (hQ : 0 < Q) (hT : 0 < T)
    (hY : Y ≤ Q / 4) (α : ℕ × ℕ → ℂ) :
    smoothSum w Q k T N α ≤ smoothSumP w (k := k) (fun _ _ ↦ True) Q T N α -
      smoothSumP w (k := k) (fun _ ψ ↦ (charSize ψ : ℝ) ≤ Y) Q T N α := by
  rw [smoothSum_eq_P, le_sub_iff_add_le]
  unfold smoothSumP
  rw [← integral_add (integrable_smoothGP w _ hT α) (integrable_smoothGP w _ hT α)]
  refine integral_mono ((integrable_smoothGP w _ hT α).add (integrable_smoothGP w _ hT α))
    (integrable_smoothGP w _ hT α) fun t ↦ ?_
  rw [← smoothGP_add_not w (fun q ψ ↦ ¬ (charSize ψ : ℝ) ≤ Y)]
  simp only [not_not]
  refine add_le_add_left (smoothGP_mono w hQ (fun q hq ψ hψ ↦ ?_) T N α t) _
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero] at hq
    linarith
  rw [charSize_of_isPrimitive hq0 hψ]
  linarith

end Young.Hybrid
