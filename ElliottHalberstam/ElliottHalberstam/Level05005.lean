import ElliottHalberstam.PrimeFourthMoment

/-!
# Stage 9 — Testing 0.5005 and 0.5001

The baseline is unconditional. The two higher levels are conclusions
of implications, each with a stated and still open moment hypothesis.
-/

open Finset
open scoped Classical

namespace ElliottHalberstam

/-- On the window above x^σ, the maximum discrepancy is at most
12 log x times x^(1-σ). -/
theorem primeWindow_E_le {σ θ : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x)
    {q : ℕ} (hq : q ∈ primeWindow σ θ x) :
    E x q ≤ 12 * Real.log x * (x : ℝ) ^ (1 - σ) := by
  obtain ⟨h₁, h₂⟩ := primeWindow_mem hθ hx hq
  have hx' : (2 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hc : (x : ℝ) ^ σ ≤ q := (Nat.lt_of_floor_lt (mem_Ioc.mp hq).1).le
  have ht : (q : ℝ) ≤ (q.totient : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ) := by
    exact_mod_cast le_totient_mul q
  have hq' := ht.trans (mul_le_mul_of_nonneg_left
    (natLog_add_one_le hx' (by exact_mod_cast h₂ : (q : ℝ) ≤ x)) (Nat.cast_nonneg _))
  have he : (x : ℝ) ^ σ * (x : ℝ) ^ (1 - σ) = x := by
    rw [← Real.rpow_add hx0, show σ + (1 - σ) = 1 by ring, Real.rpow_one]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hx0 σ)
  calc
    _ ≤ q.totient * (3 * Real.log x) * E x q :=
      mul_le_mul_of_nonneg_right (hc.trans hq') (E_nonneg x q)
    _ = 3 * Real.log x * (q.totient * E x q) := by ring
    _ ≤ 3 * Real.log x * (4 * x) :=
      mul_le_mul_of_nonneg_left (totient_mul_E_le_four h₁ h₂) (by positivity)
    _ = _ := by
      linear_combination -12 * Real.log x * he

/-- An explicit baseline for the exceptional fourth moment. It uses no
distribution hypothesis. Its exponent falls short for θ ≥ 1/2 when σ < 1/2. -/
theorem exceptionalFourth_baseline {σ θ : ℝ} (hθ : θ ≤ 1) (A : ℝ) {x : ℕ} (hx : 2 < x) :
    exceptionalFourth σ θ A x ≤ 55296 * (Real.log x ^ 5 * (x : ℝ) ^ (4 - 3 * σ)) := by
  let S := exceptionalModuli σ θ A x
  have hx' : (2 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hs : ∑ q ∈ S, E x q ≤ 32 * x * Real.log x ^ 2 := by
    calc
      _ ≤ ∑ q ∈ S, (q.totient : ℝ)⁻¹ * (4 * x) := by
        refine sum_le_sum fun q hq ↦ ?_
        obtain ⟨h1, h2⟩ := primeWindow_mem hθ hx (mem_filter.mp hq).1
        have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 h1
        rw [inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
        exact totient_mul_E_le_four h1 h2
      _ ≤ 8 * Real.log x ^ 2 * (4 * x) := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity))
          (sum_inv_totient_le_sq hx' (primeCut_le hθ hx))
        exact fun q hq ↦ primeWindow_subset σ θ x (mem_filter.mp hq).1
      _ = _ := by ring
  let M := 12 * Real.log x * (x : ℝ) ^ (1 - σ)
  have hm : 0 ≤ M := by unfold M; positivity
  calc
    _ ≤ ∑ q ∈ S, M ^ 3 * E x q := by
      refine sum_le_sum fun q hq ↦ ?_
      rw [show 4 = 3 + 1 from rfl, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (E_nonneg x q)
        (primeWindow_E_le hθ hx (mem_filter.mp hq).1) 3) (E_nonneg x q)
    _ ≤ M ^ 3 * (32 * x * Real.log x ^ 2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      have he : (x : ℝ) ^ (4 - 3 * σ) = ((x : ℝ) ^ (1 - σ)) ^ 3 * x := by
        rw [show 4 - 3 * σ = (1 - σ) * (3 : ℕ) + 1 by push_cast; ring,
          Real.rpow_add hx0, Real.rpow_mul_natCast hx0.le, Real.rpow_one]
      unfold M
      rw [he]
      ring

/-- This particular baseline can only meet the strict power test when θ < σ. -/
theorem baseline_meets_test_iff (σ θ : ℝ) :
    4 - 3 * σ < 4 - 3 * θ ↔ θ < σ := by constructor <;> intro h <;> linarith

/-- A fixed reference cutoff just inside the unconditional range. -/
noncomputable abbrev referenceLevel : ℝ := 49999 / 100000

theorem referenceLevel_EH : EHLevel referenceLevel :=
  bombieriVinogradov _ (by norm_num [referenceLevel])

theorem level05005_iff_weight :
    EHLevel (1001 / 2000) ↔ ExceptionalWeightBound referenceLevel (1001 / 2000) :=
  ehLevel_iff_exceptionalWeight (by norm_num [referenceLevel]) (by norm_num)

theorem level05001_iff_weight :
    EHLevel (5001 / 10000) ↔ ExceptionalWeightBound referenceLevel (5001 / 10000) :=
  ehLevel_iff_exceptionalWeight (by norm_num [referenceLevel]) (by norm_num)

/-- A sufficient moment exponent for 0.5005, allowing any fixed logarithmic loss. -/
theorem level05005_of_fourth {β : ℝ} {k : ℕ} (hb : β < 24985 / 10000)
    (h : FourthPowerBound referenceLevel (1001 / 2000) β k) :
    EHLevel (1001 / 2000) :=
  ehLevel_of_fourthPower (by norm_num [referenceLevel]) (by norm_num) (by linarith) h

/-- A weaker sufficient estimate on a smaller range for 0.5001. -/
theorem level05001_of_fourth {β : ℝ} {k : ℕ} (hb : β < 24997 / 10000)
    (h : FourthPowerBound referenceLevel (5001 / 10000) β k) :
    EHLevel (5001 / 10000) :=
  ehLevel_of_fourthPower (by norm_num [referenceLevel]) (by norm_num) (by linarith) h

theorem level05001_of_level05005 (h : EHLevel (1001 / 2000)) : EHLevel (5001 / 10000) :=
  EHLevel.mono (by norm_num) h

/-- A cardinality test for the exceptional weight. Every exceptional
modulus exceeds x^σ, so its reciprocal totient is at most 3 log x / x^σ. -/
theorem exceptionalWeight_mul_le_card {σ θ : ℝ} (hθ : θ ≤ 1) (A : ℝ) {x : ℕ} (hx : 2 < x) :
    exceptionalWeight σ θ A x * (x : ℝ) ^ σ ≤
      ((exceptionalModuli σ θ A x).card : ℝ) * (3 * Real.log x) := by
  have hx' : (2 : ℝ) < x := by exact_mod_cast hx
  rw [exceptionalWeight, sum_mul]
  calc
    _ ≤ ∑ _q ∈ exceptionalModuli σ θ A x, 3 * Real.log x := by
      refine sum_le_sum fun q hq ↦ ?_
      have hw : q ∈ primeWindow σ θ x := (mem_filter.mp hq).1
      obtain ⟨h₁, h₂⟩ := primeWindow_mem hθ hx hw
      have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 h₁
      have hc : (x : ℝ) ^ σ ≤ q := (Nat.lt_of_floor_lt (mem_Ioc.mp hw).1).le
      have ht : (q : ℝ) ≤ (q.totient : ℝ) * ((Nat.log 2 q + 1 : ℕ) : ℝ) := by
        exact_mod_cast le_totient_mul q
      rw [inv_mul_eq_div, div_le_iff₀ hp, mul_comm]
      exact hc.trans (ht.trans (mul_le_mul_of_nonneg_left
        (natLog_add_one_le hx' (by exact_mod_cast h₂ : (q : ℝ) ≤ x)) hp.le))
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Failure forces arbitrarily large clusters of exceptional moduli.
The exponent A is fixed before the size threshold N and multiplier K. -/
theorem many_exceptional_of_not_ehLevel {σ θ : ℝ} (hσ : σ < 1 / 2) (hθ : θ ≤ 1)
    (hf : ¬ EHLevel θ) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, ∀ K > (0 : ℝ), ∃ x : ℕ, N < x ∧ 2 < x ∧
      K * (x : ℝ) ^ σ / Real.log x ^ (A + 1) < ((exceptionalModuli σ θ A x).card : ℝ) := by
  have hn := mt (ehLevel_iff_exceptionalWeight hσ hθ).mpr hf
  unfold ExceptionalWeightBound at hn
  push Not at hn
  obtain ⟨A, hA, ha⟩ := hn
  refine ⟨A, hA, fun N K hK ↦ ?_⟩
  let f := fun y : ℕ ↦ exceptionalWeight σ θ A y * Real.log y ^ A
  obtain ⟨m, _, hm⟩ := exists_max_image (range (N + 1)) f (by simp)
  let C := max (3 * K) (f m)
  have hc : 3 * K ≤ C := le_max_left _ _
  obtain ⟨x, hx, hw⟩ := ha C (by linarith)
  have hx' : (2 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hla : 0 < Real.log x ^ A := by positivity
  have hbig : C < f x := (div_lt_iff₀ hla).mp hw
  have hN : N < x := by
    by_contra! h
    exact (not_lt.mpr ((hm x (mem_range.mpr (by omega))).trans (le_max_right _ _))) hbig
  refine ⟨x, hN, hx, ?_⟩
  rw [Real.rpow_add hl, Real.rpow_one, div_lt_iff₀ (by positivity)]
  have hw' := mul_lt_mul_of_pos_right (hc.trans_lt hbig) (Real.rpow_pos_of_pos hx0 σ)
  unfold f at hw'
  have hu := mul_le_mul_of_nonneg_right (exceptionalWeight_mul_le_card (σ := σ) hθ A hx) hla.le
  linarith only [hw', hu]

end ElliottHalberstam
