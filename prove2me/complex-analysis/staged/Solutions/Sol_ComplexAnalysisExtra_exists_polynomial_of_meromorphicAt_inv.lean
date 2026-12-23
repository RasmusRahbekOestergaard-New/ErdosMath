import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Meromorphic.Order

open Complex Filter Topology Metric Set Function
open scoped ComplexConjugate

namespace ComplexAnalysisExtra

/-- **Liouville's theorem with polynomial growth.** An entire function with
`‖f z‖ ≤ C (1 + ‖z‖) ^ n` is a polynomial of degree at most `n`. -/
theorem exists_polynomial_of_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C : ℝ} {n : ℕ}
    (hb : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ n) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ ∀ z, f z = p.eval z := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0); simpa using this
  have hvan : ∀ k, n < k → iteratedDeriv k f 0 = 0 := by
    intro k hk
    rw [← norm_le_zero_iff]
    set K : ℝ := k.factorial * C * 2 ^ n
    refine ge_of_tendsto (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ => K / R) atTop (𝓝 0)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := by linarith
    have hest := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (C := C * (2 * R) ^ n)
      k hR0 hf.diffContOnCl (fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz
        refine (hb z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hC)
        rw [hz]; linarith)
    refine hest.trans ?_
    rw [div_le_div_iff₀ (by positivity) hR0, mul_pow]
    have hkn : R ^ (n + 1) ≤ R ^ k := pow_le_pow_right₀ hR (by omega)
    have : (k.factorial : ℝ) * (C * (2 ^ n * R ^ n)) * R = K * R ^ (n + 1) := by
      simp only [K]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hkn (by positivity)
  refine ⟨∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0) * Polynomial.X ^ k, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by simp at hk; omega)
  · intro z
    rw [← taylorSeries_eq_of_entire' 0 z hf, tsum_eq_sum (s := Finset.range (n + 1))]
    · simp [Polynomial.eval_finsetSum]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [hvan k (by omega)]

end ComplexAnalysisExtra

open ComplexAnalysisExtra

theorem solution {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hmero : MeromorphicAt (fun w => f w⁻¹) 0) : ∃ p : Polynomial ℂ, ∀ z, f z = p.eval z := by
  obtain ⟨n, hn⟩ := hmero
  obtain ⟨r, hr, hM⟩ : ∃ r > 0, ∀ w : ℂ, ‖w‖ < r →
      ‖(w - 0) ^ n • f w⁻¹‖ ≤ ‖(0 - 0 : ℂ) ^ n • f (0 : ℂ)⁻¹‖ + 1 := by
    have := hn.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨r, hr, fun w hw => (h (by simpa using hw)).le⟩
  set M := ‖(0 - 0 : ℂ) ^ n • f (0 : ℂ)⁻¹‖ + 1
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r⁻¹).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self (by positivity)))
  have hbound : ∀ z, ‖f z‖ ≤ (B + M) * (1 + ‖z‖) ^ n := by
    intro z
    have h1 : 1 ≤ (1 + ‖z‖) ^ n := one_le_pow₀ (by linarith [norm_nonneg z])
    by_cases hz : ‖z‖ ≤ r⁻¹
    · have := hB z (by simpa using hz)
      nlinarith
    · push Not at hz
      have hzpos : 0 < ‖z‖ := lt_trans (by positivity) hz
      have hw : ‖z⁻¹‖ < r := by
        rw [norm_inv]; exact (inv_lt_comm₀ hr hzpos).1 hz
      have := hM z⁻¹ hw
      simp only [sub_zero, smul_eq_mul, inv_inv, norm_mul, norm_pow, norm_inv] at this
      have hzn : 0 < ‖z‖ ^ n := pow_pos hzpos n
      have hfz : ‖f z‖ ≤ M * ‖z‖ ^ n := by
        rw [inv_pow, inv_mul_le_iff₀ hzn] at this; linarith
      have : ‖z‖ ^ n ≤ (1 + ‖z‖) ^ n := pow_le_pow_left₀ hzpos.le (by linarith) n
      nlinarith
  obtain ⟨p, -, hp⟩ := exists_polynomial_of_norm_le hf hbound
  exact ⟨p, hp⟩
