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

/-- Every entire function has an entire primitive. -/
lemma exists_hasDerivAt_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ F : ℂ → ℂ, ∀ z, HasDerivAt F (f z) z :=
  ⟨fun w => Complex.wedgeIntegral 0 w f, fun z =>
    Complex.IsConservativeOn.hasDerivAt_wedgeIntegral (r := ‖z‖ + 1) hf.continuous.continuousOn
      (by rw [mem_ball_zero_iff]; linarith) hf.differentiableOn.isConservativeOn⟩

/-- A zero-free entire function has an entire logarithm. -/
lemma exists_eq_exp_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : ∀ z, f z ≠ 0) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ z, f z = cexp (L z) := by
  have hf' : Differentiable ℂ (deriv f) := fun z =>
    ((hf.differentiableOn.analyticOnNhd isOpen_univ).deriv z (mem_univ z)).differentiableAt
  obtain ⟨F, hF⟩ := exists_hasDerivAt_of_differentiable (f := fun z => deriv f z / f z)
    (fun z => (hf' z).div (hf z) (h0 z))
  have hFd : Differentiable ℂ F := fun z => (hF z).differentiableAt
  set k := fun z => f z * cexp (-F z)
  have hk : ∀ z, HasDerivAt k 0 z := by
    intro z
    have := (hf z).hasDerivAt.mul ((hF z).neg.cexp)
    have h' : f z * (deriv f z / f z) = deriv f z := mul_div_cancel₀ _ (h0 z)
    have e : deriv f z * cexp ((-F) z) + f z * (cexp ((-F) z) * -(deriv f z / f z)) = 0 := by
      linear_combination (-cexp ((-F) z)) * h'
    rw [e] at this
    exact this
  have hkc : ∀ z, k z = k 0 := fun z =>
    is_const_of_deriv_eq_zero (fun z => (hk z).differentiableAt) (fun z => (hk z).deriv) z 0
  have hk0 : k 0 ≠ 0 := mul_ne_zero (h0 0) (Complex.exp_ne_zero _)
  refine ⟨fun z => F z + Complex.log (k 0), hFd.add_const _, fun z => ?_⟩
  rw [Complex.exp_add, Complex.exp_log hk0, ← hkc z]
  simp only [k]
  rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

end ComplexAnalysisExtra

open ComplexAnalysisExtra

theorem solution {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h1 : ∀ z, f z ^ 2 + g z ^ 2 = 1) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, f z = Complex.cos (h z) ∧ g z = Complex.sin (h z) := by
  have hprod : ∀ z, (f z + I * g z) * (f z - I * g z) = 1 := fun z => by
    rw [← h1 z]; ring_nf; rw [I_sq]; ring
  have hne : ∀ z, f z + I * g z ≠ 0 := fun z h => by
    have := hprod z; rw [h, zero_mul] at this; exact zero_ne_one this
  obtain ⟨L, hL, hLe⟩ := exists_eq_exp_of_ne_zero (hf.add (hg.const_mul I)) hne
  refine ⟨fun z => -I * L z, hL.const_mul _, fun z => ?_⟩
  have he : cexp (L z) = f z + I * g z := (hLe z).symm
  have he' : cexp (-L z) = f z - I * g z := by
    rw [Complex.exp_neg, he]
    exact (eq_inv_of_mul_eq_one_right (hprod z)).symm
  have hI1 : -I * L z * I = L z := by ring_nf; rw [I_sq]; ring
  have hI2 : -(-I * L z) * I = -L z := by ring_nf; rw [I_sq]; ring
  constructor
  · rw [Complex.cos, hI1, hI2, he, he']; ring
  · rw [Complex.sin, hI1, hI2, he, he']; ring_nf; rw [I_sq]; ring
