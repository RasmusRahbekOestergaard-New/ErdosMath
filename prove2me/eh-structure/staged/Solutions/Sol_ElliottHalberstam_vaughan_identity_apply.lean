import Mathlib
import Definitions.Def_EH_Vaughan
import Theorems.Thm_ElliottHalberstam_vaughan_identity

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
theorem solution (U V : ℕ) {n : ℕ} (hn : V < n) :
    Λ n = (low (μ : ArithmeticFunction ℝ) U * log) n
        - (low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ)) n
        + (high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ)) n := by
  have h0 := vaughan_identity U V
  have h : (Λ : ArithmeticFunction ℝ)
      + low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ) =
      low Λ V + low (μ : ArithmeticFunction ℝ) U * log
        + high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ) := by
    linear_combination h0
  have h' := congrArg (fun f : ArithmeticFunction ℝ ↦ f n) h
  simp only [ArithmeticFunction.add_apply] at h'
  have hl : low Λ V n = 0 := by simp [not_le.2 hn]
  rw [hl] at h'
  linarith
