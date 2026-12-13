import Mathlib
import Definitions.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ B ≤ K * x ^ δ := by
  set ε := δ / B with hε
  have hεpos : 0 < ε := div_pos hδ hB
  refine ⟨(2 + 1 / ε) ^ B, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le hεpos
  have h2 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx hεpos.le
  have h3 : 2 + Real.log x ≤ (2 + 1 / ε) * x ^ ε := by
    have : x ^ ε / ε = (1 / ε) * x ^ ε := by ring
    nlinarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  calc (2 + Real.log x) ^ B ≤ ((2 + 1 / ε) * x ^ ε) ^ B :=
        Real.rpow_le_rpow (by linarith) h3 hB.le
    _ = (2 + 1 / ε) ^ B * x ^ δ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le]
        congr 2
        rw [hε]; field_simp
