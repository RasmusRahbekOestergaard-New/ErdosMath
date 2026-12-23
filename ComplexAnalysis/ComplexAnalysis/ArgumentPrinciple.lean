import Mathlib

/-!
Statement of the weighted argument principle, which is already proved on Prove2Me as
`Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt`
(id `ce9dc355-fa99-5c5e-af90-5119e18d13b5`). The proof lives there; this file only restates it
(with `sorry`) so that `ComplexAnalysis.Rouche` builds locally, exactly as a Prove2Me solution
imports `Theorems.Thm_Complex_circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt`.
-/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open scoped Real

theorem Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt
    {R G : ℂ → ℂ} {z₀ t : ℂ} {r : ℝ} (hr : 0 < r)
    (hR : ∀ z ∈ Metric.closedBall z₀ r, AnalyticAt ℂ R z)
    (hG : ∀ z ∈ Metric.closedBall z₀ r, AnalyticAt ℂ G z)
    (hne : ∀ z ∈ Metric.sphere z₀ r, R z ≠ t) :
    ∃ Z : Finset ℂ, (∀ a, a ∈ Z ↔ a ∈ Metric.ball z₀ r ∧ R a = t) ∧
      (∮ z in C(z₀, r), G z * deriv R z / (R z - t)) =
        2 * π * Complex.I *
          ∑ a ∈ Z, (analyticOrderNatAt (fun z => R z - t) a : ℂ) * G a := by sorry
