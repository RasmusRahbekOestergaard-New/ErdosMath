import Mathlib

namespace QubitFreqSensing

/-- **Theorem 5.4** (Rouché's theorem; Chen, Coladangelo, Li, Zhang, manuscript (STOC 2027
submission), Theorem 5.4, p.17). "Suppose f, g are two holomorphic functions on an open neighborhood
of the closed disc Dr, and suppose that |g(z)| < |f(z)| for all |z| = r. Then f and f + g have the
same number of zeros (counting multiplicity) on the open disc Dr."

**Formalization Note** "Holomorphic on an open neighborhood of the closed disc" is
`AnalyticOnNhd ℂ · (closedBall 0 r)`. The number of zeros counted with multiplicity on the open disc
`D_r = ball 0 r` is `∑ᶠ z ∈ ball 0 r, analyticOrderNatAt F z` (the order of vanishing of `F` at `z`,
`0` where `F z ≠ 0`); under the hypotheses neither `f` nor `f + g` vanishes on the circle or
identically, so both sums are finite sums of finite orders. -/
theorem theorem_5_4 (f g : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 r))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 r))
    (hlt : ∀ z : ℂ, ‖z‖ = r → ‖g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt f z) =
      ∑ᶠ z ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt (f + g) z := by sorry

end QubitFreqSensing
