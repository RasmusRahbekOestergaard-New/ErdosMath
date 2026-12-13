import Mathlib

open MeasureTheory Complex Real Set Filter FourierTransform

namespace ElliottHalberstam

/-- The kernel `1/((c + 2πiξ)(c + 1 + 2πiξ))`. -/
noncomputable def perronKernel (c ξ : ℝ) : ℂ :=
  1 / (((c : ℂ) + 2 * π * ξ * I) * ((c : ℂ) + 1 + 2 * π * ξ * I))

/-- The function `v ↦ e^{-cv} − e^{-(c+1)v}` on `v ≥ 0`, extended by zero. -/
noncomputable def perronFun (c v : ℝ) : ℂ :=
  if 0 ≤ v then cexp (-(c : ℂ) * v) - cexp (-((c : ℂ) + 1) * v) else 0

end ElliottHalberstam
