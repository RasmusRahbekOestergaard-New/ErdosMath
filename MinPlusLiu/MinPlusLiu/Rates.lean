/-
The rate comparisons quoted in the integer part of Theorem 1.1 and Proposition 4.2.
-/
import Mathlib
import MinPlusLiu.Statement

namespace MinPlusLiu

open Statement

/-- «Since `3 − p < σ < 2.8543`, Proposition 4.2 and Theorem 3.1 suffice.» -/
theorem rate_chain : 3 - p < σ ∧ σ < 2.8543 := by
  unfold p σ; norm_num

/-- Proposition 4.2: «Building the filter costs rate `9/4 + 4p/3 < 3 − p`, and the complete counts
cost `9/4 + p`.» Both are below `3 − p`. -/
theorem filter_rates : (9 / 4 : ℚ) + 4 * p / 3 < 3 - p ∧ (9 / 4 : ℚ) + p < 3 - p := by
  unfold p; norm_num

/-- Lemma 4.1 with `t = 2`: the two filter rates `uⱼ = 2^{-j} p / (1 − 2^{-t})` are `2p/3, p/3`, they
sum to `p`. -/
theorem filter_stage_rates :
    let u₁ := (1 / 2 : ℚ) * p / (1 - 1 / 4)
    let u₂ := (1 / 4 : ℚ) * p / (1 - 1 / 4)
    u₁ = 2 * p / 3 ∧ u₂ = p / 3 ∧ u₁ + u₂ = p := by
  intro u₁ u₂
  refine ⟨by ring, by ring, by ring⟩

end MinPlusLiu
