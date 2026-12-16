import Mathlib
import Definitions.Def_EH_Level05005

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem E_nonneg (x q : ℕ) : 0 ≤ E x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The sum defining `EH(θ)` is monotone in `θ` (for `x ≥ 1`). -/
theorem sum_E_mono {θ θ' : ℝ} (h : θ' ≤ θ) {x : ℕ} (hx : 1 ≤ x) :
    ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ'⌋₊, E x q ≤ ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ ↦ E_nonneg x q
  refine Icc_subset_Icc_right (Nat.floor_le_floor ?_)
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) h

/-- `EH(θ)` implies `EH(θ')` for every `θ' ≤ θ`. -/
theorem EHLevel.mono {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : EHLevel θ) : EHLevel θ' := by
  intro A hA
  obtain ⟨C, hC, hb⟩ := hθ A hA
  exact ⟨C, hC, fun x hx ↦ (sum_E_mono h (by omega)).trans (hb x hx)⟩

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution (h : EHLevel (1001 / 2000)) : EHLevel (5001 / 10000) :=
  EHLevel.mono (by norm_num) h
