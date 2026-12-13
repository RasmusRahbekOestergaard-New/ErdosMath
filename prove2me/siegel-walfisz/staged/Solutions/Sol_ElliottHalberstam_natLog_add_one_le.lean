import Mathlib
import Definitions.Def_EH_ThetaForm

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

theorem two_thirds_le_log_two : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {x : ℝ} (hx : 2 < x) {M : ℕ} (hM : (M : ℝ) ≤ x) :
    ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
  have hl2 := two_thirds_le_log_two
  have hL : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx.le
  have h1 : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log x := by
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · simp; linarith
    · have hpow : (2 : ℝ) ^ Nat.log 2 M ≤ M := by
        exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
      have := Real.log_le_log (by positivity) (hpow.trans hM)
      rwa [Real.log_pow] at this
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 M)]
