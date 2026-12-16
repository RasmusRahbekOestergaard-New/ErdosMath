import Mathlib
import Definitions.Def_EH_Endpoint

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem E_nonneg (x q : ℕ) : 0 ≤ E x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

end ElliottHalberstam
end

open Finset Real
open ElliottHalberstam
theorem solution (h : FriedlanderGranvilleStrongStatement) :
    FriedlanderGranvilleStatement := by
  intro hall
  refine h 1 one_pos fun A hA ↦ ?_
  obtain ⟨C, hC, hb⟩ := hall A hA
  refine ⟨C, hC, fun x hx ↦ le_trans ?_ (hb x hx)⟩
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right ?_) fun q _ _ ↦ E_nonneg x q
  have hx' : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx'
  refine Nat.floor_le_of_le ?_
  rw [Real.rpow_one]
  exact div_le_self (by positivity) hlog
