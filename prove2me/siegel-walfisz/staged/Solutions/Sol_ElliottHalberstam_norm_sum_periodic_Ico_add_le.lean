import Mathlib
import Definitions.Def_EH_DirichletSeriesBounds
import Theorems.Thm_ElliottHalberstam_sum_Ico_period

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution (f : ZMod q → ℂ) (h0 : ∑ i, f i = 0)
    (h1 : ∀ i, ‖f i‖ ≤ 1) (a L : ℕ) : ‖∑ n ∈ Ico a (a + L), f (n : ZMod q)‖ ≤ q := by
  induction L using Nat.strong_induction_on generalizing a with
  | _ L ih =>
    by_cases hL : L < q
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Ico a (a + L), ‖f (n : ZMod q)‖ ≤ ∑ _n ∈ Ico a (a + L), (1 : ℝ) :=
            sum_le_sum fun n _ ↦ h1 _
        _ ≤ q := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
            exact_mod_cast (by omega : a + L - a ≤ q)
    · have hq : 0 < q := NeZero.pos q
      have h := ih (L - q) (by omega) (a + q)
      rw [← sum_Ico_consecutive _ (show a ≤ a + q by omega) (show a + q ≤ a + L by omega),
        sum_Ico_period f a, h0, zero_add]
      rwa [show a + q + (L - q) = a + L by omega] at h
