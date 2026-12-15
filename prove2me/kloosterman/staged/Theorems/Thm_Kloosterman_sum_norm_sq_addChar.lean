import Mathlib
import Definitions.Def_KL_Moments

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.sum_norm_sq_addChar {ι : Type*} [Fintype ι] (u w : ι → ZMod q) :
    ∑ ab : ZMod q × ZMod q, ‖∑ s, ZMod.stdAddChar (ab.1 * u s + ab.2 * w s)‖ ^ 2 =
      (q : ℝ) ^ 2 * (univ.filter fun st : ι × ι ↦ u st.1 = u st.2 ∧ w st.1 = w st.2).card := by sorry
