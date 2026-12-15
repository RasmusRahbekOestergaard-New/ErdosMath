import Mathlib
import Definitions.Def_KL_Moments

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.totient_mul_norm_pow_four_le (a : (ZMod q)ˣ) (b : ZMod q) :
    (q.totient : ℝ) * ‖kloosterman (a : ZMod q) b‖ ^ 4 ≤ (q : ℝ) ^ 2 * fourCount q := by sorry
