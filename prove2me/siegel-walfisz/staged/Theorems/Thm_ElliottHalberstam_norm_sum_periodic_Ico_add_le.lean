import Mathlib
import Definitions.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_sum_periodic_Ico_add_le (f : ZMod q → ℂ) (h0 : ∑ i, f i = 0)
    (h1 : ∀ i, ‖f i‖ ≤ 1) (a L : ℕ) : ‖∑ n ∈ Ico a (a + L), f (n : ZMod q)‖ ≤ q := by sorry
