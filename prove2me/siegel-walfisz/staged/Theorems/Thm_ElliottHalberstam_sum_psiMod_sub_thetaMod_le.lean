import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_ThetaForm

open Finset Real ArithmeticFunction

theorem ElliottHalberstam.sum_psiMod_sub_thetaMod_le {x : ℝ} (hx : 1 ≤ x) (Q : ℕ) (a : ∀ q : ℕ, ZMod q) {T : ℝ}
    (hT : 0 < T) :
    ∑ q ∈ Icc 1 Q, (psiMod x q (a q) - thetaMod x q (a q)) ≤
      2 * (2 + Real.log x) ^ 2 * (Q * (T + 1) + 8 * x * (2 + Real.log x) ^ 2 / T) := by sorry
