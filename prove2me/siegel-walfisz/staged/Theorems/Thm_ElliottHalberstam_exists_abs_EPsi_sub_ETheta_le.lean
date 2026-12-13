import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_ThetaForm

open Finset Real ArithmeticFunction

theorem ElliottHalberstam.exists_abs_EPsi_sub_ETheta_le (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ a : ZMod q, |EPsi x q - ETheta x q| ≤
      (psiMod x q a - thetaMod x q a) +
        (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ) := by sorry
