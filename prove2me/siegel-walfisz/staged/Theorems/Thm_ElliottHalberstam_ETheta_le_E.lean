import Mathlib
import Definitions.Def_EH_Basic
import Definitions.Def_EH_ThetaForm

open Finset Real ArithmeticFunction

theorem ElliottHalberstam.ETheta_le_E {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) :
    ETheta N q ≤ Real.log N * E N q +
      ∑ n ∈ Ico 2 N, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) * E n q := by sorry
