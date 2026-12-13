import Mathlib
import Definitions.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.E_le_ETheta {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) :
    E N q ≤ 1 / Real.log N * ETheta N q +
      ∑ n ∈ Ico 2 N, (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) * ETheta n q := by sorry
