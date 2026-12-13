import Mathlib
import Definitions.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.abel_count (f : ℕ → ℝ) (hf : f 1 = 0) {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Ioc 0 N, f m = (∑ m ∈ Ioc 0 N, f m * Real.log m) / Real.log N +
      ∑ n ∈ Ico 2 N, (∑ m ∈ Ioc 0 n, f m * Real.log m) *
        (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by sorry
