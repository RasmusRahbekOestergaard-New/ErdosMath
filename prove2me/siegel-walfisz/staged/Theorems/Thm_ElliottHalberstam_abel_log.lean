import Mathlib

open Finset Real ArithmeticFunction

theorem ElliottHalberstam.abel_log (f : ℕ → ℝ) (hf : f 1 = 0) {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Ioc 0 N, f m * Real.log m = (∑ m ∈ Ioc 0 N, f m) * Real.log N -
      ∑ n ∈ Ico 2 N, (∑ m ∈ Ioc 0 n, f m) *
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log n) := by sorry
