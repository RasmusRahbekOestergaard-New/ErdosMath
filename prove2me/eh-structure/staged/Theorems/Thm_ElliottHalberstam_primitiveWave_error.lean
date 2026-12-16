import Mathlib
import Definitions.Def_EH_PrimitiveCancellation

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.primitiveWave_error (x : ℝ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    |abs (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) -
      ‖primitiveWave x a‖ / (q.totient : ℝ)| ≤
        (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) := by sorry
