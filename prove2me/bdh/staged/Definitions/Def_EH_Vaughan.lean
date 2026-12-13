import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

/-- `f_{≤U}`: the arithmetic function `f` restricted to `n ≤ U`. -/
def low (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≤ U then f n else 0, by simp⟩

/-- `f_{>U}`: the arithmetic function `f` restricted to `n > U`. -/
def high (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≤ U then 0 else f n, by simp⟩

@[simp] theorem low_apply (f : ArithmeticFunction ℝ) (U n : ℕ) :
    low f U n = if n ≤ U then f n else 0 := rfl

@[simp] theorem high_apply (f : ArithmeticFunction ℝ) (U n : ℕ) :
    high f U n = if n ≤ U then 0 else f n := rfl

end ElliottHalberstam
