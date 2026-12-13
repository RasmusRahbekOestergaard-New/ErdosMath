/-
Vaughan's identity for the von Mangoldt function.
-/
import Mathlib

/-!
# Vaughan's identity

For an arithmetic function `f` write `f_{≤U}` for `f` restricted to `n ≤ U` (`low f U`) and
`f_{>U}` for `f` restricted to `n > U` (`high f U`).  Vaughan's identity is

`Λ = Λ_{≤V} + μ_{≤U} * log − μ_{≤U} * Λ_{≤V} * ζ + μ_{>U} * Λ_{>V} * ζ`

as an identity of arithmetic functions under Dirichlet convolution (`vaughan_identity`).
For `n > V` the first term vanishes (`vaughan_identity_apply`).  This is the decomposition
of `∑ Λ(n) χ(n)` into type I and type II sums used in the proof of Bombieri–Vinogradov.
-/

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

theorem low_add_high (f : ArithmeticFunction ℝ) (U : ℕ) : low f U + high f U = f := by
  ext n
  by_cases h : n ≤ U <;> simp [h]

/-- **Vaughan's identity**, as an identity of arithmetic functions. -/
theorem vaughan_identity (U V : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      low Λ V + low (μ : ArithmeticFunction ℝ) U * log
        - low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ)
        + high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ) := by
  have h1 := (low_add_high Λ V).symm
  have h2 := (low_add_high (μ : ArithmeticFunction ℝ) U).symm
  have h3 : (Λ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = log := vonMangoldt_mul_zeta
  have h4 : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  linear_combination h1 + low (μ : ArithmeticFunction ℝ) U * h3
    - low (μ : ArithmeticFunction ℝ) U * (ζ : ArithmeticFunction ℝ) * h1
    + high Λ V * (ζ : ArithmeticFunction ℝ) * h2 - high Λ V * h4

/-- Vaughan's identity at `n > V`: the term `Λ_{≤V}` drops out. -/
theorem vaughan_identity_apply (U V : ℕ) {n : ℕ} (hn : V < n) :
    Λ n = (low (μ : ArithmeticFunction ℝ) U * log) n
        - (low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ)) n
        + (high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ)) n := by
  have h0 := vaughan_identity U V
  have h : (Λ : ArithmeticFunction ℝ)
      + low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ) =
      low Λ V + low (μ : ArithmeticFunction ℝ) U * log
        + high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ) := by
    linear_combination h0
  have h' := congrArg (fun f : ArithmeticFunction ℝ ↦ f n) h
  simp only [ArithmeticFunction.add_apply] at h'
  have hl : low Λ V n = 0 := by simp [not_le.2 hn]
  rw [hl] at h'
  linarith

end ElliottHalberstam
