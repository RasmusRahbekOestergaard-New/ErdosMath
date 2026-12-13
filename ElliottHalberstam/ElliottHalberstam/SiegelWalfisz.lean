/-
The Siegel–Walfisz theorem, as a statement.
-/
import ElliottHalberstam.Basic

/-!
# The Siegel–Walfisz theorem, as a statement

Bombieri–Vinogradov needs the Siegel–Walfisz theorem for the small moduli.  Mathlib does not have
it (it needs the zero-free region for Dirichlet `L`-functions and Siegel's bound for exceptional
zeros), so it is recorded here as a `Prop` to be used as a hypothesis.  It is **not** proved.

The form used is the uniform one: for every `A > 0`,
`max_{(a, q) = 1} |ψ(x; q, a) − ψ(x)/φ(q)| ≤ C_A x / (log x)^A` for all `x > 2` and all `q ≥ 1`.
The usual statement restricts to `q ≤ (log x)^A`; for larger `q` the bound is trivial, so the
two forms are equivalent.
-/

namespace ElliottHalberstam

/-- The Siegel–Walfisz theorem (a statement; proved in `SiegelTheorem.lean`, `siegelWalfisz`): for every `A > 0` there is `C > 0`
with `E_ψ(x; q) ≤ C x / (log x)^A` for all real `x > 2` and all `q ≥ 1`. -/
def SiegelWalfiszStatement : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q →
    EPsi x q ≤ C * x / Real.log x ^ A

end ElliottHalberstam
