import Mathlib
import Definitions.Def_EH_Basic

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- `ϑ(x; q, a) = ∑_{p ≤ x, p ≡ a (mod q)} log p`. -/
noncomputable def thetaMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℝ :=
  ∑ p ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ((p : ℕ) : ZMod q) = a ∧ p.Prime, Real.log p

/-- `E_ϑ(x; q) = max_{(a, q) = 1} |ϑ(x; q, a) − ϑ(x) / φ(q)|`. -/
noncomputable def ETheta (x : ℝ) (q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |thetaMod x q a - Chebyshev.theta x / (q.totient : ℝ)|

/-- `EH(θ)` in the `ϑ` form. -/
def EHLevelTheta (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ETheta x q ≤ C * x / Real.log x ^ A

/-- The proper prime powers `n ≤ X` in the class `a` mod `q`. -/
def properPowers (X q : ℕ) (a : ZMod q) : Finset ℕ :=
  {n ∈ Ioc 0 X | (((n : ℕ) : ZMod q) = a ∧ ¬ n.Prime) ∧ IsPrimePow n}

/-- The largest `y` with `y^k ≤ X`. -/
def kroot (k X : ℕ) : ℕ := Nat.findGreatest (fun y ↦ y ^ k ≤ X) X

end ElliottHalberstam
